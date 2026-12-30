use std::env;
use std::ffi::OsStr;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

const SKIPPED_WALK_DIRS: &[&str] = &[".git", ".lake", ".toolchain", "target"];

const REQUIRED_BENCHES: &[(&str, u64)] = &[
    ("spsc/try_push_pop_single_core", 1),
    ("spsc/push_pop_slice_64_single_core", 64),
    ("spsc_cross_core/stream_16384_u64_two_threads", 16_384),
    ("gcra/gcra_decide_pure", 1),
    ("gcra/atomic_gcra_check_and_update", 1),
];

fn workspace_root() -> PathBuf {
    if let Some(manifest_dir) = env::var_os("CARGO_MANIFEST_DIR") {
        if !manifest_dir.is_empty() {
            return PathBuf::from(manifest_dir)
                .parent()
                .and_then(Path::parent)
                .expect("spec-diff-runner must reside two levels below workspace root")
                .to_path_buf();
        }
    }

    let mut dir = env::current_dir().expect("read current working directory");
    loop {
        if dir.join("Cargo.toml").is_file() && dir.join("VerifiedRingbuf.lean").is_file() {
            return dir;
        }
        assert!(
            dir.pop(),
            "could not locate workspace root from current working directory"
        );
    }
}

fn walk_relative_files(root: &Path, current: &Path, out: &mut Vec<PathBuf>) {
    let entries = fs::read_dir(current)
        .unwrap_or_else(|e| panic!("failed to read directory {}: {e}", current.display()));
    for entry in entries {
        let entry = entry.expect("read directory entry");
        let name = entry.file_name();
        let file_type = entry.file_type().expect("read directory entry file type");
        if file_type.is_dir() {
            if name
                .to_str()
                .is_some_and(|s| SKIPPED_WALK_DIRS.contains(&s))
            {
                continue;
            }
            walk_relative_files(root, &entry.path(), out);
        } else if file_type.is_file() {
            let rel = entry
                .path()
                .strip_prefix(root)
                .expect("path inside workspace root")
                .to_path_buf();
            out.push(rel);
        }
    }
}

fn collect_repo_rel_paths(root: &Path) -> Vec<PathBuf> {
    if root.join(".git").exists() {
        if let Ok(output) = Command::new("git")
            .args(["ls-files", "-z"])
            .current_dir(root)
            .output()
        {
            if output.status.success() {
                let mut paths: Vec<PathBuf> = output
                    .stdout
                    .split(|&b| b == 0)
                    .filter(|raw| !raw.is_empty())
                    .map(|raw| {
                        let s = std::str::from_utf8(raw)
                            .expect("tracked git paths must be valid UTF-8");
                        PathBuf::from(s)
                    })
                    .collect();
                paths.sort();
                return paths;
            }
        }
    }

    let mut paths = Vec::new();
    walk_relative_files(root, root, &mut paths);
    paths.sort();
    paths
}

fn strip_toml_comment(line: &str) -> &str {
    let mut in_double_quotes = false;
    let mut in_single_quotes = false;
    let mut escaped = false;
    for (idx, ch) in line.char_indices() {
        if in_double_quotes {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_double_quotes = false;
            }
        } else if in_single_quotes {
            if ch == '\'' {
                in_single_quotes = false;
            }
        } else {
            match ch {
                '"' => in_double_quotes = true,
                '\'' => in_single_quotes = true,
                '#' => return &line[..idx],
                _ => {}
            }
        }
    }
    line
}

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(prefix: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system time after unix epoch")
            .as_nanos();
        let pid = std::process::id();
        let path = env::temp_dir().join(format!("{prefix}-{pid}-{nanos}-{seq}"));
        fs::create_dir_all(&path)
            .unwrap_or_else(|e| panic!("failed to create temp dir {}: {e}", path.display()));
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn write_synthetic_estimates(target_dir: &Path, fast_path_ns: f64) {
    for &(bench_id, elems) in REQUIRED_BENCHES {
        let per_elem_ns = if bench_id == "spsc/try_push_pop_single_core" {
            fast_path_ns
        } else {
            2.0
        };
        let batch_ns = per_elem_ns * (elems as f64);
        let lo_ns = batch_ns * 0.95;
        let hi_ns = batch_ns * 1.05;
        let est_path = target_dir
            .join("criterion")
            .join(bench_id)
            .join("new")
            .join("estimates.json");
        let parent = est_path.parent().expect("estimates.json parent dir");
        fs::create_dir_all(parent)
            .unwrap_or_else(|e| panic!("failed to create {}: {e}", parent.display()));
        let payload = format!(
            concat!(
                "{{\"median\":{{\"point_estimate\":{batch_ns:.6},",
                "\"confidence_interval\":{{\"lower_bound\":{lo_ns:.6},",
                "\"upper_bound\":{hi_ns:.6}}}}}}}\n"
            ),
            batch_ns = batch_ns,
            lo_ns = lo_ns,
            hi_ns = hi_ns,
        );
        fs::write(&est_path, payload)
            .unwrap_or_else(|e| panic!("failed to write {}: {e}", est_path.display()));
    }
}

#[test]
fn no_github_directory_or_workflows() {
    let root = workspace_root();
    assert!(
        !root.join(".github").exists(),
        "repository root must not contain a .github directory"
    );

    let paths = collect_repo_rel_paths(&root);
    assert!(!paths.is_empty(), "repository file list must not be empty");

    let github_entries: Vec<String> = paths
        .into_iter()
        .filter(|rel| {
            rel.components()
                .next()
                .is_some_and(|c| c == Component::Normal(OsStr::new(".github")))
        })
        .map(|rel| rel.display().to_string())
        .collect();

    assert!(
        github_entries.is_empty(),
        "tracked repository files must not include .github workflows: {github_entries:?}"
    );
}

#[test]
fn no_internal_codename_or_theme_names_in_tracked_files() {
    let root = workspace_root();
    let paths = collect_repo_rel_paths(&root);
    assert!(!paths.is_empty(), "repository file list must not be empty");

    let banned_codename = ["at", "las"].concat();
    let banned_theme = ["cyano", "type", " ", "night"].concat();
    let needles = [banned_codename.as_str(), banned_theme.as_str()];

    let mut hits = Vec::new();
    for rel in paths {
        let full = root.join(&rel);
        if !full.is_file() {
            continue;
        }
        let bytes =
            fs::read(&full).unwrap_or_else(|e| panic!("failed to read {}: {e}", full.display()));
        let Ok(text) = std::str::from_utf8(&bytes) else {
            continue;
        };
        for (idx, line) in text.lines().enumerate() {
            let lower = line.to_ascii_lowercase();
            for &needle in &needles {
                if lower.contains(needle) {
                    hits.push(format!(
                        "{}:{} matched banned token",
                        rel.display(),
                        idx + 1
                    ));
                }
            }
        }
    }

    assert!(
        hits.is_empty(),
        "found forbidden internal label(s) in repository files:\n{}",
        hits.join("\n")
    );
}

#[test]
fn svg_assets_zero_external_urls_and_identity_hygiene() {
    let root = workspace_root();
    let assets_dir = root.join("assets");
    let mut svg_paths: Vec<PathBuf> = fs::read_dir(&assets_dir)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", assets_dir.display()))
        .map(|entry| entry.expect("read assets entry").path())
        .filter(|path| path.is_file() && path.extension().and_then(OsStr::to_str) == Some("svg"))
        .collect();
    svg_paths.sort();

    assert!(
        svg_paths.len() >= 2,
        "expected light and dark SVG assets in {}",
        assets_dir.display()
    );
    assert!(
        assets_dir.join("proof-correspondence.svg").is_file()
            && assets_dir.join("proof-correspondence-dark.svg").is_file(),
        "expected proof-correspondence.svg and proof-correspondence-dark.svg in assets/"
    );

    let banned_surname = ["ber", "geron"].concat();
    let banned_initials = ["P.", "E.", "B."].concat();
    let banned_initials_lower = banned_initials.to_ascii_lowercase();
    let disallowed_svg_patterns = [
        "@font-face",
        "data:font",
        "woff",
        "<script",
        "@import",
        "<link",
    ];

    for svg_path in &svg_paths {
        let content = fs::read_to_string(svg_path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", svg_path.display()));
        let without_xmlns = content.replace("xmlns=\"http://www.w3.org/2000/svg\"", "");
        let without_xmlns_lower = without_xmlns.to_ascii_lowercase();
        assert!(
            !without_xmlns_lower.contains("http://") && !without_xmlns_lower.contains("https://"),
            "{} must not contain external HTTP(S) URLs outside the SVG xmlns declaration",
            svg_path.display()
        );

        let lower = content.to_ascii_lowercase();
        for pattern in disallowed_svg_patterns {
            assert!(
                !lower.contains(pattern),
                "{} must not contain disallowed pattern `{pattern}`",
                svg_path.display()
            );
        }

        assert!(
            !lower.contains(&banned_surname),
            "{} must not contain personal surname",
            svg_path.display()
        );
        assert!(
            !content.contains(&banned_initials) && !lower.contains(&banned_initials_lower),
            "{} must not contain personal initials",
            svg_path.display()
        );
    }

    let license_path = root.join("LICENSE");
    let license = fs::read_to_string(&license_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", license_path.display()));
    let license_lower = license.to_ascii_lowercase();
    assert!(
        !license_lower.contains(&banned_surname),
        "LICENSE must not contain personal surname"
    );
    assert!(
        !license_lower.contains(&banned_initials_lower),
        "LICENSE must not contain personal initials"
    );
    assert!(
        license.contains("Copyright (c) 2026 pb-commits-it"),
        "LICENSE must carry the pb-commits-it copyright notice"
    );
}

#[test]
fn spec_diff_runner_manifest_keeps_ringbuf_in_dev_dependencies() {
    let root = workspace_root();
    let manifest_path = root.join("crates/spec-diff-runner/Cargo.toml");
    let manifest = fs::read_to_string(&manifest_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", manifest_path.display()));

    let mut current_section = String::new();
    let mut deps = Vec::new();
    let mut dev_deps = Vec::new();

    for raw_line in manifest.lines() {
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            current_section = line[1..line.len() - 1].trim().to_owned();
            if let Some(pkg) = current_section.strip_prefix("dependencies.") {
                deps.push(pkg.trim().to_owned());
            } else if let Some(pkg) = current_section.strip_prefix("dev-dependencies.") {
                dev_deps.push(pkg.trim().to_owned());
            }
            continue;
        }
        if let Some((key, _)) = line.split_once('=') {
            let key = key.trim().trim_matches('"').trim_matches('\'');
            if current_section == "dependencies" {
                deps.push(key.to_owned());
            } else if current_section == "dev-dependencies" {
                dev_deps.push(key.to_owned());
            }
        }
    }

    assert!(
        !deps.iter().any(|k| k == "lean-verified-ringbuf"),
        "crates/spec-diff-runner/Cargo.toml must not list lean-verified-ringbuf in [dependencies]"
    );
    assert!(
        dev_deps.iter().any(|k| k == "lean-verified-ringbuf"),
        "crates/spec-diff-runner/Cargo.toml must list lean-verified-ringbuf in [dev-dependencies]"
    );
}

#[test]
fn verify_script_and_bench_budget_honor_external_cargo_target_dir() {
    let root = workspace_root();
    let verify_sh_path = root.join("scripts/verify.sh");
    let verify_sh = fs::read_to_string(&verify_sh_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", verify_sh_path.display()));

    assert!(
        verify_sh.contains("CARGO_TARGET_DIR"),
        "scripts/verify.sh must resolve CARGO_TARGET_DIR"
    );
    let budget_invocation = verify_sh
        .split("check_bench_budget.py")
        .nth(1)
        .expect("scripts/verify.sh must invoke scripts/check_bench_budget.py");
    let invocation_block = budget_invocation
        .split("\n\n")
        .next()
        .unwrap_or(budget_invocation);
    assert!(
        invocation_block.contains("--criterion-dir"),
        "scripts/verify.sh must pass --criterion-dir to scripts/check_bench_budget.py"
    );

    let tmp = TempDirGuard::new("lvr-hygiene-bench");
    let cwd_dir = tmp.path().join("no-target-cwd");
    let ext_target = tmp.path().join("external-target");
    fs::create_dir_all(&cwd_dir).expect("create temp cwd");
    fs::create_dir_all(&ext_target).expect("create external target dir");
    assert!(!cwd_dir.join("target").exists());

    let script_path = root.join("scripts/check_bench_budget.py");

    // Passing case: 2.0 ns/op <= 12.0 ns/op budget.
    write_synthetic_estimates(&ext_target, 2.0);
    let pass_out = Command::new("python3")
        .arg(&script_path)
        .args(["--max-ns", "12.0"])
        .current_dir(&cwd_dir)
        .env("CARGO_TARGET_DIR", &ext_target)
        .output()
        .expect("run check_bench_budget.py for passing budget");
    let pass_stdout = String::from_utf8_lossy(&pass_out.stdout);
    let pass_stderr = String::from_utf8_lossy(&pass_out.stderr);
    assert_eq!(
        pass_out.status.code(),
        Some(0),
        "expected exit 0 for 2.0 ns/op <= 12.0 ns/op; stdout={pass_stdout} stderr={pass_stderr}"
    );
    assert!(
        pass_stdout.contains("PASS:"),
        "expected PASS: on stdout, got: {pass_stdout}"
    );

    // Failing case: 15.0 ns/op > 12.0 ns/op budget.
    write_synthetic_estimates(&ext_target, 15.0);
    let fail_out = Command::new("python3")
        .arg(&script_path)
        .args(["--max-ns", "12.0"])
        .current_dir(&cwd_dir)
        .env("CARGO_TARGET_DIR", &ext_target)
        .output()
        .expect("run check_bench_budget.py for failing budget");
    let fail_stdout = String::from_utf8_lossy(&fail_out.stdout);
    let fail_stderr = String::from_utf8_lossy(&fail_out.stderr);
    assert_eq!(
        fail_out.status.code(),
        Some(1),
        "expected exit 1 for 15.0 ns/op > 12.0 ns/op; stdout={fail_stdout} stderr={fail_stderr}"
    );
    assert!(
        fail_stderr.contains("FAIL:") && fail_stderr.contains("exceeds budget"),
        "expected FAIL: ... exceeds budget on stderr, got: {fail_stderr}"
    );
}
