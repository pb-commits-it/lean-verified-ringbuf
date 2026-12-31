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
    ("spsc/push_pop_slice_wraparound_48_single_core", 48),
    ("spsc/write_read_grant_64_single_core", 64),
    ("spsc/peek_discard_64_single_core", 64),
    ("spsc_cross_core/stream_16384_u64_two_threads", 16_384),
    (
        "spsc_cross_core/batch_slice_64_16384_u64_two_threads",
        16_384,
    ),
    ("spsc_u32/try_push_pop_single_core", 1),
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

fn write_synthetic_estimates(target_dir: &Path, override_id: Option<&str>, override_ns: f64) {
    for &(bench_id, elems) in REQUIRED_BENCHES {
        let per_elem_ns = if override_id == Some(bench_id) {
            override_ns
        } else {
            1.5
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
fn license_single_canonical_copyright() {
    let root = workspace_root();
    let license_path = root.join("LICENSE");
    let license = fs::read_to_string(&license_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", license_path.display()));

    let copyright_lines: Vec<&str> = license
        .lines()
        .map(str::trim)
        .filter(|line| line.to_ascii_lowercase().starts_with("copyright"))
        .collect();

    assert_eq!(
        copyright_lines,
        vec!["Copyright (c) 2026 pb-commits-it"],
        "LICENSE must contain exactly one canonical copyright line"
    );
}

#[test]
fn svg_assets_zero_external_urls_and_structural_hygiene() {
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
        let trimmed = content.trim();
        assert!(
            trimmed.starts_with("<svg ") && trimmed.ends_with("</svg>"),
            "{} must be a standalone inline <svg> document",
            svg_path.display()
        );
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
    }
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

    // Passing case across all 10 benches and all 3 budget thresholds.
    write_synthetic_estimates(&ext_target, None, 1.5);
    let pass_out = Command::new("python3")
        .arg(&script_path)
        .args([
            "--max-ns",
            "12.0",
            "--max-slice-ns",
            "4.0",
            "--max-cross-batch-ns",
            "20.0",
        ])
        .current_dir(&cwd_dir)
        .env("CARGO_TARGET_DIR", &ext_target)
        .output()
        .expect("run check_bench_budget.py for passing budget");
    let pass_stdout = String::from_utf8_lossy(&pass_out.stdout);
    let pass_stderr = String::from_utf8_lossy(&pass_out.stderr);
    assert_eq!(
        pass_out.status.code(),
        Some(0),
        "expected exit 0 for passing budgets; stdout={pass_stdout} stderr={pass_stderr}"
    );
    assert!(
        pass_stdout.contains("PASS:"),
        "expected PASS: on stdout, got: {pass_stdout}"
    );

    // Failing cases: scalar fast path, u32 fast path, slice/grant/peek budget, and cross-core batch budget.
    for (bad_id, bad_ns) in [
        ("spsc/try_push_pop_single_core", 15.0),
        ("spsc_u32/try_push_pop_single_core", 15.0),
        ("spsc/push_pop_slice_wraparound_48_single_core", 6.0),
        ("spsc/write_read_grant_64_single_core", 6.0),
        ("spsc/peek_discard_64_single_core", 6.0),
        ("spsc_cross_core/batch_slice_64_16384_u64_two_threads", 25.0),
    ] {
        write_synthetic_estimates(&ext_target, Some(bad_id), bad_ns);
        let fail_out = Command::new("python3")
            .arg(&script_path)
            .args([
                "--max-ns",
                "12.0",
                "--max-slice-ns",
                "4.0",
                "--max-cross-batch-ns",
                "20.0",
            ])
            .current_dir(&cwd_dir)
            .env("CARGO_TARGET_DIR", &ext_target)
            .output()
            .expect("run check_bench_budget.py for failing budget");
        let fail_stdout = String::from_utf8_lossy(&fail_out.stdout);
        let fail_stderr = String::from_utf8_lossy(&fail_out.stderr);
        assert_eq!(
            fail_out.status.code(),
            Some(1),
            "expected exit 1 for {bad_id}={bad_ns}; stdout={fail_stdout} stderr={fail_stderr}"
        );
        assert!(
            fail_stderr.contains("FAIL:")
                && fail_stderr.contains(bad_id)
                && fail_stderr.contains("exceeds budget"),
            "expected FAIL: {bad_id} exceeds budget on stderr, got: {fail_stderr}"
        );
    }
}

#[test]
fn gcra_module_forbids_unsafe_code() {
    let root = workspace_root();
    let lib_rs_path = root.join("crates/lean-verified-ringbuf/src/lib.rs");
    let lib_rs = fs::read_to_string(&lib_rs_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", lib_rs_path.display()));

    let code_lines: Vec<&str> = lib_rs
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with("//"))
        .collect();

    let gcra_pos = code_lines
        .iter()
        .position(|&line| line == "mod gcra;")
        .expect("crates/lean-verified-ringbuf/src/lib.rs must declare `mod gcra;`");
    assert!(
        gcra_pos > 0 && code_lines[gcra_pos - 1] == "#[forbid(unsafe_code)]",
        "`#[forbid(unsafe_code)]` must immediately precede `mod gcra;` in lib.rs"
    );
}

#[test]
fn workspace_version_zero_runtime_deps_and_lockfile_consistency() {
    let root = workspace_root();

    // 1. Workspace Cargo.toml version == "0.2.0"
    let root_toml = fs::read_to_string(root.join("Cargo.toml")).expect("read root Cargo.toml");
    let mut section = String::new();
    let mut workspace_version: Option<String> = None;
    for raw_line in root_toml.lines() {
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            section = line[1..line.len() - 1].trim().to_owned();
            continue;
        }
        if section == "workspace.package" {
            if let Some((k, v)) = line.split_once('=') {
                if k.trim() == "version" {
                    workspace_version = Some(v.trim().trim_matches('"').to_owned());
                }
            }
        }
    }
    assert_eq!(
        workspace_version.as_deref(),
        Some("0.2.0"),
        "root Cargo.toml [workspace.package].version must be 0.2.0"
    );

    // 2. Cargo.lock workspace package entries match "0.2.0"
    let cargo_lock = fs::read_to_string(root.join("Cargo.lock")).expect("read Cargo.lock");
    for pkg in ["lean-verified-ringbuf", "spec-diff-runner"] {
        let expected = format!("name = \"{pkg}\"\nversion = \"0.2.0\"");
        assert!(
            cargo_lock.contains(&expected),
            "Cargo.lock must pin workspace package `{pkg}` at version 0.2.0"
        );
    }

    // 3. Core crate Cargo.toml has zero non-loom runtime dependencies
    let core_toml = fs::read_to_string(root.join("crates/lean-verified-ringbuf/Cargo.toml"))
        .expect("read core Cargo.toml");
    let mut cur_sec = String::new();
    let mut runtime_deps = Vec::new();
    let mut loom_deps = Vec::new();
    let mut other_target_deps = Vec::new();
    for raw_line in core_toml.lines() {
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            cur_sec = line[1..line.len() - 1].trim().to_owned();
            if let Some(pkg) = cur_sec.strip_prefix("dependencies.") {
                runtime_deps.push(pkg.trim().to_owned());
            }
            continue;
        }
        if let Some((key, _)) = line.split_once('=') {
            let key = key.trim().trim_matches('"').trim_matches('\'').to_owned();
            if cur_sec == "dependencies" {
                runtime_deps.push(key);
            } else if cur_sec == "target.'cfg(loom)'.dependencies" {
                loom_deps.push(key);
            } else if cur_sec.starts_with("target.") && cur_sec.ends_with(".dependencies") {
                other_target_deps.push(format!("{cur_sec}:{key}"));
            }
        }
    }
    assert!(
        runtime_deps.is_empty(),
        "core crate must have zero runtime [dependencies], found: {runtime_deps:?}"
    );
    assert_eq!(
        loom_deps,
        vec!["loom".to_owned()],
        "core crate cfg(loom) dependencies must contain only `loom`"
    );
    assert!(
        other_target_deps.is_empty(),
        "core crate must have zero unexpected target dependencies: {other_target_deps:?}"
    );

    // 4. lake-manifest.json has zero external Lean packages
    let lake_manifest_raw =
        fs::read_to_string(root.join("lake-manifest.json")).expect("read lake-manifest.json");
    let lake_manifest: serde_json::Value =
        serde_json::from_str(&lake_manifest_raw).expect("parse lake-manifest.json");
    assert_eq!(
        lake_manifest["packages"].as_array().map(Vec::len),
        Some(0),
        "lake-manifest.json must declare zero external Lean packages"
    );
}
