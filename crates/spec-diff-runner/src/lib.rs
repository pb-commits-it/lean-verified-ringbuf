//! Persistent client driving `lake exe spec-oracle` over line-delimited JSON
//! for step-by-step differential testing against `lean-verified-ringbuf`.

use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use serde::{Deserialize, Serialize};

/// Persistent `spec-oracle` subprocess communicating via line-flushed JSONL.
pub struct OracleClient {
    child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
}

impl OracleClient {
    /// Spawns `.lake/build/bin/spec-oracle` from the repository root (falling back to
    /// `lake exe spec-oracle` if the prebuilt binary is not present).
    pub fn spawn() -> Self {
        let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .expect("workspace root")
            .to_path_buf();
        let bin = repo_root.join(".lake/build/bin/spec-oracle");

        let mut cmd = if bin.is_file() {
            Command::new(bin)
        } else {
            let mut c = Command::new("lake");
            c.args(["exe", "spec-oracle"]);
            c
        };

        let mut child = cmd
            .current_dir(&repo_root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("failed to spawn Lean spec-oracle; run `lake build spec-oracle` first");

        let stdin = BufWriter::new(child.stdin.take().expect("oracle stdin"));
        let stdout = BufReader::new(child.stdout.take().expect("oracle stdout"));
        Self {
            child,
            stdin,
            stdout,
        }
    }

    /// Sends one raw JSONL line and returns the oracle's response line.
    pub fn send_raw(&mut self, line: &str) -> String {
        self.stdin
            .write_all(line.as_bytes())
            .expect("write line to oracle");
        self.stdin.write_all(b"\n").expect("write newline");
        self.stdin.flush().expect("flush oracle stdin");

        let mut resp = String::new();
        let n = self
            .stdout
            .read_line(&mut resp)
            .expect("read line from oracle");
        assert!(n > 0, "spec-oracle exited unexpectedly (EOF)");
        resp
    }

    /// Sends a structured request and parses the JSON response.
    pub fn call<Req: Serialize, Resp: for<'de> Deserialize<'de>>(&mut self, req: &Req) -> Resp {
        let line = serde_json::to_string(req).expect("serialize oracle request");
        let resp_line = self.send_raw(&line);
        serde_json::from_str(&resp_line)
            .unwrap_or_else(|e| panic!("invalid oracle json `{resp_line}`: {e}"))
    }
}

impl Drop for OracleClient {
    fn drop(&mut self) {
        let _ = self.stdin.flush();
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Wire encoding of one SPSC operation sent to `spec-oracle`.
#[derive(Clone, Debug, Serialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum WireSpscOp {
    Push { v: String },
    Pop,
    PushSlice { vs: Vec<String> },
    PopSlice { n: usize },
    Peek,
    PeekSlice { n: usize },
    Discard { n: usize },
    AvailableSlots,
    ReadableLen,
    ResetProdWatermark,
    ResetConsWatermark,
}

/// SPSC trace request sent to `spec-oracle`.
#[derive(Clone, Debug, Serialize)]
pub struct SpscTraceReq {
    pub kind: &'static str,
    pub k: usize,
    pub init_idx: String,
    pub ops: Vec<WireSpscOp>,
}

/// SPSC trace response returned by `spec-oracle`.
#[derive(Clone, Debug, Deserialize)]
pub struct SpscTraceResp {
    pub ok: bool,
    #[serde(default)]
    pub results: Vec<serde_json::Value>,
    #[serde(default)]
    pub prod_hwm: usize,
    #[serde(default)]
    pub cons_hwm: usize,
    #[serde(default)]
    pub true_hwm: usize,
    #[serde(default)]
    pub pushed: u64,
    #[serde(default)]
    pub popped: u64,
    #[serde(default)]
    pub discarded: u64,
    #[serde(default)]
    pub full_rejections: u64,
    #[serde(default)]
    pub empty_polls: u64,
    #[serde(default)]
    pub len: usize,
    #[serde(default)]
    pub error: Option<String>,
}

/// Wire encoding of one GCRA step sent to `spec-oracle`.
#[derive(Clone, Debug, Serialize)]
pub struct WireGcraStep {
    pub now: String,
    pub cost: String,
}

/// GCRA trace request sent to `spec-oracle`.
#[derive(Clone, Debug, Serialize)]
pub struct GcraTraceReq {
    pub kind: &'static str,
    pub t: String,
    pub tau: String,
    pub init_tat: String,
    pub steps: Vec<WireGcraStep>,
}

/// One GCRA step result returned by `spec-oracle`.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
pub struct WireGcraStepResp {
    pub allowed: bool,
    pub tat: String,
    pub retry: String,
    pub remaining: String,
}

/// GCRA trace response returned by `spec-oracle`.
#[derive(Clone, Debug, Deserialize)]
pub struct GcraTraceResp {
    pub ok: bool,
    #[serde(default)]
    pub results: Vec<WireGcraStepResp>,
    #[serde(default)]
    pub error: Option<String>,
}
