#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ -n "${CARGO_TARGET_DIR:-}" ]]; then
  if [[ "${CARGO_TARGET_DIR}" != /* ]]; then
    CARGO_TARGET_DIR="${PWD}/${CARGO_TARGET_DIR}"
  fi
  export CARGO_TARGET_DIR
else
  unset CARGO_TARGET_DIR
fi
TARGET_DIR="${CARGO_TARGET_DIR:-${ROOT}/target}"
cd "$ROOT"

export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:${ROOT}/.toolchain/bin:$PATH"
export CARGO_NET_OFFLINE="${CARGO_NET_OFFLINE:-true}"
CARGO_OFFLINE_ARGS=(--offline --locked)

if [[ -e "${ROOT}/.github" ]]; then
  echo "FAIL: .github directory must not exist" >&2
  exit 1
fi

echo "[verify] Lean 4 build + axiom gate + spec-oracle"
lake build
lake exe verify-axioms

echo "[verify] Rust format and clippy (MSRV 1.85.0 + stable)"
cargo +1.85.0 fmt --all -- --check
cargo +1.85.0 clippy --workspace --all-targets --all-features "${CARGO_OFFLINE_ARGS[@]}" -- -D warnings
cargo +stable clippy --workspace --all-targets --all-features "${CARGO_OFFLINE_ARGS[@]}" -- -D warnings

echo "[verify] no_std 32-bit target checks (thumbv7em-none-eabihf + wasm32-unknown-unknown)"
cargo +1.85.0 build -p lean-verified-ringbuf --no-default-features "${CARGO_OFFLINE_ARGS[@]}" --target thumbv7em-none-eabihf
cargo +1.85.0 build -p lean-verified-ringbuf --no-default-features "${CARGO_OFFLINE_ARGS[@]}" --target wasm32-unknown-unknown

echo "[verify] Rust test suite + 20,000 differential Lean<->Rust proptest traces (MSRV 1.85.0)"
cargo +1.85.0 test --workspace --release "${CARGO_OFFLINE_ARGS[@]}"
cargo +1.85.0 test -p lean-verified-ringbuf --all-features --release "${CARGO_OFFLINE_ARGS[@]}"

echo "[verify] Loom exhaustive concurrency permutations (MSRV 1.85.0)"
RUSTFLAGS="--cfg loom" cargo +1.85.0 test -p lean-verified-ringbuf --release --test loom_spsc "${CARGO_OFFLINE_ARGS[@]}"

echo "[verify] Miri stacked-borrows + tree-borrows verification (nightly-2026-12-22)"
MIRI_TOOLCHAIN="${MIRI_TOOLCHAIN:-nightly-2026-12-22}"
cargo +"$MIRI_TOOLCHAIN" miri test -p lean-verified-ringbuf --all-features "${CARGO_OFFLINE_ARGS[@]}"
MIRIFLAGS="-Zmiri-tree-borrows" cargo +"$MIRI_TOOLCHAIN" miri test -p lean-verified-ringbuf --all-features "${CARGO_OFFLINE_ARGS[@]}"

echo "[verify] Criterion benchmark smoke + latency budgets"
cargo +1.85.0 bench -p lean-verified-ringbuf --bench ring_gcra_bench "${CARGO_OFFLINE_ARGS[@]}" -- --quick
python3 "${ROOT}/scripts/check_bench_budget.py" \
  --criterion-dir "${TARGET_DIR}/criterion" \
  --max-ns "${BENCH_MAX_NS:-12.0}" \
  --max-slice-ns "${BENCH_MAX_SLICE_NS:-4.0}" \
  --max-cross-batch-ns "${BENCH_MAX_CROSS_BATCH_NS:-20.0}"

if command -v gitleaks >/dev/null 2>&1; then
  echo "[verify] gitleaks dir"
  gitleaks dir --redact --exit-code 1 --no-banner .
  if [[ -e .git ]]; then
    echo "[verify] gitleaks git"
    gitleaks git --redact --exit-code 1 --no-banner .
  fi
fi

if command -v cargo-audit >/dev/null 2>&1; then
  echo "[verify] cargo audit"
  if [[ "${CARGO_NET_OFFLINE:-}" == "true" || "${CARGO_NET_OFFLINE:-}" == "1" ]]; then
    if [[ -n "${RUSTSEC_ADVISORY_DB:-}" ]]; then
      cargo-audit audit --no-fetch --db "${RUSTSEC_ADVISORY_DB}"
    else
      cargo-audit audit --no-fetch
    fi
  elif [[ -n "${RUSTSEC_ADVISORY_DB:-}" ]]; then
    cargo-audit audit --db "${RUSTSEC_ADVISORY_DB}"
  else
    cargo-audit audit
  fi
fi

echo "[verify] PASS"
