#!/usr/bin/env python3
"""Verify Criterion benchmark budgets against target/criterion/**/new/estimates.json."""
from __future__ import annotations

import argparse
import json
import math
import os
import sys
from pathlib import Path

REQUIRED_BENCHES: dict[str, tuple[str, int]] = {
    "spsc/try_push_pop_single_core": ("SPSC try_push + try_pop (1 core)", 1),
    "spsc/push_pop_slice_64_single_core": ("SPSC push_slice + pop_slice (64 elems, 1 core)", 64),
    "spsc_cross_core/stream_16384_u64_two_threads": ("SPSC 2-thread cross-core stream (16384 u64)", 16384),
    "gcra/gcra_decide_pure": ("GCRA gcra_decide_pure", 1),
    "gcra/atomic_gcra_check_and_update": ("GCRA AtomicGcra::check_and_update", 1),
}


def load_estimate_ns(criterion_dir: Path, bench_id: str) -> tuple[float, float, float]:
    est_path = criterion_dir / bench_id / "new" / "estimates.json"
    if not est_path.is_file():
        raise FileNotFoundError(f"missing Criterion estimate: {est_path}")
    data = json.loads(est_path.read_text(encoding="utf-8"))
    med = data["median"]
    ci = med["confidence_interval"]
    return float(med["point_estimate"]), float(ci["lower_bound"]), float(ci["upper_bound"])


def main() -> int:
    ap = argparse.ArgumentParser(description="Check Criterion latency budgets")
    default_criterion_dir = (
        Path(os.environ["CARGO_TARGET_DIR"]) / "criterion"
        if os.environ.get("CARGO_TARGET_DIR")
        else Path("target/criterion")
    )
    ap.add_argument(
        "--criterion-dir",
        type=Path,
        default=default_criterion_dir,
        help="Path to Criterion output directory",
    )
    ap.add_argument(
        "--max-ns",
        type=float,
        default=12.0,
        help="Maximum allowed median ns/op for spsc/try_push_pop_single_core (default: 12.0)",
    )
    ap.add_argument(
        "--json-out",
        type=Path,
        default=None,
        help="Optional path to write measured benchmark JSON summary",
    )
    args = ap.parse_args()

    if not math.isfinite(args.max_ns) or args.max_ns <= 0.0:
        print(f"FAIL: --max-ns must be finite and positive, got {args.max_ns!r}", file=sys.stderr)
        return 2

    results: dict[str, dict[str, float | str]] = {}
    for bench_id, (label, elems) in REQUIRED_BENCHES.items():
        try:
            med_ns, lo_ns, hi_ns = load_estimate_ns(args.criterion_dir, bench_id)
        except (FileNotFoundError, KeyError, TypeError, ValueError) as exc:
            print(f"FAIL: {exc}", file=sys.stderr)
            return 1
        per_elem_ns = med_ns / elems
        lo_elem_ns = lo_ns / elems
        hi_elem_ns = hi_ns / elems
        if not (
            math.isfinite(per_elem_ns)
            and per_elem_ns > 0.0
            and math.isfinite(lo_elem_ns)
            and math.isfinite(hi_elem_ns)
        ):
            print(f"FAIL: non-finite or non-positive estimate for {bench_id}", file=sys.stderr)
            return 1
        mops = 1_000.0 / per_elem_ns
        results[bench_id] = {
            "label": label,
            "elements": elems,
            "median_batch_ns": round(med_ns, 3),
            "median_ns_per_op": round(per_elem_ns, 3),
            "ci95_low_ns_per_op": round(lo_elem_ns, 3),
            "ci95_high_ns_per_op": round(hi_elem_ns, 3),
            "mops_per_sec": round(mops, 2),
        }
        print(
            f"BENCH {bench_id:45s}  {per_elem_ns:7.3f} ns/op "
            f"(95% CI [{lo_elem_ns:6.3f}, {hi_elem_ns:6.3f}])  {mops:8.2f} Mops/s"
        )

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")

    fast_path = float(results["spsc/try_push_pop_single_core"]["median_ns_per_op"])
    if not (fast_path <= args.max_ns):
        print(
            f"FAIL: spsc/try_push_pop_single_core median {fast_path:.3f} ns/op exceeds budget {args.max_ns:.3f} ns/op",
            file=sys.stderr,
        )
        return 1

    print(
        f"PASS: spsc/try_push_pop_single_core median {fast_path:.3f} ns/op <= {args.max_ns:.3f} ns/op budget"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
