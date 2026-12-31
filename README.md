# `lean-verified-ringbuf`

A zero-dependency `#![no_std]` lock-free Single-Producer Single-Consumer (`SPSC`) ring buffer and a `#[forbid(unsafe_code)]` Generic Cell Rate Algorithm (`GCRA`) nanosecond rate limiter paired 1:1 with machine-checked **Lean 4 (`v4.16.0`)** proofs over fixed-width bitvectors (`0` `sorryAx`, `0` `unsafe` declarations, `0` custom axioms).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/proof-correspondence-dark.svg" />
  <source media="(prefers-color-scheme: light)" srcset="assets/proof-correspondence.svg" />
  <img alt="Lean 4 to Rust proof correspondence diagram and measured AMD Ryzen 7 9700X latency bars" src="assets/proof-correspondence.svg" />
</picture>

## Why Pair Lean 4 Proofs With `#![no_std]` Lock-Free Rust

Lock-free ring buffers and nanosecond rate limiters fail in the corners: `u64::MAX -> 0` index wrap-around, slot aliasing between producer writes and consumer reads, unsafe `MaybeUninit<T>` cleanup when endpoints drop in arbitrary thread orders, retry livelocks when a request exceeds burst capacity, and arithmetic saturation near `u64::MAX`.

This crate closes those gaps across four independent verification layers:

1. **Lean 4.16.0 kernel proofs (`VerifiedRingbuf/*.lean`):** `141` source-written theorems across 5 modules (`BitVecLemmas`: 11, `Spsc`: 48, `IndexEpoch`: 31, `Gcra`: 19, `SpecPin`: 32 frozen statement pins; `410` total kernel `thmInfo` constants including Lean-generated equation lemmas) verified by `lake exe verify-axioms` (`64` theorem/pin targets) using transitive `Lean.CollectAxioms`, a transitive kernel `isUnsafe` walk, frozen `SpecPin` statement pins, private-declaration checks, and a source guard rejecting `debug.skipKernelTC`, `implemented_by`, and `@[extern`.
2. **Exhaustive concurrency model checking (`loom`):** 15 `loom::model` schedules verifying causal `UnsafeCell` non-aliasing, `Acquire`/`Release` visibility across `u64::MAX` and `u32::MAX` (`RingStorageU32`) wrap-around, two-segment slice batching, race-free `DiscardGuard` release/discard vs concurrent push on a full ring, `peek_with`/`peek_slice` + `discard` wrap-around, watermark bounds & element conservation, two-thread concurrent endpoint drops with `0` leaks, and `AtomicGcra` unit-cost and weighted-cost CAS + `remaining_cells` enforcement.
3. **Undefined-behavior & provenance checking (`Miri`):** Both Stacked Borrows and Tree Borrows (`-Zmiri-tree-borrows`) on pinned `nightly-2026-12-22` over `u64::MAX - 3 ..= u64::MAX + 8` and `u32::MAX - 3 ..= u32::MAX + 8` (`RingStorageU32`) wrap-around, two-segment bulk copy across every start offset, zero-copy `WriteGrant`/`ReadGrant` with `Cell<u64>`, non-destructive `peek`/`peek_with`/`peek_slice`, `discard` unwind safety, `split_static`/`split_static_u32`, re-split after `mem::forget`, panicking `Drop`/`commit_with`/`release` unwind safety, zero-sized types, and concurrent threads.
4. **Differential Lean ↔ Rust oracle testing (`spec-diff-runner`):** `20,000` `proptest` traces (`5,000` legacy SPSC + `5,000` extended SPSC + `5,000` 32-bit `spsc32` exercising `RingStorageU32` across `u32::MAX -> 0` + `5,000` GCRA) executed step-by-step against the native compiled Lean executable (`lake exe spec-oracle`) with `0` divergence, including per-step verification that every finite `retry_after_ns` admits on retry and that `gcra_remaining_cells_pure` admits at `cost = remaining` and rejects at `cost = remaining + 1`.

## Two Subtle GCRA Failure Modes Ruled Out by Formal Proofs

1. **`u64::MAX` GCRA saturation bypass (ruled out by specification & proof):** A naive saturating GCRA step (`tat' = satAdd64 (max tat now) (satMul64 t cost); allow iff satSub64 tat' tau <= now`) violates `gcra_window_rate_bound` near `u64::MAX`: once `tat` clamps to `u64::MAX`, every subsequent request at `now = u64::MAX` sees `satAdd64 u64::MAX inc == u64::MAX` and `u64::MAX - tau <= u64::MAX`, admitting an unbounded number of requests. Both `VerifiedRingbuf.Gcra.gcraStep` and Rust `gcra_decide_pure` therefore use checked overflow rejection (`checkedMul64`/`checkedAdd64` and `checked_mul`/`checked_add`), proved overflow-safe across `0..=u64::MAX` by `gcra_overflow_safe` and `gcra_window_rate_bound_tight` and exercised by `gcra_u64_max_and_cost_max_overflow_fail_closed`.
2. **GCRA retry livelock (`T * cost > tau` or epoch overflow):** Returning `allow_at - now` when a request's cost exceeds burst tolerance (`T * cost > tau`) or when `max(tat, now) + T * cost` overflows `u64` causes callers that wait `retry_after_ns` and retry to fail forever with the same delay. Both `gcraRetryAfter` and `gcra_decide_pure` return `u64::MAX` for un-admittable requests; `gcra_retry_after_admits` proves every finite `retry_after_ns < u64::MAX` does not overflow `now + retry_after_ns` and is guaranteed to be admitted on retry, and both `gcra_cost_exceeds_burst_returns_u64_max_no_livelock` and `spec-diff-runner` assert this property directly.

## 1:1 Lean 4 Theorem ↔ Rust Invariant Map

| Lean 4 Theorem (`VerifiedRingbuf/`) | Axioms | Rust Invariant Discharged (`crates/lean-verified-ringbuf/`) |
|---|---|---|
| `Spsc.spsc_producer_slot_disjoint` | `propext, Quot.sound, Classical.choice` | `try_push_raw` `UnsafeCell<MaybeUninit<T>>` non-aliasing across `u64::MAX -> 0` |
| `Spsc.spsc_producer_batch_disjoint` | `propext, Quot.sound, Classical.choice` | `push_slice_raw` intra-batch & live-slot disjointness |
| `Spsc.spsc_producer_slot_disjoint_u32` | `propext, Quot.sound, Classical.choice` | Native lock-free `AtomicU32` SPSC indices on 32-bit `thumbv7em-none-eabihf` (ISR-safe, `0` spinlocks) |
| `Spsc.spsc_fifo_refinement_from` / `spsc_fifo_refinement` | `propext, Quot.sound, Classical.choice` | Masked ring refines bounded FIFO queue for `try_push`, `try_pop`, `push_slice`, `pop_slice` from any seed |
| `Spsc.spsc_two_segment_bounds` | `propext, Quot.sound, Classical.choice` | In-bounds `ptr::copy_nonoverlapping` and `slice::from_raw_parts(_mut)` for both physical segments |
| `Spsc.spsc_two_segment_index_bijection` | `propext, Quot.sound, Classical.choice` | Contiguous offsets `start + j` and `j` equal masked `(idx + offset) & MASK` across `u64::MAX -> 0` |
| `Spsc.spsc_two_segment_disjoint_from_live` | `propext, Quot.sound, Classical.choice` | Concurrent `WriteGrant`/`push_slice` segments disjoint from `ReadGrant`/`pop_slice` live segments & mutually disjoint |
| `Spsc.spsc_two_segment_push_pop_equiv` | `propext, Quot.sound, Classical.choice` | Two-segment bulk copy refines bounded FIFO `push_slice`/`pop_slice` bit-for-bit |
| `Spsc.spsc_ext_conservative_projection` | `propext, Quot.sound, Classical.choice` | Lifting base `SpscOp` traces into `SpscExtRing`/`ExtListModel` projects identically back to untouched base specs |
| `Spsc.spsc_peek_preserves_ring_and_matches_prefix` | `propext, Quot.sound, Classical.choice` | `peek`/`peek_with`/`peek_slice` leave `head`/`tail`/`slots` unchanged and match exact FIFO prefix across wrap-around |
| `Spsc.spsc_discard_refines_drop` | `propext, Quot.sound, Classical.choice` | `discard(count)` advances `head` by `min(count, len)`, drops exact prefix, preserves `ExtRingRefines` |
| `Spsc.spsc_consumer_watermark_lower_bound` | `propext, Quot.sound, Classical.choice` | Consumer refresh-sampled `high_watermark` is an exact lower bound on true peak (`0 <= cons_hwm <= true_hwm <= CAP`) |
| `Spsc.spsc_producer_refreshed_watermark_sound` | `propext, Quot.sound, Classical.choice` | Producer refresh samples upper-bound true occupancy at refresh instants (`true_len <= sampled_occ <= CAP`, sparse on light load, not exact global peak) |
| `Spsc.spsc_watermark_epoch_monotone` | `propext, Quot.sound, Classical.choice` | Watermarks are monotonically non-decreasing (`<= CAP`) within each reset-free epoch and reset to `0` on `reset_watermark()` |
| `Spsc.spsc_telemetry_conservation` | `propext, Quot.sound, Classical.choice` | Exact element conservation `pushed_total == popped_total + discarded_total + len` across all ops and wraps |
| `Spsc.spsc_ext_observation_refinement_from` | `propext, Quot.sound, Classical.choice` | Joint refinement of `popped`, `peeked`, `true_hwm`, counters, and watermark bounds from any wrapping `initIdx` |
| `IndexEpoch.bitvec_epoch_sub_exact` | `propext, Quot.sound` | Parametric `BitVec w` (`w ∈ {32, 64}`) modular diff equals exact `T - H` across arbitrary `2^w` epochs when `T - H <= 2^k <= 2^(w-1)` |
| `IndexEpoch.bitvec_epoch_mask_invariant` | `propext, Quot.sound, Classical.choice` | Slot masking `(BitVec.ofNat w N) &&& (2^k - 1)` equals `N % 2^k` across arbitrary `2^w` epoch wraps |
| `IndexEpoch.bitvec_epoch_capacity_tightness` | `propext` | Full/empty collision at `k = w`, proving `CAP <= 2^31` is tight for 32-bit `u32`/`usize` |
| `IndexEpoch.spsc_u32_batch_and_two_segment_disjoint` | `propext, Quot.sound, Classical.choice` | `RingStorageCore<T, u32, CAP>` (`AtomicU32`) bulk & two-segment `UnsafeCell` non-aliasing across `u32::MAX -> 0` |
| `IndexEpoch.spsc_u32_fifo_refinement_from` | `propext, Quot.sound, Classical.choice` | `RingStorageCore<T, u32, CAP>` refines extended FIFO observations, peek, watermarks, and conservation from any `initIdx : UInt32` |
| `IndexEpoch.spsc_u64_to_u32_projection_equiv` | `propext, Quot.sound, Classical.choice` | `UInt64 -> UInt32` index projection commutes with `stepSpscExt` for `1 <= k <= 31` (`usize` cast soundness) |
| `Gcra.gcra_tat_monotone` | `propext, Quot.sound` | `AtomicGcra::check_and_update` CAS state monotonicity under clock skew & overflow |
| `Gcra.gcra_overflow_safe` | `propext, Quot.sound, Classical.choice` | Zero wrap-around or saturation loss on every admitted `gcra_decide_pure` step |
| `Gcra.gcra_retry_after_zero_iff_allowed` | `propext, Quot.sound` | `GcraDecision::retry_after_ns == 0` if and only if `allowed == true` |
| `Gcra.gcra_retry_after_admits` | `propext, Quot.sound` | Every finite `retry_after_ns < u64::MAX` does not overflow `now + retry` and admits on retry |
| `Gcra.gcra_window_rate_bound_unordered` | `propext, Quot.sound, Classical.choice` | `accepted * T <= (hi - lo) + tau` for arbitrary unordered concurrent CAS linearizations |
| `Gcra.gcra_window_rate_bound_tight` / `gcra_window_rate_bound` | `propext, Quot.sound, Classical.choice` | `accepted * T <= (t_last - t_first) + tau` over any monotone `UInt64` trace |
| `Gcra.gcra_weighted_window_rate_bound_unordered` | `propext, Quot.sound, Classical.choice` | `(∑ accepted cost_i) * T <= (hi - lo) + tau` for arbitrary multi-cost concurrent CAS linearizations |
| `Gcra.gcra_remaining_cells_exact` | `propext, Quot.sound, Classical.choice` | For `0 < T` and `0 < cost`, `allowed <-> cost <= gcra_remaining_cells_pure(...)` across `0..=u64::MAX` |

All `32` exported theorems (`64` theorem/pin targets across `5` verified modules) are pinned verbatim in `VerifiedRingbuf/SpecPin.lean` so weakening any statement fails the kernel build.

## Measured Benchmarks (AMD Ryzen 7 9700X, CPU-Only)

Recorded via `cargo +1.85.0 bench -p lean-verified-ringbuf --bench ring_gcra_bench --offline --locked` (`Criterion`, `n = 100` samples, Linux `x86_64`, MSRV `1.85.0`; GPU: not measured):

| Benchmark | Median Latency | 95% CI | Throughput |
|---|---:|---:|---:|
| `spsc/write_read_grant_64_single_core` | `0.089 ns/elem` | `[0.087, 0.091] ns` | `11,249 Mops/s` |
| `spsc/push_pop_slice_64_single_core` | `0.151 ns/elem` | `[0.149, 0.153] ns` | `6,637 Mops/s` |
| `spsc/peek_discard_64_single_core` | `0.231 ns/elem` | `[0.226, 0.235] ns` | `4,320 Mops/s` |
| `spsc/push_pop_slice_wraparound_48_single_core` | `0.266 ns/elem` | `[0.252, 0.275] ns` | `3,761 Mops/s` |
| `spsc_cross_core/batch_slice_64_16384_u64_two_threads` | `0.402 ns/elem` | `[0.398, 0.410] ns` | `2,489 Mops/s` |
| `spsc/try_push_pop_single_core` | `1.45 ns/op` | `[1.43, 1.48] ns` | `690.6 Mops/s` |
| `spsc_cross_core/stream_16384_u64_two_threads` | `2.87 ns/op` | `[2.77, 3.06] ns` | `349.0 Mops/s` |
| `spsc_u32/try_push_pop_single_core` | `2.99 ns/op` | `[2.89, 3.15] ns` | `334.8 Mops/s` |
| `gcra/gcra_decide_pure` | `3.11 ns/op` | `[3.08, 3.14] ns` | `321.6 Mops/s` |
| `gcra/atomic_gcra_check_and_update` | `5.37 ns/op` | `[4.95, 5.47] ns` | `186.3 Mops/s` |

## Quickstart (`#![no_std]`)

```rust
use core::num::NonZeroU64;
use lean_verified_ringbuf::{split_static, AtomicGcra, GcraConfig, RingStorage};

// Zero-allocation static SPSC ring (CAP must be a power of two in 2..=(1 << 31)).
static RING: RingStorage<u64, 64> = RingStorage::new();

let (mut tx, mut rx) = split_static(&RING).expect("claim once");
assert_eq!(tx.try_push(42), Ok(()));
assert_eq!(rx.try_pop(), Some(42));

// Zero-copy two-segment write/read grants (both strictly !Sync; dropping without release peeks).
assert_eq!(tx.write_grant(3).commit_copy(&[10, 20, 30]), 3);
let rg = rx.read_grant(3);
let (first, second) = rg.slices();
assert_eq!(first.len() + second.len(), 3);
rg.release(3);

// Non-destructive peek/peek_slice, race-free discard, and refresh-sampled telemetry.
assert_eq!(tx.push_slice(&[1, 2, 3]), 3);
assert_eq!(rx.peek(), Some(&1));
let mut peeked = [0u64; 2];
assert_eq!(rx.peek_slice(&mut peeked), 2);
assert_eq!(rx.discard(3), 3);
assert_eq!(
    tx.metrics().pushed_total,
    rx.metrics().popped_total + rx.metrics().discarded_total + rx.readable_len() as u64
);

// 100% safe (#[forbid(unsafe_code)]) nanosecond GCRA rate limiter (burst 4 at 100 ns interval).
let cfg = GcraConfig::from_burst(NonZeroU64::new(100).unwrap(), NonZeroU64::new(4).unwrap());
let limiter = AtomicGcra::new(cfg);
assert_eq!(limiter.remaining_cells(1_000), 4);
let decision = limiter.check_and_update(1_000, NonZeroU64::new(1).unwrap());
assert!(decision.allowed && decision.retry_after_ns == 0);
assert_eq!(limiter.remaining_cells(1_000), 3);
```

For stack/scoped use without `'static`, call `RingStorage::split(&mut storage)`. With `--features alloc`, `new_spsc::<T, CAP>()` and `new_spsc_u32::<T, CAP>()` return `Arc`-backed `(OwnedProducer, OwnedConsumer)` handles. Both `RingStorage` (native width) and `RingStorageU32` (explicit `AtomicU32` on every host, plus `split_static_u32`) share one parameterized `RingStorageCore<T, I: RingIndex, CAP>` implementation with `0` duplicated `unsafe` code; on 32-bit targets without 64-bit atomics (`thumbv7em-none-eabihf`, `wasm32-unknown-unknown`), `RingStorage` automatically resolves to `RingStorageU32` (`0` spinlocks) and `gcra_decide_pure` stays available without atomics.

## Reproducing Every Verification Gate (`v0.2.0`, Offline by Default)

```bash
./scripts/verify.sh
```

Individual offline entrypoints (`CARGO_NET_OFFLINE=true`):

```bash
lake build && lake exe verify-axioms                                             # 64 Lean 4 theorem/pin targets across 5 modules
cargo +1.85.0 fmt --all -- --check
cargo +1.85.0 clippy --workspace --all-targets --all-features --offline --locked -- -D warnings
cargo +1.85.0 build -p lean-verified-ringbuf --no-default-features --offline --locked --target thumbv7em-none-eabihf
cargo +1.85.0 build -p lean-verified-ringbuf --no-default-features --offline --locked --target wasm32-unknown-unknown
cargo +1.85.0 test -p spec-diff-runner --release --offline --locked -- --nocapture  # 20,000 Lean <-> Rust differential traces
RUSTFLAGS="--cfg loom" cargo +1.85.0 test -p lean-verified-ringbuf --release --test loom_spsc --offline --locked
cargo +nightly-2026-12-22 miri test -p lean-verified-ringbuf --all-features --offline --locked
MIRIFLAGS="-Zmiri-tree-borrows" cargo +nightly-2026-12-22 miri test -p lean-verified-ringbuf --all-features --offline --locked
cargo +1.85.0 bench -p lean-verified-ringbuf --bench ring_gcra_bench --offline --locked && python3 scripts/check_bench_budget.py
```

## License

MIT — see [LICENSE](LICENSE).
