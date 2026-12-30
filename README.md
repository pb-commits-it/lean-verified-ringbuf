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

1. **Lean 4.16.0 kernel proofs (`VerifiedRingbuf/*.lean`):** `66` source-written theorems across 4 modules (`BitVecLemmas`: 11, `Spsc`: 25, `Gcra`: 14, `SpecPin`: 16 frozen statement pins; `144` total kernel `thmInfo` constants including Lean-generated equation lemmas) verified by `lake exe verify-axioms` (`32` theorem/pin targets) using transitive `Lean.CollectAxioms`, a transitive kernel `isUnsafe` walk, frozen `SpecPin` statement pins, private-declaration checks, and a `debug.skipKernelTC` source guard.
2. **Exhaustive concurrency model checking (`loom`):** 10 `loom::model` schedules verifying causal `UnsafeCell` non-aliasing, `Acquire`/`Release` visibility across `u64::MAX` wrap-around, two-segment slice batching, race-free `DiscardGuard` release vs concurrent push on a full ring, two-thread concurrent endpoint drops with `0` leaks, and `AtomicGcra` CAS burst enforcement.
3. **Undefined-behavior & provenance checking (`Miri`):** Both Stacked Borrows and Tree Borrows (`-Zmiri-tree-borrows`) on pinned `nightly-2026-12-22` over `u64::MAX - 3 ..= u64::MAX + 8` wrap-around, two-segment bulk copy across every start offset, zero-copy `WriteGrant`/`ReadGrant` with `Cell<u64>`, `split_static`, re-split after `mem::forget`, panicking `Drop`/`commit_with`/`release` unwind safety, zero-sized types, and concurrent threads.
4. **Differential Lean ↔ Rust oracle testing (`spec-diff-runner`):** `10,000` `proptest` traces (`5,000` SPSC + `5,000` GCRA) executed step-by-step against the native compiled Lean executable (`lake exe spec-oracle`) in `0.65 s` with `0` divergence, including per-step verification that every finite `retry_after_ns` admits on retry.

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
| `Gcra.gcra_tat_monotone` | `propext, Quot.sound` | `AtomicGcra::check_and_update` CAS state monotonicity under clock skew & overflow |
| `Gcra.gcra_overflow_safe` | `propext, Quot.sound, Classical.choice` | Zero wrap-around or saturation loss on every admitted `gcra_decide_pure` step |
| `Gcra.gcra_retry_after_zero_iff_allowed` | `propext, Quot.sound` | `GcraDecision::retry_after_ns == 0` if and only if `allowed == true` |
| `Gcra.gcra_retry_after_admits` | `propext, Quot.sound` | Every finite `retry_after_ns < u64::MAX` does not overflow `now + retry` and admits on retry |
| `Gcra.gcra_window_rate_bound_unordered` | `propext, Quot.sound, Classical.choice` | `accepted * T <= (hi - lo) + tau` for arbitrary unordered concurrent CAS linearizations |
| `Gcra.gcra_window_rate_bound_tight` / `gcra_window_rate_bound` | `propext, Quot.sound, Classical.choice` | `accepted * T <= (t_last - t_first) + tau` over any monotone `UInt64` trace |

All `16` exported theorems (`32` theorem/pin targets) are pinned verbatim in `VerifiedRingbuf/SpecPin.lean` so weakening any statement fails the kernel build.

## Measured Benchmarks (AMD Ryzen 7 9700X, CPU-Only)

Recorded via `cargo bench -p lean-verified-ringbuf --bench ring_gcra_bench --locked` (`Criterion`, `n = 100` samples, Linux `x86_64`, `rustc 1.100.1`, MSRV `1.85.0`; GPU: not measured):

| Benchmark | Median Latency | 95% CI | Throughput |
|---|---:|---:|---:|
| `spsc/push_pop_slice_64_single_core` | `0.37 ns/elem` | `[0.36, 0.37] ns` | `2,732 Mops/s` |
| `spsc/try_push_pop_single_core` | `2.38 ns/op` | `[2.34, 2.43] ns` | `419.9 Mops/s` |
| `gcra/gcra_decide_pure` | `2.49 ns/op` | `[2.33, 2.63] ns` | `401.5 Mops/s` |
| `spsc_cross_core/stream_16384_u64_two_threads` | `2.52 ns/op` | `[2.43, 2.56] ns` | `397.5 Mops/s` |
| `gcra/atomic_gcra_check_and_update` | `7.83 ns/op` | `[7.81, 7.86] ns` | `127.8 Mops/s` |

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

// 100% safe (#[forbid(unsafe_code)]) nanosecond GCRA rate limiter (burst 4 at 100 ns interval).
let cfg = GcraConfig::from_burst(NonZeroU64::new(100).unwrap(), NonZeroU64::new(4).unwrap());
let limiter = AtomicGcra::new(cfg);
let decision = limiter.check_and_update(1_000, NonZeroU64::new(1).unwrap());
assert!(decision.allowed && decision.retry_after_ns == 0);
```

For stack/scoped use without `'static`, call `RingStorage::split(&mut storage)`. With `--features alloc`, `new_spsc::<T, CAP>()` returns `Arc`-backed `(OwnedProducer, OwnedConsumer)` handles. On 32-bit targets without 64-bit atomics (`thumbv7em-none-eabihf`), `RingStorage` automatically uses native lock-free `AtomicU32` indices (`0` spinlocks) and `gcra_decide_pure` stays available without atomics.

## Reproducing Every Verification Gate

```bash
./scripts/verify.sh
```

Individual entrypoints:

```bash
lake build && lake exe verify-axioms                                             # Lean 4 proofs + SpecPin + axiom gate
cargo +1.85.0 clippy --workspace --all-targets --all-features --locked -- -D warnings
cargo +1.85.0 build -p lean-verified-ringbuf --no-default-features --locked --target thumbv7em-none-eabihf
cargo +1.85.0 test -p spec-diff-runner --release --locked -- --nocapture         # 10,000 Lean <-> Rust differential traces
RUSTFLAGS="--cfg loom" cargo +1.85.0 test -p lean-verified-ringbuf --release --test loom_spsc --locked
cargo +nightly-2026-12-22 miri test -p lean-verified-ringbuf --all-features --locked
MIRIFLAGS="-Zmiri-tree-borrows" cargo +nightly-2026-12-22 miri test -p lean-verified-ringbuf --all-features --locked
cargo bench -p lean-verified-ringbuf --bench ring_gcra_bench --locked && python3 scripts/check_bench_budget.py
```

## License

MIT — see [LICENSE](LICENSE).
