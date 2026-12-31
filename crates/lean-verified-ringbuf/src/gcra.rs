//! Generic Cell Rate Algorithm (GCRA) nanosecond rate limiter (`#[forbid(unsafe_code)]`),
//! bit-identical to `VerifiedRingbuf/Gcra.lean`.
//!
//! `delay_variation_tolerance_ns` (`tau`) is the full burst window: for a burst capacity `B >= 1`
//! at emission interval `T`, set `tau = B * T` (or construct via [`GcraConfig::from_burst`]).

use core::num::NonZeroU64;

#[cfg(any(loom, target_has_atomic = "64"))]
use crate::spsc::CachePadded;
#[cfg(any(loom, target_has_atomic = "64"))]
use crate::sync::{AtomicU64, Ordering};

/// Parameters for a GCRA nanosecond rate limiter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GcraConfig {
    /// Time between consecutive unit-cost cells (`T`, strictly positive nanoseconds).
    pub emission_interval_ns: NonZeroU64,
    /// Burst window tolerance (`tau`, nanoseconds). Requests are admitted iff
    /// `new_tat.saturating_sub(tau) <= now_ns` without `u64` overflow.
    pub delay_variation_tolerance_ns: u64,
}

impl GcraConfig {
    /// Constructs a configuration allowing up to `burst` consecutive unit-cost requests
    /// at the same instant, saturating `delay_variation_tolerance_ns` at `u64::MAX`.
    #[inline]
    pub const fn from_burst(emission_interval_ns: NonZeroU64, burst: NonZeroU64) -> Self {
        Self {
            emission_interval_ns,
            delay_variation_tolerance_ns: emission_interval_ns.get().saturating_mul(burst.get()),
        }
    }
}

/// Pure result of evaluating one GCRA step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GcraDecision {
    /// `true` iff the request was admitted and TAT advanced.
    pub allowed: bool,
    /// Theoretical Arrival Time after the step (monotonically non-decreasing).
    pub tat_ns: u64,
    /// Nanoseconds to wait before retrying (`0` iff `allowed == true`; `u64::MAX` iff the
    /// request cannot be admitted under this configuration or clock epoch without overflow,
    /// such as `emission_interval_ns * cost > delay_variation_tolerance_ns`).
    ///
    /// Whenever `!allowed && retry_after_ns != u64::MAX`, retrying at `now_ns + retry_after_ns`
    /// with the same `tat_ns` is guaranteed to succeed (`gcra_retry_after_admits`).
    pub retry_after_ns: u64,
}

/// Pure, `const`-evaluable GCRA decision step matching `VerifiedRingbuf.Gcra.gcraStep`
/// and `gcraRetryAfter` bit-for-bit across the full `0..=u64::MAX` domain.
#[inline]
pub const fn gcra_decide_pure(
    cfg: GcraConfig,
    tat_ns: u64,
    now_ns: u64,
    cost: NonZeroU64,
) -> GcraDecision {
    let t = cfg.emission_interval_ns.get();
    let tau = cfg.delay_variation_tolerance_ns;
    let base = if tat_ns > now_ns { tat_ns } else { now_ns };

    let Some(inc) = t.checked_mul(cost.get()) else {
        return GcraDecision {
            allowed: false,
            tat_ns,
            retry_after_ns: u64::MAX,
        };
    };
    let Some(new_tat) = base.checked_add(inc) else {
        return GcraDecision {
            allowed: false,
            tat_ns,
            retry_after_ns: u64::MAX,
        };
    };

    let allow_at = new_tat.saturating_sub(tau);
    if allow_at <= now_ns {
        return GcraDecision {
            allowed: true,
            tat_ns: new_tat,
            retry_after_ns: 0,
        };
    }

    // If `inc > tau`, even waiting until `now >= tat` gives `(now + inc) - tau > now`,
    // so the request can never be admitted under this configuration.
    let retry_after_ns = if inc > tau {
        u64::MAX
    } else {
        allow_at - now_ns
    };

    GcraDecision {
        allowed: false,
        tat_ns,
        retry_after_ns,
    }
}

/// Pure, `const`-evaluable exact burst headroom matching
/// `VerifiedRingbuf.Gcra.gcraRemainingCells` bit-for-bit across `0..=u64::MAX`.
///
/// Returns the maximum cell `cost` that [`gcra_decide_pure`] would admit at `now_ns`
/// without mutating `tat_ns` (zero `u128`, zero overflow; discharged by
/// `VerifiedRingbuf.Gcra.gcra_remaining_cells_exact`).
#[inline]
pub const fn gcra_remaining_cells_pure(cfg: GcraConfig, tat_ns: u64, now_ns: u64) -> u64 {
    let base = if tat_ns > now_ns { tat_ns } else { now_ns };
    let debt = base - now_ns;
    let tau = cfg.delay_variation_tolerance_ns;
    if tau < debt {
        return 0;
    }
    let burst_budget = tau - debt;
    let horizon_budget = u64::MAX - base;
    let avail_ns = if burst_budget < horizon_budget {
        burst_budget
    } else {
        horizon_budget
    };
    avail_ns / cfg.emission_interval_ns.get()
}

/// Lock-free atomic GCRA rate limiter using compare-and-swap over a cache-line-padded `AtomicU64`.
///
/// Available on all targets with native 64-bit atomics (and under `cfg(loom)`). On 32-bit
/// targets without native 64-bit atomics, use [`gcra_decide_pure`] with external synchronization.
#[cfg(any(loom, target_has_atomic = "64"))]
pub struct AtomicGcra {
    tat_ns: CachePadded<AtomicU64>,
    cfg: GcraConfig,
}

#[cfg(any(loom, target_has_atomic = "64"))]
impl AtomicGcra {
    /// Creates a new rate limiter initialized with `tat_ns = 0`.
    #[cfg(not(loom))]
    pub const fn new(cfg: GcraConfig) -> Self {
        Self::with_initial_tat(cfg, 0)
    }

    /// Creates a new rate limiter initialized with `tat_ns = 0` (loom build).
    #[cfg(loom)]
    pub fn new(cfg: GcraConfig) -> Self {
        Self::with_initial_tat(cfg, 0)
    }

    /// Creates a new rate limiter seeded at `initial_tat_ns`.
    #[cfg(not(loom))]
    pub const fn with_initial_tat(cfg: GcraConfig, initial_tat_ns: u64) -> Self {
        Self {
            tat_ns: CachePadded(AtomicU64::new(initial_tat_ns)),
            cfg,
        }
    }

    /// Creates a new rate limiter seeded at `initial_tat_ns` (loom build).
    #[cfg(loom)]
    pub fn with_initial_tat(cfg: GcraConfig, initial_tat_ns: u64) -> Self {
        Self {
            tat_ns: CachePadded(AtomicU64::new(initial_tat_ns)),
            cfg,
        }
    }

    /// Returns the limiter configuration.
    #[inline]
    pub const fn config(&self) -> GcraConfig {
        self.cfg
    }

    /// Returns the current observed Theoretical Arrival Time (`Acquire`).
    #[inline]
    pub fn tat_ns(&self) -> u64 {
        self.tat_ns.0.load(Ordering::Acquire)
    }

    /// Returns the exact number of cells currently admittable at `now_ns` without mutating TAT.
    #[inline]
    pub fn remaining_cells(&self, now_ns: u64) -> u64 {
        let current = self.tat_ns.0.load(Ordering::Acquire);
        gcra_remaining_cells_pure(self.cfg, current, now_ns)
    }

    /// Atomically evaluates a request of `cost` cells at monotonic timestamp `now_ns`.
    ///
    /// Uses a lock-free `compare_exchange_weak(AcqRel, Acquire)` loop so concurrent callers
    /// linearize strictly monotonically without locks, panics, or `unsafe` code.
    #[inline]
    pub fn check_and_update(&self, now_ns: u64, cost: NonZeroU64) -> GcraDecision {
        let mut current = self.tat_ns.0.load(Ordering::Acquire);
        loop {
            let decision = gcra_decide_pure(self.cfg, current, now_ns, cost);
            if !decision.allowed {
                return decision;
            }
            match self.tat_ns.0.compare_exchange_weak(
                current,
                decision.tat_ns,
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => return decision,
                Err(observed) => current = observed,
            }
        }
    }
}
