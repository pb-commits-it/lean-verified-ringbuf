use std::num::NonZeroU64;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::thread;

use lean_verified_ringbuf::{gcra_decide_pure, gcra_remaining_cells_pure, AtomicGcra, GcraConfig};

fn nz(v: u64) -> NonZeroU64 {
    NonZeroU64::new(v).expect("non-zero")
}

#[test]
fn gcra_u64_max_and_cost_max_overflow_fail_closed() {
    let cfg = GcraConfig {
        emission_interval_ns: nz(10),
        delay_variation_tolerance_ns: 100,
    };

    // Spec edge case: now_ns = u64::MAX - 5, cost = NonZeroU64::MAX.
    let d_max_cost = gcra_decide_pure(cfg, 0, u64::MAX - 5, NonZeroU64::MAX);
    assert!(!d_max_cost.allowed);
    assert_eq!(d_max_cost.tat_ns, 0);
    assert_eq!(d_max_cost.retry_after_ns, u64::MAX);

    // Near u64::MAX horizon: naive saturating add would admit unlimited cells; fail-closed stops at u64::MAX.
    let cfg_unit = GcraConfig {
        emission_interval_ns: nz(1),
        delay_variation_tolerance_ns: 10,
    };
    let limiter = AtomicGcra::new(cfg_unit);
    let mut accepted = 0u64;
    for _ in 0..32 {
        let d = limiter.check_and_update(u64::MAX - 5, nz(1));
        if d.allowed {
            accepted += 1;
            assert_eq!(d.retry_after_ns, 0);
        } else {
            assert!(d.retry_after_ns > 0);
        }
    }
    // Exactly 5 steps fit from u64::MAX - 5 up to u64::MAX before base + 1 overflows u64.
    assert_eq!(accepted, 5);
    assert_eq!(limiter.tat_ns(), u64::MAX);

    // Even at tau = u64::MAX, once tat reaches u64::MAX, adding cost >= 1 overflows and is rejected.
    let cfg_huge_tau = GcraConfig {
        emission_interval_ns: nz(1),
        delay_variation_tolerance_ns: u64::MAX,
    };
    let d_horizon = gcra_decide_pure(cfg_huge_tau, u64::MAX, u64::MAX, nz(1));
    assert!(!d_horizon.allowed);
    assert_eq!(d_horizon.tat_ns, u64::MAX);
    assert_eq!(d_horizon.retry_after_ns, u64::MAX);
}

#[test]
fn gcra_burst_window_retry_after_and_clock_skew() {
    let cfg = GcraConfig::from_burst(nz(100), nz(3)); // T=100ns, tau=300ns -> burst 3
    let limiter = AtomicGcra::new(cfg);

    // 3 consecutive bursts at t = 1_000 succeed.
    for i in 1..=3 {
        let d = limiter.check_and_update(1_000, nz(1));
        assert!(d.allowed);
        assert_eq!(d.tat_ns, 1_000 + i * 100);
        assert_eq!(d.retry_after_ns, 0);
    }

    // 4th request at t = 1_000 is rejected with exact retry_after_ns = 100.
    let d4 = limiter.check_and_update(1_000, nz(1));
    assert!(!d4.allowed);
    assert_eq!(d4.tat_ns, 1_300);
    assert_eq!(d4.retry_after_ns, 100);

    // Out-of-order monotonic clock skew (now < tat, even now < previous now) preserves TAT monotonicity.
    let d_skew = limiter.check_and_update(950, nz(1));
    assert!(!d_skew.allowed);
    assert_eq!(d_skew.tat_ns, 1_300);
    assert_eq!(d_skew.retry_after_ns, 150);

    // Retrying at t = 1_000 + d4.retry_after_ns succeeds immediately!
    let d_retry = limiter.check_and_update(1_000 + d4.retry_after_ns, nz(1));
    assert!(d_retry.allowed);
    assert_eq!(d_retry.tat_ns, 1_400);
    assert_eq!(d_retry.retry_after_ns, 0);
}

#[test]
fn gcra_concurrent_cas_enforces_window_rate_bound() {
    let t_ns = 50u64;
    let burst = 8u64;
    let cfg = GcraConfig::from_burst(nz(t_ns), nz(burst));
    let limiter = Arc::new(AtomicGcra::new(cfg));
    let accepted = Arc::new(AtomicU64::new(0));

    let threads = 4;
    let steps_per_thread = 64u64;
    let mut handles = Vec::new();
    for _ in 0..threads {
        let lim = Arc::clone(&limiter);
        let acc = Arc::clone(&accepted);
        handles.push(thread::spawn(move || {
            let mut prev_tat = 0u64;
            for step in 0..steps_per_thread {
                let now = 10_000 + step * 25;
                let d = lim.check_and_update(now, nz(1));
                assert!(
                    d.tat_ns >= prev_tat,
                    "TAT must be monotonically non-decreasing"
                );
                prev_tat = d.tat_ns;
                if d.allowed {
                    acc.fetch_add(1, Ordering::Relaxed);
                }
            }
        }));
    }
    for h in handles {
        h.join().unwrap();
    }

    let total_acc = accepted.load(Ordering::Relaxed);
    let window_span = (steps_per_thread - 1) * 25;
    // Matches VerifiedRingbuf.Gcra.gcra_window_rate_bound_unordered (no timestamp ordering assumed):
    assert!(
        total_acc * t_ns <= window_span + cfg.delay_variation_tolerance_ns,
        "window rate bound violated: accepted={total_acc}, span={window_span}, tau={}",
        cfg.delay_variation_tolerance_ns
    );
    assert!(total_acc >= burst);
}

#[test]
fn gcra_const_fn_evaluation() {
    const CFG: GcraConfig =
        GcraConfig::from_burst(NonZeroU64::new(25).unwrap(), NonZeroU64::new(2).unwrap());
    const D1: lean_verified_ringbuf::GcraDecision =
        gcra_decide_pure(CFG, 0, 100, NonZeroU64::new(2).unwrap());
    const {
        assert!(D1.allowed);
        assert!(D1.tat_ns == 150);
        assert!(D1.retry_after_ns == 0);
    }
    assert_eq!(D1.tat_ns, 150);
}

#[test]
fn gcra_cost_exceeds_burst_returns_u64_max_no_livelock() {
    // Regression: T=100, tau=300 (burst=3), cost=4 can never be admitted; must return u64::MAX.
    let cfg = GcraConfig::from_burst(nz(100), nz(3));
    for now in [0u64, 1_000, 1_100, 99_999] {
        let d = gcra_decide_pure(cfg, 0, now, nz(4));
        assert!(!d.allowed);
        assert_eq!(d.tat_ns, 0);
        assert_eq!(d.retry_after_ns, u64::MAX);
    }

    // Overflowing base + inc near u64::MAX also cannot succeed at any future timestamp >= now.
    let cfg_horizon = GcraConfig {
        emission_interval_ns: nz(10),
        delay_variation_tolerance_ns: 10,
    };
    let d_ovf = gcra_decide_pure(cfg_horizon, u64::MAX - 5, u64::MAX - 10, nz(1));
    assert!(!d_ovf.allowed);
    assert_eq!(d_ovf.retry_after_ns, u64::MAX);

    // Finite retry_after_ns (< u64::MAX) is guaranteed to succeed at now + retry_after_ns.
    let d_rej = gcra_decide_pure(cfg, 1_300, 1_000, nz(2));
    assert!(!d_rej.allowed);
    assert_eq!(d_rej.retry_after_ns, 200);
    let d_retry = gcra_decide_pure(cfg, 1_300, 1_000 + d_rej.retry_after_ns, nz(2));
    assert!(d_retry.allowed);
    assert_eq!(d_retry.retry_after_ns, 0);
}

#[test]
fn gcra_remaining_cells_const_horizon_and_tau_lt_t() {
    // Compile-time const evaluation
    const CFG: GcraConfig =
        GcraConfig::from_burst(NonZeroU64::new(50).unwrap(), NonZeroU64::new(4).unwrap());
    const REM0: u64 = gcra_remaining_cells_pure(CFG, 0, 1_000);
    const REM_MID: u64 = gcra_remaining_cells_pure(CFG, 1_125, 1_000);
    const {
        assert!(REM0 == 4);
        assert!(REM_MID == 1);
    }
    assert_eq!(REM0, 4);
    assert_eq!(REM_MID, 1);

    // tau < T must yield 0 remaining cells at every timestamp.
    let cfg_small_tau = GcraConfig {
        emission_interval_ns: nz(100),
        delay_variation_tolerance_ns: 99,
    };
    assert_eq!(gcra_remaining_cells_pure(cfg_small_tau, 0, 0), 0);
    assert_eq!(gcra_remaining_cells_pure(cfg_small_tau, 0, 10_000), 0);
    assert!(!gcra_decide_pure(cfg_small_tau, 0, 10_000, nz(1)).allowed);

    // Near u64::MAX horizon: bounded by (u64::MAX - max(tat, now)) / T.
    let cfg_horizon = GcraConfig {
        emission_interval_ns: nz(10),
        delay_variation_tolerance_ns: 1_000,
    };
    let rem_near_max = gcra_remaining_cells_pure(cfg_horizon, 0, u64::MAX - 25);
    assert_eq!(rem_near_max, 2);
    assert!(gcra_decide_pure(cfg_horizon, 0, u64::MAX - 25, nz(2)).allowed);
    assert!(!gcra_decide_pure(cfg_horizon, 0, u64::MAX - 25, nz(3)).allowed);
    assert_eq!(
        gcra_remaining_cells_pure(cfg_horizon, u64::MAX, u64::MAX),
        0
    );

    // AtomicGcra::remaining_cells tracks non-mutating headroom accurately.
    let limiter = AtomicGcra::new(CFG);
    assert_eq!(limiter.remaining_cells(1_000), 4);
    assert_eq!(limiter.tat_ns(), 0);
    assert!(limiter.check_and_update(1_000, nz(2)).allowed);
    assert_eq!(limiter.remaining_cells(1_000), 2);
    assert_eq!(limiter.remaining_cells(1_050), 3);
    assert_eq!(limiter.tat_ns(), 1_100);
}

#[test]
fn gcra_weighted_concurrent_cas_enforces_weighted_window_rate_bound() {
    let t_ns = 40u64;
    let burst = 12u64;
    let cfg = GcraConfig::from_burst(nz(t_ns), nz(burst));
    let limiter = Arc::new(AtomicGcra::new(cfg));
    let accepted_weight = Arc::new(AtomicU64::new(0));

    let threads = 4u64;
    let steps_per_thread = 64u64;
    let mut handles = Vec::new();
    for tid in 0..threads {
        let lim = Arc::clone(&limiter);
        let acc = Arc::clone(&accepted_weight);
        handles.push(thread::spawn(move || {
            let mut prev_tat = 0u64;
            for step in 0..steps_per_thread {
                let now = 20_000 + step * 30;
                let _ = lim.remaining_cells(now);
                let cost = ((step + tid) % 4) + 1;
                let d = lim.check_and_update(now, nz(cost));
                assert!(
                    d.tat_ns >= prev_tat,
                    "TAT must be monotonically non-decreasing"
                );
                prev_tat = d.tat_ns;
                if d.allowed {
                    acc.fetch_add(cost, Ordering::Relaxed);
                }
            }
        }));
    }
    for h in handles {
        h.join().unwrap();
    }

    let total_weight = accepted_weight.load(Ordering::Relaxed);
    let window_span = (steps_per_thread - 1) * 30;
    // Matches VerifiedRingbuf.Gcra.gcra_weighted_window_rate_bound_unordered:
    assert!(
        total_weight * t_ns <= window_span + cfg.delay_variation_tolerance_ns,
        "weighted window rate bound violated: weight={total_weight}, span={window_span}, tau={}",
        cfg.delay_variation_tolerance_ns
    );
    assert!(total_weight >= burst);
}
