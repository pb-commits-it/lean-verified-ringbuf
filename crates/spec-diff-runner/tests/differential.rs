use std::num::NonZeroU64;
use std::sync::{Mutex, OnceLock};

use lean_verified_ringbuf::{
    gcra_decide_pure, gcra_remaining_cells_pure, AtomicGcra, GcraConfig, RingStorage,
    RingStorageU32,
};
use proptest::prelude::*;
use spec_diff_runner::{
    GcraTraceReq, GcraTraceResp, OracleClient, SpscTraceReq, SpscTraceResp, WireGcraStep,
    WireSpscOp,
};

fn oracle() -> &'static Mutex<OracleClient> {
    static INSTANCE: OnceLock<Mutex<OracleClient>> = OnceLock::new();
    INSTANCE.get_or_init(|| Mutex::new(OracleClient::spawn()))
}

#[derive(Clone, Debug)]
enum ModelOp {
    Push(u64),
    Pop,
    PushSlice(Vec<u64>),
    PopSlice(usize),
}

#[derive(Clone, Debug)]
enum ExtModelOp {
    Push(u64),
    Pop,
    PushSlice(Vec<u64>),
    PopSlice(usize),
    Peek,
    PeekSlice(usize),
    Discard(usize),
    AvailableSlots,
    ReadableLen,
    ResetProdWatermark,
    ResetConsWatermark,
}

fn edge_u64(cap_hint: u64) -> impl Strategy<Value = u64> {
    prop_oneof![
        3 => Just(0u64),
        2 => Just(1u64),
        3 => Just(cap_hint.saturating_sub(1)),
        3 => Just(cap_hint),
        3 => Just(cap_hint.saturating_add(1)),
        5 => (u64::MAX - 8)..=u64::MAX,
        4 => any::<u64>(),
    ]
}

fn edge_u32(cap_hint: u32) -> impl Strategy<Value = u32> {
    prop_oneof![
        3 => Just(0u32),
        2 => Just(1u32),
        3 => Just(cap_hint.saturating_sub(1)),
        3 => Just(cap_hint),
        3 => Just(cap_hint.saturating_add(1)),
        6 => (u32::MAX - 8)..=u32::MAX,
        4 => any::<u32>(),
    ]
}

fn spsc_op_strategy() -> impl Strategy<Value = ModelOp> {
    prop_oneof![
        4 => any::<u64>().prop_map(ModelOp::Push),
        4 => Just(ModelOp::Pop),
        2 => prop::collection::vec(any::<u64>(), 0..=10).prop_map(ModelOp::PushSlice),
        2 => (0usize..=10).prop_map(ModelOp::PopSlice),
    ]
}

fn spsc_ext_op_strategy() -> impl Strategy<Value = ExtModelOp> {
    prop_oneof![
        4 => any::<u64>().prop_map(ExtModelOp::Push),
        3 => Just(ExtModelOp::Pop),
        2 => prop::collection::vec(any::<u64>(), 0..=10).prop_map(ExtModelOp::PushSlice),
        2 => (0usize..=10).prop_map(ExtModelOp::PopSlice),
        2 => Just(ExtModelOp::Peek),
        2 => (0usize..=10).prop_map(ExtModelOp::PeekSlice),
        2 => (0usize..=10).prop_map(ExtModelOp::Discard),
        1 => Just(ExtModelOp::AvailableSlots),
        1 => Just(ExtModelOp::ReadableLen),
        1 => Just(ExtModelOp::ResetProdWatermark),
        1 => Just(ExtModelOp::ResetConsWatermark),
    ]
}

fn verify_spsc_const<const CAP: usize>(k: usize, init_idx: u64, ops: &[ModelOp]) {
    let wire_ops: Vec<WireSpscOp> = ops
        .iter()
        .map(|op| match op {
            ModelOp::Push(v) => WireSpscOp::Push { v: v.to_string() },
            ModelOp::Pop => WireSpscOp::Pop,
            ModelOp::PushSlice(vs) => WireSpscOp::PushSlice {
                vs: vs.iter().map(ToString::to_string).collect(),
            },
            ModelOp::PopSlice(n) => WireSpscOp::PopSlice { n: *n },
        })
        .collect();

    let req = SpscTraceReq {
        kind: "spsc",
        k,
        init_idx: init_idx.to_string(),
        ops: wire_ops,
    };
    let resp: SpscTraceResp = oracle().lock().expect("oracle lock").call(&req);
    assert!(resp.ok, "oracle error: {:?}", resp.error);
    assert_eq!(resp.results.len(), ops.len());

    let mut storage = RingStorage::<u64, CAP>::new_with_initial_index(init_idx);
    let (mut tx, mut rx) = storage.split();

    for (step_idx, (op, expected)) in ops.iter().zip(resp.results.iter()).enumerate() {
        match op {
            ModelOp::Push(v) => {
                let ok = tx.try_push(*v).is_ok();
                let len = rx.readable_len();
                assert_eq!(
                    expected["ok"].as_bool(),
                    Some(ok),
                    "push ok mismatch at step {step_idx} (CAP={CAP}, seed={init_idx})"
                );
                assert_eq!(
                    expected["len"].as_u64(),
                    Some(len as u64),
                    "push len mismatch at step {step_idx}"
                );
                assert_eq!(tx.available_slots(), CAP - len);
            }
            ModelOp::Pop => {
                let popped = rx.try_pop();
                let len = rx.readable_len();
                let exp_v = expected["v"].as_str().map(|s| s.parse::<u64>().unwrap());
                assert_eq!(
                    exp_v, popped,
                    "pop value mismatch at step {step_idx} (CAP={CAP}, seed={init_idx})"
                );
                assert_eq!(expected["len"].as_u64(), Some(len as u64));
                assert_eq!(tx.available_slots(), CAP - len);
            }
            ModelOp::PushSlice(vs) => {
                let n = tx.push_slice(vs);
                let len = rx.readable_len();
                assert_eq!(expected["n"].as_u64(), Some(n as u64));
                assert_eq!(expected["len"].as_u64(), Some(len as u64));
            }
            ModelOp::PopSlice(count) => {
                let mut dst = vec![0u64; *count];
                let n = rx.pop_slice(&mut dst);
                let got: Vec<u64> = dst[..n].to_vec();
                let exp: Vec<u64> = expected["vs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|j| j.as_str().unwrap().parse::<u64>().unwrap())
                    .collect();
                let len = rx.readable_len();
                assert_eq!(exp, got, "pop_slice mismatch at step {step_idx}");
                assert_eq!(expected["len"].as_u64(), Some(len as u64));
            }
        }
    }
}

fn verify_spsc_ext_const<const CAP: usize>(k: usize, init_idx: u64, ops: &[ExtModelOp]) {
    let wire_ops: Vec<WireSpscOp> = ops
        .iter()
        .map(|op| match op {
            ExtModelOp::Push(v) => WireSpscOp::Push { v: v.to_string() },
            ExtModelOp::Pop => WireSpscOp::Pop,
            ExtModelOp::PushSlice(vs) => WireSpscOp::PushSlice {
                vs: vs.iter().map(ToString::to_string).collect(),
            },
            ExtModelOp::PopSlice(n) => WireSpscOp::PopSlice { n: *n },
            ExtModelOp::Peek => WireSpscOp::Peek,
            ExtModelOp::PeekSlice(n) => WireSpscOp::PeekSlice { n: *n },
            ExtModelOp::Discard(n) => WireSpscOp::Discard { n: *n },
            ExtModelOp::AvailableSlots => WireSpscOp::AvailableSlots,
            ExtModelOp::ReadableLen => WireSpscOp::ReadableLen,
            ExtModelOp::ResetProdWatermark => WireSpscOp::ResetProdWatermark,
            ExtModelOp::ResetConsWatermark => WireSpscOp::ResetConsWatermark,
        })
        .collect();

    let req = SpscTraceReq {
        kind: "spsc",
        k,
        init_idx: init_idx.to_string(),
        ops: wire_ops,
    };
    let resp: SpscTraceResp = oracle().lock().expect("oracle lock").call(&req);
    assert!(resp.ok, "oracle error: {:?}", resp.error);
    assert_eq!(resp.results.len(), ops.len());

    let mut storage = RingStorage::<u64, CAP>::new_with_initial_index(init_idx);
    let (mut tx, mut rx) = storage.split();

    for (step_idx, (op, expected)) in ops.iter().zip(resp.results.iter()).enumerate() {
        match op {
            ExtModelOp::Push(v) => {
                let ok = tx.try_push(*v).is_ok();
                assert_eq!(
                    expected["ok"].as_bool(),
                    Some(ok),
                    "ext push ok mismatch at step {step_idx} (CAP={CAP}, seed={init_idx})"
                );
            }
            ExtModelOp::Pop => {
                let popped = rx.try_pop();
                let exp_v = expected["v"].as_str().map(|s| s.parse::<u64>().unwrap());
                assert_eq!(
                    exp_v, popped,
                    "ext pop mismatch at step {step_idx} (CAP={CAP}, seed={init_idx})"
                );
            }
            ExtModelOp::PushSlice(vs) => {
                let n = tx.push_slice(vs);
                assert_eq!(
                    expected["n"].as_u64(),
                    Some(n as u64),
                    "ext push_slice mismatch at step {step_idx}"
                );
            }
            ExtModelOp::PopSlice(count) => {
                let mut dst = vec![0u64; *count];
                let n = rx.pop_slice(&mut dst);
                let got: Vec<u64> = dst[..n].to_vec();
                let exp: Vec<u64> = expected["vs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|j| j.as_str().unwrap().parse::<u64>().unwrap())
                    .collect();
                assert_eq!(exp, got, "ext pop_slice mismatch at step {step_idx}");
            }
            ExtModelOp::Peek => {
                let peeked = rx.peek().copied();
                let exp_v = expected["v"].as_str().map(|s| s.parse::<u64>().unwrap());
                assert_eq!(exp_v, peeked, "ext peek mismatch at step {step_idx}");
            }
            ExtModelOp::PeekSlice(count) => {
                let mut dst = vec![0u64; *count];
                let n = rx.peek_slice(&mut dst);
                let got: Vec<u64> = dst[..n].to_vec();
                let exp: Vec<u64> = expected["vs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|j| j.as_str().unwrap().parse::<u64>().unwrap())
                    .collect();
                assert_eq!(exp, got, "ext peek_slice mismatch at step {step_idx}");
            }
            ExtModelOp::Discard(count) => {
                let n = rx.discard(*count);
                assert_eq!(
                    expected["n"].as_u64(),
                    Some(n as u64),
                    "ext discard mismatch at step {step_idx}"
                );
            }
            ExtModelOp::AvailableSlots => {
                let free = tx.available_slots();
                assert_eq!(
                    expected["free"].as_u64(),
                    Some(free as u64),
                    "ext available_slots mismatch at step {step_idx}"
                );
            }
            ExtModelOp::ReadableLen => {
                let len = rx.readable_len();
                assert_eq!(
                    expected["len"].as_u64(),
                    Some(len as u64),
                    "ext readable_len mismatch at step {step_idx}"
                );
            }
            ExtModelOp::ResetProdWatermark => {
                tx.reset_watermark();
            }
            ExtModelOp::ResetConsWatermark => {
                rx.reset_watermark();
            }
        }
    }

    let pm = tx.metrics();
    let cm = rx.metrics();
    assert_eq!(pm.high_watermark, resp.prod_hwm, "prod_hwm mismatch");
    assert_eq!(cm.high_watermark, resp.cons_hwm, "cons_hwm mismatch");
    assert_eq!(pm.pushed_total, resp.pushed, "pushed_total mismatch");
    assert_eq!(cm.popped_total, resp.popped, "popped_total mismatch");
    assert_eq!(
        cm.discarded_total, resp.discarded,
        "discarded_total mismatch"
    );
    assert_eq!(
        pm.full_rejections, resp.full_rejections,
        "full_rejections mismatch"
    );
    assert_eq!(cm.empty_polls, resp.empty_polls, "empty_polls mismatch");
    assert!(cm.high_watermark <= resp.true_hwm && resp.true_hwm <= CAP);
    assert!(pm.high_watermark <= CAP);

    let final_len = rx.readable_len();
    assert_eq!(final_len, resp.len, "final len mismatch");
    assert_eq!(
        pm.pushed_total,
        cm.popped_total + cm.discarded_total + final_len as u64
    );
}

fn verify_spsc32_ext_const<const CAP: usize>(k: usize, init_idx: u32, ops: &[ExtModelOp]) {
    let wire_ops: Vec<WireSpscOp> = ops
        .iter()
        .map(|op| match op {
            ExtModelOp::Push(v) => WireSpscOp::Push { v: v.to_string() },
            ExtModelOp::Pop => WireSpscOp::Pop,
            ExtModelOp::PushSlice(vs) => WireSpscOp::PushSlice {
                vs: vs.iter().map(ToString::to_string).collect(),
            },
            ExtModelOp::PopSlice(n) => WireSpscOp::PopSlice { n: *n },
            ExtModelOp::Peek => WireSpscOp::Peek,
            ExtModelOp::PeekSlice(n) => WireSpscOp::PeekSlice { n: *n },
            ExtModelOp::Discard(n) => WireSpscOp::Discard { n: *n },
            ExtModelOp::AvailableSlots => WireSpscOp::AvailableSlots,
            ExtModelOp::ReadableLen => WireSpscOp::ReadableLen,
            ExtModelOp::ResetProdWatermark => WireSpscOp::ResetProdWatermark,
            ExtModelOp::ResetConsWatermark => WireSpscOp::ResetConsWatermark,
        })
        .collect();

    let req = SpscTraceReq {
        kind: "spsc32",
        k,
        init_idx: init_idx.to_string(),
        ops: wire_ops,
    };
    let resp: SpscTraceResp = oracle().lock().expect("oracle lock").call(&req);
    assert!(resp.ok, "oracle error: {:?}", resp.error);
    assert_eq!(resp.results.len(), ops.len());

    let mut storage = RingStorageU32::<u64, CAP>::new_with_initial_index(u64::from(init_idx));
    let (mut tx, mut rx) = storage.split();

    for (step_idx, (op, expected)) in ops.iter().zip(resp.results.iter()).enumerate() {
        match op {
            ExtModelOp::Push(v) => {
                let ok = tx.try_push(*v).is_ok();
                assert_eq!(
                    expected["ok"].as_bool(),
                    Some(ok),
                    "spsc32 push ok mismatch at step {step_idx} (CAP={CAP}, seed={init_idx})"
                );
            }
            ExtModelOp::Pop => {
                let popped = rx.try_pop();
                let exp_v = expected["v"].as_str().map(|s| s.parse::<u64>().unwrap());
                assert_eq!(
                    exp_v, popped,
                    "spsc32 pop mismatch at step {step_idx} (CAP={CAP}, seed={init_idx})"
                );
            }
            ExtModelOp::PushSlice(vs) => {
                let n = tx.push_slice(vs);
                assert_eq!(
                    expected["n"].as_u64(),
                    Some(n as u64),
                    "spsc32 push_slice mismatch at step {step_idx}"
                );
            }
            ExtModelOp::PopSlice(count) => {
                let mut dst = vec![0u64; *count];
                let n = rx.pop_slice(&mut dst);
                let got: Vec<u64> = dst[..n].to_vec();
                let exp: Vec<u64> = expected["vs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|j| j.as_str().unwrap().parse::<u64>().unwrap())
                    .collect();
                assert_eq!(exp, got, "spsc32 pop_slice mismatch at step {step_idx}");
            }
            ExtModelOp::Peek => {
                let peeked = rx.peek().copied();
                let exp_v = expected["v"].as_str().map(|s| s.parse::<u64>().unwrap());
                assert_eq!(exp_v, peeked, "spsc32 peek mismatch at step {step_idx}");
            }
            ExtModelOp::PeekSlice(count) => {
                let mut dst = vec![0u64; *count];
                let n = rx.peek_slice(&mut dst);
                let got: Vec<u64> = dst[..n].to_vec();
                let exp: Vec<u64> = expected["vs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|j| j.as_str().unwrap().parse::<u64>().unwrap())
                    .collect();
                assert_eq!(exp, got, "spsc32 peek_slice mismatch at step {step_idx}");
            }
            ExtModelOp::Discard(count) => {
                let n = rx.discard(*count);
                assert_eq!(
                    expected["n"].as_u64(),
                    Some(n as u64),
                    "spsc32 discard mismatch at step {step_idx}"
                );
            }
            ExtModelOp::AvailableSlots => {
                let free = tx.available_slots();
                assert_eq!(
                    expected["free"].as_u64(),
                    Some(free as u64),
                    "spsc32 available_slots mismatch at step {step_idx}"
                );
            }
            ExtModelOp::ReadableLen => {
                let len = rx.readable_len();
                assert_eq!(
                    expected["len"].as_u64(),
                    Some(len as u64),
                    "spsc32 readable_len mismatch at step {step_idx}"
                );
            }
            ExtModelOp::ResetProdWatermark => {
                tx.reset_watermark();
            }
            ExtModelOp::ResetConsWatermark => {
                rx.reset_watermark();
            }
        }
    }

    let pm = tx.metrics();
    let cm = rx.metrics();
    assert_eq!(pm.high_watermark, resp.prod_hwm, "spsc32 prod_hwm mismatch");
    assert_eq!(cm.high_watermark, resp.cons_hwm, "spsc32 cons_hwm mismatch");
    assert_eq!(pm.pushed_total, resp.pushed, "spsc32 pushed mismatch");
    assert_eq!(cm.popped_total, resp.popped, "spsc32 popped mismatch");
    assert_eq!(
        cm.discarded_total, resp.discarded,
        "spsc32 discarded mismatch"
    );
    assert_eq!(
        pm.full_rejections, resp.full_rejections,
        "spsc32 full_rejections mismatch"
    );
    assert_eq!(
        cm.empty_polls, resp.empty_polls,
        "spsc32 empty_polls mismatch"
    );
    assert!(cm.high_watermark <= resp.true_hwm && resp.true_hwm <= CAP);
    assert!(pm.high_watermark <= CAP);

    let final_len = rx.readable_len();
    assert_eq!(final_len, resp.len, "spsc32 final len mismatch");
    assert_eq!(
        pm.pushed_total,
        cm.popped_total + cm.discarded_total + final_len as u64
    );
}

fn verify_gcra_trace(t: u64, tau: u64, init_tat: u64, steps: &[(u64, u64)]) {
    let req = GcraTraceReq {
        kind: "gcra",
        t: t.to_string(),
        tau: tau.to_string(),
        init_tat: init_tat.to_string(),
        steps: steps
            .iter()
            .map(|(now, cost)| WireGcraStep {
                now: now.to_string(),
                cost: cost.to_string(),
            })
            .collect(),
    };
    let resp: GcraTraceResp = oracle().lock().expect("oracle lock").call(&req);
    assert!(resp.ok, "oracle error: {:?}", resp.error);
    assert_eq!(resp.results.len(), steps.len());

    let cfg = GcraConfig {
        emission_interval_ns: NonZeroU64::new(t).unwrap(),
        delay_variation_tolerance_ns: tau,
    };
    let atomic = AtomicGcra::with_initial_tat(cfg, init_tat);
    let mut pure_tat = init_tat;

    for (idx, (&(now, cost), exp)) in steps.iter().zip(resp.results.iter()).enumerate() {
        let nz_cost = NonZeroU64::new(cost).unwrap();
        let prev_tat = pure_tat;
        let rem_pure = gcra_remaining_cells_pure(cfg, prev_tat, now);
        let rem_atomic = atomic.remaining_cells(now);
        assert_eq!(
            rem_pure, rem_atomic,
            "pure vs atomic remaining_cells mismatch at step {idx}"
        );
        assert_eq!(
            rem_pure.to_string(),
            exp.remaining,
            "remaining_cells mismatch vs Lean oracle at step {idx}"
        );
        if rem_pure > 0 {
            let d_exact = gcra_decide_pure(cfg, prev_tat, now, NonZeroU64::new(rem_pure).unwrap());
            assert!(
                d_exact.allowed,
                "remaining_cells={rem_pure} must be admitted at step {idx}"
            );
            if let Some(over) = rem_pure.checked_add(1).and_then(NonZeroU64::new) {
                let d_over = gcra_decide_pure(cfg, prev_tat, now, over);
                assert!(
                    !d_over.allowed,
                    "remaining_cells+1={over} must be rejected at step {idx}"
                );
            }
        } else {
            let d_one = gcra_decide_pure(cfg, prev_tat, now, NonZeroU64::new(1).unwrap());
            assert!(
                !d_one.allowed,
                "remaining_cells=0 must reject cost=1 at step {idx}"
            );
        }

        let d_pure = gcra_decide_pure(cfg, prev_tat, now, nz_cost);
        pure_tat = d_pure.tat_ns;
        let d_atomic = atomic.check_and_update(now, nz_cost);

        assert_eq!(d_pure, d_atomic, "pure vs atomic mismatch at step {idx}");
        assert_eq!(
            d_pure.allowed, exp.allowed,
            "allowed mismatch at step {idx}"
        );
        assert_eq!(
            d_pure.tat_ns.to_string(),
            exp.tat,
            "tat mismatch at step {idx}"
        );
        assert_eq!(
            d_pure.retry_after_ns.to_string(),
            exp.retry,
            "retry mismatch at step {idx}"
        );
        if !d_pure.allowed && d_pure.retry_after_ns != u64::MAX {
            let retry_now = now
                .checked_add(d_pure.retry_after_ns)
                .expect("finite retry_after_ns must not overflow now");
            let d_retry = gcra_decide_pure(cfg, prev_tat, retry_now, nz_cost);
            assert!(
                d_retry.allowed,
                "finite retry_after_ns={} did not admit at now={retry_now}",
                d_pure.retry_after_ns
            );
        }
    }
}

#[test]
fn diff_spsc_5000_traces_zero_divergence() {
    let mut runner = proptest::test_runner::TestRunner::new(ProptestConfig {
        cases: 5_000,
        failure_persistence: None,
        ..ProptestConfig::default()
    });
    let strat = prop_oneof![Just(1usize), Just(2), Just(3), Just(4), Just(6)].prop_flat_map(|k| {
        let cap = 1u64 << k;
        (
            Just(k),
            edge_u64(cap),
            prop::collection::vec(spsc_op_strategy(), 1..=32),
        )
    });
    runner
        .run(&strat, |(k, init_idx, ops)| {
            match k {
                1 => verify_spsc_const::<2>(1, init_idx, &ops),
                2 => verify_spsc_const::<4>(2, init_idx, &ops),
                3 => verify_spsc_const::<8>(3, init_idx, &ops),
                4 => verify_spsc_const::<16>(4, init_idx, &ops),
                6 => verify_spsc_const::<64>(6, init_idx, &ops),
                _ => unreachable!(),
            }
            Ok(())
        })
        .expect("5,000 differential SPSC traces must match Lean oracle with 0 divergence");
}

#[test]
fn diff_spsc_ext_5000_traces_zero_divergence() {
    let mut runner = proptest::test_runner::TestRunner::new(ProptestConfig {
        cases: 5_000,
        failure_persistence: None,
        ..ProptestConfig::default()
    });
    let strat = prop_oneof![Just(1usize), Just(2), Just(3), Just(4), Just(6)].prop_flat_map(|k| {
        let cap = 1u64 << k;
        (
            Just(k),
            edge_u64(cap),
            prop::collection::vec(spsc_ext_op_strategy(), 1..=36),
        )
    });
    runner
        .run(&strat, |(k, init_idx, ops)| {
            match k {
                1 => verify_spsc_ext_const::<2>(1, init_idx, &ops),
                2 => verify_spsc_ext_const::<4>(2, init_idx, &ops),
                3 => verify_spsc_ext_const::<8>(3, init_idx, &ops),
                4 => verify_spsc_ext_const::<16>(4, init_idx, &ops),
                6 => verify_spsc_ext_const::<64>(6, init_idx, &ops),
                _ => unreachable!(),
            }
            Ok(())
        })
        .expect("5,000 differential extended SPSC traces must match Lean oracle with 0 divergence");
}

#[test]
fn diff_spsc32_5000_traces_zero_divergence() {
    let mut runner = proptest::test_runner::TestRunner::new(ProptestConfig {
        cases: 5_000,
        failure_persistence: None,
        ..ProptestConfig::default()
    });
    let strat = prop_oneof![Just(1usize), Just(2), Just(3), Just(4), Just(6)].prop_flat_map(|k| {
        let cap = 1u32 << k;
        (
            Just(k),
            edge_u32(cap),
            prop::collection::vec(spsc_ext_op_strategy(), 1..=36),
        )
    });
    runner
        .run(&strat, |(k, init_idx, ops)| {
            match k {
                1 => verify_spsc32_ext_const::<2>(1, init_idx, &ops),
                2 => verify_spsc32_ext_const::<4>(2, init_idx, &ops),
                3 => verify_spsc32_ext_const::<8>(3, init_idx, &ops),
                4 => verify_spsc32_ext_const::<16>(4, init_idx, &ops),
                6 => verify_spsc32_ext_const::<64>(6, init_idx, &ops),
                _ => unreachable!(),
            }
            Ok(())
        })
        .expect("5,000 differential spsc32 traces must match Lean oracle with 0 divergence");
}

#[test]
fn diff_gcra_5000_traces_zero_divergence() {
    let mut runner = proptest::test_runner::TestRunner::new(ProptestConfig {
        cases: 5_000,
        failure_persistence: None,
        ..ProptestConfig::default()
    });
    let nz_u64 = prop_oneof![
        3 => Just(1u64),
        3 => 1u64..=512,
        2 => (u64::MAX - 16)..=u64::MAX,
        2 => 1u64..=u64::MAX,
    ];
    let any_edge = prop_oneof![
        3 => 0u64..=2048,
        3 => (u64::MAX - 32)..=u64::MAX,
        2 => any::<u64>(),
    ];
    let step_strat = (any_edge.clone(), nz_u64.clone());
    let strat = (
        nz_u64,
        any_edge.clone(),
        any_edge,
        prop::collection::vec(step_strat, 1..=24),
    );
    runner
        .run(&strat, |(t, tau, init_tat, steps)| {
            verify_gcra_trace(t, tau, init_tat, &steps);
            Ok(())
        })
        .expect("5,000 differential GCRA traces must match Lean oracle with 0 divergence");
}

#[test]
fn diff_oracle_input_bounds_and_boundary_regression() {
    let mut client = oracle().lock().expect("oracle lock");
    let deeply_nested = "[".repeat(200_000);
    let oversized_line = format!(r#"{{"kind":"spsc","pad":"{}"}}"#, "a".repeat(320_000));
    for bad in [
        "not json",
        r#"{"kind":"unknown"}"#,
        r#"{"kind":"spsc","k":0,"init_idx":"0","ops":[]}"#,
        r#"{"kind":"spsc","k":13,"init_idx":"0","ops":[]}"#,
        r#"{"kind":"spsc32","k":2,"init_idx":"4294967296","ops":[]}"#,
        r#"{"kind":"gcra","t":"18446744073709551616","tau":"0","init_tat":"0","steps":[]}"#,
        deeply_nested.as_str(),
        oversized_line.as_str(),
    ] {
        let resp: serde_json::Value = serde_json::from_str(&client.send_raw(bad)).unwrap();
        assert_eq!(
            resp["ok"].as_bool(),
            Some(false),
            "expected error for malformed or oversized input"
        );
    }
    drop(client);

    // Explicit wrap-around, cost > burst (retry == u64::MAX), and u64::MAX horizon checks.
    verify_spsc_const::<4>(
        2,
        u64::MAX - 1,
        &[
            ModelOp::Push(1),
            ModelOp::PushSlice(vec![2, 3, 4, 5]),
            ModelOp::Pop,
            ModelOp::PopSlice(4),
        ],
    );
    verify_spsc_ext_const::<4>(
        2,
        u64::MAX - 1,
        &[
            ExtModelOp::PushSlice(vec![10, 20, 30]),
            ExtModelOp::Peek,
            ExtModelOp::PeekSlice(3),
            ExtModelOp::Discard(2),
            ExtModelOp::AvailableSlots,
            ExtModelOp::ResetProdWatermark,
            ExtModelOp::PushSlice(vec![40, 50, 60]),
            ExtModelOp::ReadableLen,
            ExtModelOp::ResetConsWatermark,
            ExtModelOp::PopSlice(4),
        ],
    );
    verify_spsc32_ext_const::<4>(
        2,
        u32::MAX - 1,
        &[
            ExtModelOp::PushSlice(vec![10, 20, 30]),
            ExtModelOp::Peek,
            ExtModelOp::PeekSlice(3),
            ExtModelOp::Discard(2),
            ExtModelOp::AvailableSlots,
            ExtModelOp::PushSlice(vec![40, 50, 60]),
            ExtModelOp::ReadableLen,
            ExtModelOp::PopSlice(4),
        ],
    );
    verify_gcra_trace(100, 300, 0, &[(1_000, 4), (1_100, 4), (99_999, 4)]);
    verify_gcra_trace(
        1,
        10,
        0,
        &[
            (u64::MAX - 5, u64::MAX),
            (u64::MAX - 5, 1),
            (u64::MAX - 5, 1),
            (u64::MAX - 5, 1),
            (u64::MAX - 5, 1),
            (u64::MAX - 5, 1),
            (u64::MAX - 5, 1),
        ],
    );
}
