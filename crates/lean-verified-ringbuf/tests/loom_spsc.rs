#![cfg(loom)]

use loom::sync::atomic::{AtomicUsize, Ordering};
use loom::sync::Arc;
use loom::thread;

use std::num::NonZeroU64;

use lean_verified_ringbuf::{
    new_spsc, new_spsc_u32_with_initial_index, new_spsc_with_initial_index, AtomicGcra, GcraConfig,
    RingStorage,
};

struct DropItem {
    val: u64,
    drops: Arc<AtomicUsize>,
}

impl DropItem {
    fn new(val: u64, drops: &Arc<AtomicUsize>) -> Self {
        Self {
            val,
            drops: Arc::clone(drops),
        }
    }
}

impl Drop for DropItem {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::AcqRel);
    }
}

#[test]
fn loom_concurrent_push_pop_wraparound() {
    loom::model(|| {
        let (mut tx, mut rx) = new_spsc_with_initial_index::<u64, 2>(u64::MAX - 1);

        let producer = thread::spawn(move || {
            for v in 0u64..4 {
                while tx.try_push(v).is_err() {
                    thread::yield_now();
                }
            }
        });

        let mut received = Vec::with_capacity(4);
        while received.len() < 4 {
            if let Some(v) = rx.try_pop() {
                received.push(v);
            } else {
                thread::yield_now();
            }
        }

        producer.join().unwrap();
        assert_eq!(received, vec![0, 1, 2, 3]);
    });
}

#[test]
fn loom_full_empty_boundary_races() {
    loom::model(|| {
        let (mut tx, mut rx) = new_spsc::<u64, 2>();

        let producer = thread::spawn(move || {
            let mut pushed = 0u64;
            for attempt in 0u64..4 {
                if tx.available_slots() > 0 && tx.try_push(attempt).is_ok() {
                    pushed += 1;
                } else if tx.try_push(attempt).is_ok() {
                    pushed += 1;
                }
                thread::yield_now();
            }
            pushed
        });

        let mut received = Vec::new();
        for _ in 0..4 {
            if rx.readable_len() > 0 {
                if let Some(v) = rx.try_pop() {
                    received.push(v);
                }
            } else if let Some(v) = rx.try_pop() {
                received.push(v);
            }
            thread::yield_now();
        }

        let pushed = producer.join().unwrap();
        while let Some(v) = rx.try_pop() {
            received.push(v);
        }

        assert_eq!(received.len() as u64, pushed);
        for w in received.windows(2) {
            assert!(w[0] < w[1], "FIFO order violated: {received:?}");
        }
    });
}

#[test]
fn loom_push_pop_slice_wraparound() {
    loom::model(|| {
        let (mut tx, mut rx) = new_spsc_with_initial_index::<u64, 4>(u64::MAX - 2);

        let producer = thread::spawn(move || {
            let data = [10u64, 20, 30, 40, 50];
            let mut sent = 0;
            while sent < data.len() {
                let n = tx.push_slice(&data[sent..]);
                sent += n;
                if n == 0 {
                    thread::yield_now();
                }
            }
        });

        let mut out = Vec::with_capacity(5);
        let mut buf = [0u64; 3];
        while out.len() < 5 {
            let n = rx.pop_slice(&mut buf);
            out.extend_from_slice(&buf[..n]);
            if n == 0 {
                thread::yield_now();
            }
        }

        producer.join().unwrap();
        assert_eq!(out, vec![10, 20, 30, 40, 50]);
    });
}

#[test]
fn loom_drop_reclamation_zero_leaks() {
    loom::model(|| {
        let drops = Arc::new(AtomicUsize::new(0));
        let (mut tx, mut rx) = new_spsc_with_initial_index::<DropItem, 2>(u64::MAX - 1);

        let p_drops = Arc::clone(&drops);
        let producer = thread::spawn(move || {
            for i in 0u64..3 {
                let _ = tx.try_push(DropItem::new(i, &p_drops));
            }
            drop(tx);
        });

        // Consumer pops at most one element and drops concurrently with producer.
        let popped = rx.try_pop();
        if let Some(item) = popped {
            assert_eq!(item.val, 0);
            drop(item);
        }
        drop(rx);

        producer.join().unwrap();
        // All 3 created items (popped, rejected Err(item), or left live in slots) must be dropped.
        assert_eq!(drops.load(Ordering::Acquire), 3);
    });
}

#[test]
fn loom_consumer_drops_before_producer_fills() {
    loom::model(|| {
        let drops = Arc::new(AtomicUsize::new(0));
        let (mut tx, rx) = new_spsc_with_initial_index::<DropItem, 2>(u64::MAX);

        let consumer = thread::spawn(move || {
            drop(rx);
        });

        let r0 = tx.try_push(DropItem::new(10, &drops));
        let r1 = tx.try_push(DropItem::new(20, &drops));
        let r2 = tx.try_push(DropItem::new(30, &drops));
        drop((r0, r1, r2));
        drop(tx);

        consumer.join().unwrap();
        assert_eq!(drops.load(Ordering::Acquire), 3);
    });
}

#[test]
fn loom_two_thread_concurrent_drop_with_live_slots() {
    loom::model(|| {
        let drops = Arc::new(AtomicUsize::new(0));
        let (mut tx, mut rx) = new_spsc_with_initial_index::<DropItem, 2>(u64::MAX - 1);
        assert!(tx.try_push(DropItem::new(1, &drops)).is_ok());
        assert!(tx.try_push(DropItem::new(2, &drops)).is_ok());

        let drops_t1 = Arc::clone(&drops);
        let t1 = thread::spawn(move || {
            let _ = tx.try_push(DropItem::new(3, &drops_t1));
            drop(tx);
        });
        let t2 = thread::spawn(move || {
            if let Some(item) = rx.try_pop() {
                drop(item);
            }
            drop(rx);
        });

        t1.join().unwrap();
        t2.join().unwrap();
        assert_eq!(drops.load(Ordering::Acquire), 3);
    });
}

#[test]
fn loom_borrowed_split_and_resplit() {
    loom::model(|| {
        let drops = Arc::new(AtomicUsize::new(0));
        let mut storage = RingStorage::<DropItem, 2>::new_with_initial_index(u64::MAX - 1);
        {
            let (mut tx, mut rx) = storage.split();
            assert!(tx.try_push(DropItem::new(1, &drops)).is_ok());
            assert!(tx.try_push(DropItem::new(2, &drops)).is_ok());
            assert_eq!(rx.try_pop().unwrap().val, 1);
            drop(tx);
            drop(rx);
        }
        assert_eq!(drops.load(Ordering::Acquire), 2);
        {
            let (mut tx, mut rx) = storage.split();
            assert!(tx.try_push(DropItem::new(3, &drops)).is_ok());
            assert_eq!(rx.try_pop().unwrap().val, 3);
        }
        assert_eq!(drops.load(Ordering::Acquire), 3);
    });
}

#[test]
fn loom_gcra_concurrent_cas_exact_burst_bound() {
    loom::model(|| {
        let cfg =
            GcraConfig::from_burst(NonZeroU64::new(100).unwrap(), NonZeroU64::new(2).unwrap());
        let limiter = Arc::new(AtomicGcra::new(cfg));
        let accepted = Arc::new(AtomicUsize::new(0));

        let l1 = Arc::clone(&limiter);
        let a1 = Arc::clone(&accepted);
        let t1 = thread::spawn(move || {
            for _ in 0..2 {
                if l1
                    .check_and_update(1_000, NonZeroU64::new(1).unwrap())
                    .allowed
                {
                    a1.fetch_add(1, Ordering::AcqRel);
                }
            }
        });

        let l2 = Arc::clone(&limiter);
        let a2 = Arc::clone(&accepted);
        let t2 = thread::spawn(move || {
            for _ in 0..2 {
                if l2
                    .check_and_update(1_000, NonZeroU64::new(1).unwrap())
                    .allowed
                {
                    a2.fetch_add(1, Ordering::AcqRel);
                }
            }
        });

        t1.join().unwrap();
        t2.join().unwrap();
        // With burst=2 at constant timestamp t=1_000, exact burst limit = 2 across all interleavings.
        assert_eq!(accepted.load(Ordering::Acquire), 2);
        assert_eq!(limiter.tat_ns(), 1_200);
    });
}

#[test]
fn loom_two_segment_slice_wraparound_exact_split() {
    loom::model(|| {
        // CAP = 4, seeded at u64::MAX - 1 so initial start = 2; pushing 3 elements splits
        // into seg1 = 2 (slots 2, 3) and seg2 = 1 (slot 0) directly across u64::MAX -> 0.
        let (mut tx, mut rx) = new_spsc_with_initial_index::<u64, 4>(u64::MAX - 1);

        let producer = thread::spawn(move || {
            let first = [10u64, 20, 30];
            let mut sent = 0;
            while sent < first.len() {
                let n = tx.push_slice(&first[sent..]);
                sent += n;
                if n == 0 {
                    thread::yield_now();
                }
            }
            let second = [40u64, 50];
            sent = 0;
            while sent < second.len() {
                let n = tx.push_slice(&second[sent..]);
                sent += n;
                if n == 0 {
                    thread::yield_now();
                }
            }
        });

        let mut received = Vec::with_capacity(5);
        let mut buf = [0u64; 3];
        while received.len() < 5 {
            let n = rx.pop_slice(&mut buf);
            received.extend_from_slice(&buf[..n]);
            if n == 0 {
                thread::yield_now();
            }
        }

        producer.join().unwrap();
        assert_eq!(received, vec![10, 20, 30, 40, 50]);
    });
}

#[test]
fn loom_release_concurrent_push_full_ring_no_race() {
    loom::model(|| {
        let drops = Arc::new(AtomicUsize::new(0));
        let (mut tx, mut rx) = new_spsc_with_initial_index::<DropItem, 2>(u64::MAX - 1);
        assert!(tx.try_push(DropItem::new(0, &drops)).is_ok());
        assert!(tx.try_push(DropItem::new(1, &drops)).is_ok());

        let p_drops = Arc::clone(&drops);
        let producer = thread::spawn(move || {
            let _ = tx.try_push(DropItem::new(2, &p_drops));
            drop(tx);
        });

        // Exercises DiscardGuard ordering: slot drop must complete strictly before Release on head.
        assert_eq!(rx.discard(1), 1);
        drop(rx);

        producer.join().unwrap();
        assert_eq!(drops.load(Ordering::Acquire), 3);
    });
}

#[test]
fn loom_concurrent_peek_with_discard_drop_zero_leaks() {
    loom::model(|| {
        let drops = Arc::new(AtomicUsize::new(0));
        let (mut tx, mut rx) = new_spsc_with_initial_index::<DropItem, 2>(u64::MAX - 1);
        assert!(tx.try_push(DropItem::new(10, &drops)).is_ok());
        assert!(tx.try_push(DropItem::new(20, &drops)).is_ok());

        let p_drops = Arc::clone(&drops);
        let producer = thread::spawn(move || {
            let _ = tx.try_push(DropItem::new(30, &p_drops));
            drop(tx);
        });

        assert_eq!(rx.peek_with(|item| item.val), Some(10));
        assert_eq!(rx.discard(1), 1);
        if let Some(next_val) = rx.peek_with(|item| item.val) {
            assert_eq!(next_val, 20);
        }
        drop(rx);

        producer.join().unwrap();
        assert_eq!(drops.load(Ordering::Acquire), 3);
    });
}

#[test]
fn loom_concurrent_peek_slice_copy_discard_wraparound() {
    loom::model(|| {
        let (mut tx, mut rx) = new_spsc_with_initial_index::<u64, 4>(u64::MAX - 1);

        let producer = thread::spawn(move || {
            let data = [1u64, 2, 3, 4, 5];
            let mut sent = 0;
            while sent < data.len() {
                let n = tx.push_slice(&data[sent..]);
                sent += n;
                if n == 0 {
                    thread::yield_now();
                }
            }
        });

        let mut received = Vec::with_capacity(5);
        let mut buf = [0u64; 3];
        while received.len() < 5 {
            let n = rx.peek_slice(&mut buf);
            if n > 0 {
                received.extend_from_slice(&buf[..n]);
                assert_eq!(rx.discard(n), n);
            } else {
                thread::yield_now();
            }
        }

        producer.join().unwrap();
        assert_eq!(received, vec![1, 2, 3, 4, 5]);
        assert_eq!(rx.metrics().discarded_total, 5);
    });
}

#[test]
fn loom_watermark_bounds_and_conservation() {
    loom::model(|| {
        let (mut tx, mut rx) = new_spsc_with_initial_index::<u64, 2>(u64::MAX - 1);

        let producer = thread::spawn(move || {
            let _ = tx.try_push(1);
            let _ = tx.try_push(2);
            let _ = tx.try_push(3);
            assert!(tx.metrics().high_watermark <= tx.capacity());
            tx.reset_watermark();
            assert_eq!(tx.metrics().high_watermark, 0);
            let _ = tx.available_slots();
            assert!(tx.metrics().high_watermark <= tx.capacity());
            tx.metrics()
        });

        let _ = rx.try_pop();
        let _ = rx.discard(1);
        assert!(rx.metrics().high_watermark <= rx.capacity());
        rx.reset_watermark();
        assert_eq!(rx.metrics().high_watermark, 0);
        let _ = rx.readable_len();
        assert!(rx.metrics().high_watermark <= rx.capacity());

        let pm = producer.join().unwrap();
        let remaining = rx.readable_len() as u64;
        let cm = rx.metrics();
        assert_eq!(
            pm.pushed_total,
            cm.popped_total + cm.discarded_total + remaining
        );
    });
}

#[test]
fn loom_u32_wraparound_push_pop_discard_and_drop() {
    loom::model(|| {
        let drops = Arc::new(AtomicUsize::new(0));
        // Exercises the exact production 32-bit monomorphization RingStorageCore<DropItem, u32, 2>
        // directly across the u32::MAX -> 0 wrap-around boundary.
        let (mut tx, mut rx) = new_spsc_u32_with_initial_index::<DropItem, 2>(u32::MAX - 1);
        assert!(tx.try_push(DropItem::new(0, &drops)).is_ok());
        assert!(tx.try_push(DropItem::new(1, &drops)).is_ok());

        let p_drops = Arc::clone(&drops);
        let producer = thread::spawn(move || {
            let _ = tx.try_push(DropItem::new(2, &p_drops));
            drop(tx);
        });

        assert_eq!(rx.discard(1), 1);
        if let Some(item) = rx.try_pop() {
            assert_eq!(item.val, 1);
            drop(item);
        }
        drop(rx);

        producer.join().unwrap();
        assert_eq!(drops.load(Ordering::Acquire), 3);
    });
}

#[test]
fn loom_gcra_concurrent_weighted_cost_and_remaining_cells() {
    loom::model(|| {
        // T = 100 ns, burst = 3 (tau = 300 ns) at constant timestamp t = 1_000.
        // Thread 1 submits cost = 2 + cost = 1; Thread 2 submits cost = 2 + cost = 1.
        // Across all CAS interleavings: total admitted weighted cost <= 3, TAT monotone,
        // and final remaining_cells(1_000) == 0, remaining_cells(1_100) == 1.
        let cfg =
            GcraConfig::from_burst(NonZeroU64::new(100).unwrap(), NonZeroU64::new(3).unwrap());
        let limiter = Arc::new(AtomicGcra::new(cfg));
        let accepted_cost = Arc::new(AtomicUsize::new(0));

        let l1 = Arc::clone(&limiter);
        let a1 = Arc::clone(&accepted_cost);
        let t1 = thread::spawn(move || {
            let mut prev_tat = 0u64;
            let rem0 = l1.remaining_cells(1_000);
            assert!(rem0 <= 3);
            for c in [2u64, 1u64] {
                let d = l1.check_and_update(1_000, NonZeroU64::new(c).unwrap());
                assert!(d.tat_ns >= prev_tat);
                prev_tat = d.tat_ns;
                if d.allowed {
                    a1.fetch_add(c as usize, Ordering::AcqRel);
                }
            }
        });

        let l2 = Arc::clone(&limiter);
        let a2 = Arc::clone(&accepted_cost);
        let t2 = thread::spawn(move || {
            let mut prev_tat = 0u64;
            let rem0 = l2.remaining_cells(1_000);
            assert!(rem0 <= 3);
            for c in [2u64, 1u64] {
                let d = l2.check_and_update(1_000, NonZeroU64::new(c).unwrap());
                assert!(d.tat_ns >= prev_tat);
                prev_tat = d.tat_ns;
                if d.allowed {
                    a2.fetch_add(c as usize, Ordering::AcqRel);
                }
            }
        });

        t1.join().unwrap();
        t2.join().unwrap();

        let total_cost = accepted_cost.load(Ordering::Acquire) as u64;
        assert!(
            total_cost * 100 <= cfg.delay_variation_tolerance_ns,
            "weighted burst bound violated: total_cost={total_cost}"
        );
        assert_eq!(total_cost, 3);
        assert_eq!(limiter.tat_ns(), 1_300);
        assert_eq!(limiter.remaining_cells(1_000), 0);
        assert_eq!(limiter.remaining_cells(1_100), 1);
    });
}
