use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;

use lean_verified_ringbuf::{split_static, CachePadded, Consumer, Producer, RingStorage};

struct DropTracker {
    id: u64,
    drops: Arc<AtomicUsize>,
}

impl DropTracker {
    fn new(id: u64, drops: &Arc<AtomicUsize>) -> Self {
        Self {
            id,
            drops: Arc::clone(drops),
        }
    }
}

impl Drop for DropTracker {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::Relaxed);
    }
}

#[test]
fn spsc_u64_max_wraparound() {
    for offset in 0u64..=11 {
        let seed = u64::MAX.wrapping_sub(3).wrapping_add(offset);
        let mut storage = RingStorage::<u64, 4>::new_with_initial_index(seed);
        let (mut tx, mut rx) = storage.split();

        assert_eq!(tx.available_slots(), 4);
        assert_eq!(rx.readable_len(), 0);
        assert_eq!(rx.try_pop(), None);

        for round in 0u64..6 {
            let base = round * 100;
            for i in 0u64..4 {
                assert_eq!(tx.try_push(base + i), Ok(()));
            }
            assert_eq!(tx.available_slots(), 0);
            assert_eq!(tx.try_push(9999), Err(9999));
            assert_eq!(rx.readable_len(), 4);

            for i in 0u64..4 {
                assert_eq!(rx.try_pop(), Some(base + i));
            }
            assert_eq!(rx.try_pop(), None);
            assert_eq!(tx.available_slots(), 4);
        }

        // Batch slice wrap-around across u64::MAX -> 0 boundary.
        let batch_a = [10u64, 20, 30];
        assert_eq!(tx.push_slice(&batch_a), 3);
        let mut out2 = [0u64; 2];
        assert_eq!(rx.pop_slice(&mut out2), 2);
        assert_eq!(out2, [10, 20]);

        let batch_b = [40u64, 50, 60, 70];
        assert_eq!(tx.push_slice(&batch_b), 3);
        let mut out4 = [0u64; 4];
        assert_eq!(rx.pop_slice(&mut out4), 4);
        assert_eq!(out4, [30, 40, 50, 60]);
    }
}

#[test]
fn spsc_drop_reclamation_and_half_drop_order() {
    // Producer dropped first, then Consumer drains remaining live slots across u64::MAX.
    let drops = Arc::new(AtomicUsize::new(0));
    {
        let mut storage = RingStorage::<DropTracker, 8>::new_with_initial_index(u64::MAX - 1);
        let (mut tx, mut rx) = storage.split();
        for i in 0..5 {
            assert!(tx.try_push(DropTracker::new(i, &drops)).is_ok());
        }
        let first = rx.try_pop().unwrap();
        assert_eq!(first.id, 0);
        drop(first);
        assert_eq!(drops.load(Ordering::Relaxed), 1);

        drop(tx);
        // Consumer is still alive; remaining 4 items must NOT be dropped yet.
        assert_eq!(drops.load(Ordering::Relaxed), 1);
        let second = rx.try_pop().unwrap();
        assert_eq!(second.id, 1);
        drop(second);
        assert_eq!(drops.load(Ordering::Relaxed), 2);
        drop(rx);
        // Both halves dropped; remaining 3 live items must now be dropped.
        assert_eq!(drops.load(Ordering::Relaxed), 5);
    }
    assert_eq!(drops.load(Ordering::Relaxed), 5);

    // Consumer dropped first, then Producer drops remaining live slots.
    let drops2 = Arc::new(AtomicUsize::new(0));
    {
        let mut storage = RingStorage::<DropTracker, 4>::new_with_initial_index(u64::MAX);
        let (mut tx, rx) = storage.split();
        assert!(tx.try_push(DropTracker::new(10, &drops2)).is_ok());
        assert!(tx.try_push(DropTracker::new(11, &drops2)).is_ok());
        drop(rx);
        assert_eq!(drops2.load(Ordering::Relaxed), 0);
        drop(tx);
        assert_eq!(drops2.load(Ordering::Relaxed), 2);
    }
    assert_eq!(drops2.load(Ordering::Relaxed), 2);

    // Forgotten Producer still reclaims live slots when RingStorage drops.
    let drops3 = Arc::new(AtomicUsize::new(0));
    {
        let mut storage = RingStorage::<DropTracker, 4>::new_with_initial_index(u64::MAX - 1);
        let (mut tx, rx) = storage.split();
        assert!(tx.try_push(DropTracker::new(20, &drops3)).is_ok());
        assert!(tx.try_push(DropTracker::new(21, &drops3)).is_ok());
        core::mem::forget(tx);
        drop(rx);
        assert_eq!(drops3.load(Ordering::Relaxed), 0);
    }
    assert_eq!(drops3.load(Ordering::Relaxed), 2);
}

#[test]
fn spsc_split_static_claim_once() {
    static STATIC_RING: RingStorage<DropTracker, 4> =
        RingStorage::new_with_initial_index(u64::MAX - 1);

    let drops = Arc::new(AtomicUsize::new(0));
    let (mut tx, mut rx) = split_static(&STATIC_RING).expect("first claim succeeds");
    assert!(split_static(&STATIC_RING).is_none());

    assert!(tx.try_push(DropTracker::new(1, &drops)).is_ok());
    assert!(tx.try_push(DropTracker::new(2, &drops)).is_ok());
    assert!(tx.try_push(DropTracker::new(3, &drops)).is_ok());
    assert_eq!(rx.try_pop().unwrap().id, 1);
    assert_eq!(drops.load(Ordering::Relaxed), 1);

    drop(tx);
    drop(rx);
    assert_eq!(drops.load(Ordering::Relaxed), 3);
}

#[test]
fn spsc_concurrent_threads_wraparound() {
    let mut storage = RingStorage::<u64, 8>::new_with_initial_index(u64::MAX - 3);
    let (mut tx, mut rx) = storage.split();
    let count = 64u64;

    thread::scope(|s| {
        s.spawn(move || {
            for v in 0..count {
                while tx.try_push(v).is_err() {
                    thread::yield_now();
                }
            }
        });
        let received = s
            .spawn(move || {
                let mut out = Vec::with_capacity(count as usize);
                while out.len() < count as usize {
                    if let Some(v) = rx.try_pop() {
                        out.push(v);
                    } else {
                        thread::yield_now();
                    }
                }
                out
            })
            .join()
            .unwrap();
        let expected: Vec<u64> = (0..count).collect();
        assert_eq!(received, expected);
    });
}

#[test]
fn spsc_layout_and_send_bounds() {
    fn assert_send<T: Send>() {}
    assert_eq!(core::mem::align_of::<CachePadded<u64>>(), 128);
    assert_send::<Producer<'static, u64, 4>>();
    assert_send::<Consumer<'static, u64, 4>>();
    assert_send::<RingStorage<u64, 4>>();
}

#[cfg(feature = "alloc")]
#[test]
fn spsc_owned_alloc_reclamation() {
    let drops = Arc::new(AtomicUsize::new(0));
    let (mut tx, mut rx) =
        lean_verified_ringbuf::new_spsc_with_initial_index::<DropTracker, 4>(u64::MAX - 1);
    for i in 0..4 {
        assert!(tx.try_push(DropTracker::new(i, &drops)).is_ok());
    }
    let handle = thread::spawn(move || {
        let first = rx.try_pop().unwrap();
        assert_eq!(first.id, 0);
        drop(first);
        // Drop consumer with 3 items still live in the ring.
    });
    handle.join().unwrap();
    drop(tx);
    assert_eq!(drops.load(Ordering::Relaxed), 4);
}

#[test]
fn spsc_resplit_after_mem_forget_producer_and_consumer() {
    let drops = Arc::new(AtomicUsize::new(0));
    let mut storage = RingStorage::<DropTracker, 4>::new_with_initial_index(u64::MAX - 1);

    // Forget producer while 2 elements remain live; re-splitting must drain them cleanly.
    {
        let (mut tx, rx) = storage.split();
        assert!(tx.try_push(DropTracker::new(1, &drops)).is_ok());
        assert!(tx.try_push(DropTracker::new(2, &drops)).is_ok());
        core::mem::forget(tx);
        drop(rx);
        assert_eq!(drops.load(Ordering::Relaxed), 0);
    }
    {
        let (mut tx, rx) = storage.split();
        assert_eq!(drops.load(Ordering::Relaxed), 2);
        // Now forget consumer while 2 new elements remain live.
        assert!(tx.try_push(DropTracker::new(3, &drops)).is_ok());
        assert!(tx.try_push(DropTracker::new(4, &drops)).is_ok());
        core::mem::forget(rx);
        drop(tx);
        assert_eq!(drops.load(Ordering::Relaxed), 2);
    }
    {
        let (mut tx, mut rx) = storage.split();
        assert_eq!(drops.load(Ordering::Relaxed), 4);
        assert!(tx.try_push(DropTracker::new(5, &drops)).is_ok());
        assert_eq!(rx.try_pop().unwrap().id, 5);
    }
    assert_eq!(drops.load(Ordering::Relaxed), 5);
}

#[test]
fn spsc_unwind_safe_drop_reclamation() {
    struct PanicOnId {
        id: u64,
        drops: Arc<AtomicUsize>,
    }
    impl Drop for PanicOnId {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::Relaxed);
            if self.id == 1 {
                panic!("intentional drop panic on slot 1");
            }
        }
    }

    let drops = Arc::new(AtomicUsize::new(0));
    let mut storage = RingStorage::<PanicOnId, 4>::new_with_initial_index(u64::MAX - 1);
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (mut tx, rx) = storage.split();
        for id in 0u64..4 {
            assert!(tx
                .try_push(PanicOnId {
                    id,
                    drops: Arc::clone(&drops),
                })
                .is_ok());
        }
        drop(rx);
        drop(tx);
    }));
    assert!(res.is_err(), "expected intentional panic on item 1");
    // Slot 0 and slot 1 dropped before unwind; slots 2 and 3 remain for RingStorage::drop.
    assert_eq!(drops.load(Ordering::Relaxed), 2);
    drop(storage);
    // Remaining slots 2 and 3 dropped exactly once; zero double-drop of 0 or 1.
    assert_eq!(drops.load(Ordering::Relaxed), 4);
}

#[test]
fn spsc_zst_ring() {
    let mut storage = RingStorage::<(), 4>::new_with_initial_index(u64::MAX - 1);
    let (mut tx, mut rx) = storage.split();
    assert_eq!(tx.push_slice(&[(), (), ()]), 3);
    assert_eq!(tx.try_push(()), Ok(()));
    assert_eq!(tx.try_push(()), Err(()));
    let mut dst = [(); 2];
    assert_eq!(rx.pop_slice(&mut dst), 2);
    assert_eq!(rx.readable_len(), 2);
}

#[cfg(all(feature = "alloc", not(miri)))]
#[test]
fn spsc_owned_forget_no_ub() {
    let drops = Arc::new(AtomicUsize::new(0));
    let (mut tx, rx) =
        lean_verified_ringbuf::new_spsc_with_initial_index::<DropTracker, 4>(u64::MAX - 1);
    assert!(tx.try_push(DropTracker::new(7, &drops)).is_ok());
    core::mem::forget(tx);
    drop(rx);
    // OwnedProducer was forgotten so active_halves stays 1 and Arc leaks safely without UB.
    assert_eq!(drops.load(Ordering::Relaxed), 0);
}
