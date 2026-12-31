use core::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;

use lean_verified_ringbuf::{
    split_static, split_static_u32, CachePadded, Consumer, ConsumerU32, Producer, ProducerU32,
    ReadGrant, ReadGrantU32, RingStorage, RingStorageU32, WriteGrant, WriteGrantU32,
};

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
    assert_send::<WriteGrant<'static, u64, 4>>();
    assert_send::<WriteGrant<'static, Cell<u64>, 4>>();
    assert_send::<ReadGrant<'static, u64, 4>>();
    assert_send::<ReadGrant<'static, Cell<u64>, 4>>();
    assert_send::<ProducerU32<'static, u64, 4>>();
    assert_send::<ConsumerU32<'static, u64, 4>>();
    assert_send::<RingStorageU32<u64, 4>>();
    assert_send::<WriteGrantU32<'static, u64, 4>>();
    assert_send::<ReadGrantU32<'static, u64, 4>>();
    assert_send::<ReadGrantU32<'static, Cell<u64>, 4>>();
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

#[test]
fn spsc_two_segment_slice_all_start_offsets_wraparound() {
    const CAP: usize = 8;
    for offset in 0u64..(CAP as u64 * 2) {
        let seed = u64::MAX.wrapping_sub(7).wrapping_add(offset);
        for batch in 0..=CAP {
            let mut storage = RingStorage::<u64, CAP>::new_with_initial_index(seed);
            let (mut tx, mut rx) = storage.split();

            let mut src = [0u64; CAP];
            for (i, slot) in src.iter_mut().enumerate() {
                *slot = (offset << 8) + i as u64 + 1;
            }
            assert_eq!(tx.push_slice(&src[..batch]), batch);
            let mut dst = [0u64; CAP];
            assert_eq!(rx.pop_slice(&mut dst[..batch]), batch);
            assert_eq!(&dst[..batch], &src[..batch]);
            assert_eq!(rx.readable_len(), 0);
        }
    }
}

#[test]
fn spsc_write_read_grant_wraparound_and_drop_tracker() {
    let drops = Arc::new(AtomicUsize::new(0));
    let mut storage = RingStorage::<DropTracker, 4>::new_with_initial_index(u64::MAX - 1);
    let (mut tx, mut rx) = storage.split();

    // Advance by 1 so start = 3, forcing a split across slot 3 and slots 0..2.
    assert!(tx.try_push(DropTracker::new(0, &drops)).is_ok());
    assert_eq!(rx.try_pop().unwrap().id, 0);
    assert_eq!(drops.load(Ordering::Relaxed), 1);

    // Dropping an uncommitted WriteGrant publishes 0 elements.
    {
        let mut wg = tx.write_grant(3);
        assert_eq!(wg.len(), 3);
        assert!(!wg.is_empty());
        let (s1, s2) = wg.slices();
        assert_eq!(s1.len(), 1);
        assert_eq!(s2.len(), 2);
    }
    assert_eq!(rx.readable_len(), 0);

    // Populate via slices() + unsafe commit(3) across two segments.
    {
        let mut wg = tx.write_grant(3);
        let (s1, s2) = wg.slices();
        s1[0].write(DropTracker::new(10, &drops));
        s2[0].write(DropTracker::new(20, &drops));
        s2[1].write(DropTracker::new(30, &drops));
        // SAFETY: All 3 slots (1 in s1, 2 in s2) were initialized above.
        unsafe { wg.commit(3) };
    }

    // Dropping an unreleased ReadGrant leaves elements intact (non-destructive peek).
    {
        let rg = rx.read_grant(3);
        assert_eq!(rg.len(), 3);
        let (r1, r2) = rg.slices();
        assert_eq!(r1.len(), 1);
        assert_eq!(r2.len(), 2);
        assert_eq!(r1[0].id, 10);
        assert_eq!(r2[0].id, 20);
        assert_eq!(r2[1].id, 30);
    }
    assert_eq!(rx.readable_len(), 3);
    assert_eq!(drops.load(Ordering::Relaxed), 1);

    // Partial release drops only the first 2 elements.
    {
        let rg = rx.read_grant(3);
        rg.release(2);
    }
    assert_eq!(drops.load(Ordering::Relaxed), 3);
    assert_eq!(rx.readable_len(), 1);
    assert_eq!(rx.try_pop().unwrap().id, 30);
    assert_eq!(drops.load(Ordering::Relaxed), 4);

    // commit_with populates non-Copy values across wrap-around.
    let written = tx
        .write_grant(4)
        .commit_with(4, |j| DropTracker::new(100 + j as u64, &drops));
    assert_eq!(written, 4);
    let rg = rx.read_grant(4);
    let ids: Vec<u64> = rg
        .slices()
        .0
        .iter()
        .chain(rg.slices().1.iter())
        .map(|d| d.id)
        .collect();
    assert_eq!(ids, vec![100, 101, 102, 103]);
    rg.release(4);
    assert_eq!(drops.load(Ordering::Relaxed), 8);
}

#[test]
fn spsc_grant_commit_with_and_release_unwind_safety() {
    struct PanicOnId {
        id: u64,
        drops: Arc<AtomicUsize>,
    }
    impl Drop for PanicOnId {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::Relaxed);
            if self.id == 1 {
                panic!("intentional drop panic on id 1");
            }
        }
    }

    // 1. Panicking closure inside WriteGrant::commit_with rolls back slots 0..j cleanly.
    let drops_w = Arc::new(AtomicUsize::new(0));
    let mut storage_w = RingStorage::<DropTracker, 4>::new_with_initial_index(u64::MAX - 1);
    let res_w = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (mut tx, _rx) = storage_w.split();
        let _ = tx.write_grant(4).commit_with(4, |j| {
            if j == 2 {
                panic!("intentional commit_with panic");
            }
            DropTracker::new(j as u64, &drops_w)
        });
    }));
    assert!(res_w.is_err());
    // Slots 0 and 1 were dropped by InitGuard; nothing was published to the ring.
    assert_eq!(drops_w.load(Ordering::Relaxed), 2);
    drop(storage_w);
    assert_eq!(drops_w.load(Ordering::Relaxed), 2);

    // 2. Panicking T::drop inside ReadGrant::release advances head past the panicking slot
    //    without double-dropping slots 0..=1 and preserves remaining live slots 2..=3.
    let drops_r = Arc::new(AtomicUsize::new(0));
    let mut storage_r = RingStorage::<PanicOnId, 4>::new_with_initial_index(u64::MAX - 1);
    let (mut tx, mut rx) = storage_r.split();
    for id in 0u64..4 {
        assert!(tx
            .try_push(PanicOnId {
                id,
                drops: Arc::clone(&drops_r),
            })
            .is_ok());
    }
    let res_r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let rg = rx.read_grant(3);
        rg.release(3);
    }));
    assert!(res_r.is_err());
    assert_eq!(drops_r.load(Ordering::Relaxed), 2);
    assert_eq!(rx.readable_len(), 2);
    let third = rx.try_pop().unwrap();
    assert_eq!(third.id, 2);
    drop(third);
    assert_eq!(drops_r.load(Ordering::Relaxed), 3);
    drop(tx);
    drop(rx);
    // Remaining slot 3 dropped cleanly once; zero double drops.
    assert_eq!(drops_r.load(Ordering::Relaxed), 4);
}

#[test]
fn spsc_grant_zst_and_cell_interior_mutability() {
    // ZST ring grants
    let mut zst_ring = RingStorage::<(), 4>::new_with_initial_index(u64::MAX - 1);
    let (mut tx, mut rx) = zst_ring.split();
    assert_eq!(tx.write_grant(3).commit_copy(&[(), (), ()]), 3);
    let rg = rx.read_grant(3);
    assert_eq!(rg.slices().0.len() + rg.slices().1.len(), 3);
    let mut out = [(); 3];
    assert_eq!(rg.copy_to_slice(&mut out), 3);
    rg.release(3);
    assert_eq!(rx.readable_len(), 0);

    // !Sync interior-mutable Cell<u64> element through single-threaded ReadGrant::slices()
    let mut cell_ring = RingStorage::<Cell<u64>, 4>::new_with_initial_index(u64::MAX - 1);
    let (mut tx, mut rx) = cell_ring.split();
    assert_eq!(
        tx.write_grant(3)
            .commit_with(3, |j| Cell::new(j as u64 + 1)),
        3
    );
    {
        let rg = rx.read_grant(3);
        let (s1, s2) = rg.slices();
        for c in s1.iter().chain(s2.iter()) {
            c.set(c.get() * 10);
        }
    }
    assert_eq!(rx.try_pop().unwrap().into_inner(), 10);
    assert_eq!(rx.try_pop().unwrap().into_inner(), 20);
    assert_eq!(rx.try_pop().unwrap().into_inner(), 30);
}

#[test]
fn spsc_concurrent_two_thread_grant_streaming() {
    let mut storage = RingStorage::<u64, 8>::new_with_initial_index(u64::MAX - 3);
    let (mut tx, mut rx) = storage.split();
    let total = 96u64;

    thread::scope(|s| {
        s.spawn(move || {
            let mut next = 0u64;
            while next < total {
                let want = ((total - next) as usize).min(5);
                let wg = tx.write_grant(want);
                if wg.is_empty() {
                    thread::yield_now();
                    continue;
                }
                let mut tmp = [0u64; 5];
                let n = wg.len();
                for (j, slot) in tmp[..n].iter_mut().enumerate() {
                    *slot = next + j as u64;
                }
                let committed = wg.commit_copy(&tmp[..n]);
                next += committed as u64;
            }
        });

        let received = s
            .spawn(move || {
                let mut out = Vec::with_capacity(total as usize);
                while out.len() < total as usize {
                    let rg = rx.read_grant(5);
                    if rg.is_empty() {
                        thread::yield_now();
                        continue;
                    }
                    let (a, b) = rg.slices();
                    out.extend_from_slice(a);
                    out.extend_from_slice(b);
                    let n = rg.len();
                    rg.release(n);
                }
                out
            })
            .join()
            .unwrap();

        let expected: Vec<u64> = (0..total).collect();
        assert_eq!(received, expected);
    });
}

#[test]
fn spsc_peek_discard_and_telemetry_wraparound() {
    let mut storage = RingStorage::<u64, 4>::new_with_initial_index(u64::MAX - 1);
    let (mut tx, mut rx) = storage.split();

    assert_eq!(tx.capacity(), 4);
    assert_eq!(rx.capacity(), 4);
    assert!(rx.is_empty());
    assert!(!tx.is_full());
    assert_eq!(rx.peek(), None);
    assert_eq!(rx.peek_with(|&v| v), None);

    assert_eq!(tx.push_slice(&[10, 20, 30, 40]), 4);
    assert!(tx.is_full());
    assert_eq!(tx.try_push(50), Err(50));
    assert_eq!(tx.metrics().full_rejections, 1);
    assert_eq!(tx.metrics().high_watermark, 4);

    assert_eq!(rx.peek(), Some(&10));
    assert_eq!(rx.peek_with(|&v| v + 1), Some(11));

    let mut peek_buf = [0u64; 3];
    assert_eq!(rx.peek_slice(&mut peek_buf), 3);
    assert_eq!(peek_buf, [10, 20, 30]);
    assert_eq!(rx.readable_len(), 4);

    // O(1) Copy discard across wrap-around.
    assert_eq!(rx.discard(2), 2);
    assert_eq!(rx.peek(), Some(&30));
    assert_eq!(tx.push_slice(&[50, 60]), 2);

    let mut all = [0u64; 4];
    assert_eq!(rx.peek_slice(&mut all), 4);
    assert_eq!(all, [30, 40, 50, 60]);
    assert_eq!(rx.try_pop(), Some(30));
    assert_eq!(rx.discard(2), 2);
    assert_eq!(rx.try_pop(), Some(60));
    assert_eq!(rx.try_pop(), None);

    let pm = tx.metrics();
    let cm = rx.metrics();
    assert_eq!(pm.pushed_total, 6);
    assert_eq!(cm.popped_total, 2);
    assert_eq!(cm.discarded_total, 4);
    assert_eq!(cm.empty_polls, 1);
    assert_eq!(
        pm.pushed_total,
        cm.popped_total + cm.discarded_total + rx.readable_len() as u64
    );

    tx.reset_watermark();
    rx.reset_watermark();
    assert_eq!(tx.metrics().high_watermark, 0);
    assert_eq!(rx.metrics().high_watermark, 0);

    // ZST discard
    let mut zst = RingStorage::<(), 4>::new_with_initial_index(u64::MAX - 1);
    let (mut ztx, mut zrx) = zst.split();
    assert_eq!(ztx.push_slice(&[(), (), ()]), 3);
    assert_eq!(zrx.discard(2), 2);
    assert_eq!(zrx.readable_len(), 1);
}

#[test]
fn spsc_discard_drop_tracker_and_panic_unwind_safety() {
    let drops = Arc::new(AtomicUsize::new(0));
    {
        let mut storage = RingStorage::<DropTracker, 4>::new_with_initial_index(u64::MAX - 1);
        let (mut tx, mut rx) = storage.split();
        for id in 0u64..4 {
            assert!(tx.try_push(DropTracker::new(id, &drops)).is_ok());
        }
        assert_eq!(rx.peek().unwrap().id, 0);
        assert_eq!(rx.discard(2), 2);
        assert_eq!(drops.load(Ordering::Relaxed), 2);
        assert_eq!(rx.peek().unwrap().id, 2);
        assert_eq!(rx.try_pop().unwrap().id, 2);
        assert_eq!(drops.load(Ordering::Relaxed), 3);
    }
    assert_eq!(drops.load(Ordering::Relaxed), 4);

    // Panicking T::drop inside Consumer::discard preserves exact conservation and zero double-drops.
    struct PanicOnId {
        id: u64,
        drops: Arc<AtomicUsize>,
    }
    impl Drop for PanicOnId {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::Relaxed);
            if self.id == 1 {
                panic!("intentional discard drop panic on id 1");
            }
        }
    }

    let pdrops = Arc::new(AtomicUsize::new(0));
    let mut storage = RingStorage::<PanicOnId, 4>::new_with_initial_index(u64::MAX - 1);
    let (mut tx, mut rx) = storage.split();
    for id in 0u64..4 {
        assert!(tx
            .try_push(PanicOnId {
                id,
                drops: Arc::clone(&pdrops),
            })
            .is_ok());
    }
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = rx.discard(3);
    }));
    assert!(res.is_err());
    assert_eq!(pdrops.load(Ordering::Relaxed), 2);
    assert_eq!(rx.metrics().discarded_total, 2);
    assert_eq!(rx.readable_len(), 2);
    assert_eq!(
        tx.metrics().pushed_total,
        rx.metrics().popped_total + rx.metrics().discarded_total + rx.readable_len() as u64
    );
    assert_eq!(rx.try_pop().unwrap().id, 2);
    assert_eq!(pdrops.load(Ordering::Relaxed), 3);
    drop(tx);
    drop(rx);
    assert_eq!(pdrops.load(Ordering::Relaxed), 4);
}

#[test]
fn spsc_concurrent_peek_discard_and_push_threads() {
    let mut storage = RingStorage::<u64, 8>::new_with_initial_index(u64::MAX - 3);
    let (mut tx, mut rx) = storage.split();
    let total = 64u64;

    thread::scope(|s| {
        let prod = s.spawn(move || {
            for v in 0..total {
                while tx.try_push(v).is_err() {
                    thread::yield_now();
                }
            }
            tx.metrics()
        });

        let cons = s.spawn(move || {
            let mut seen = Vec::with_capacity(total as usize);
            while seen.len() < total as usize {
                if let Some(&v) = rx.peek() {
                    seen.push(v);
                    assert_eq!(rx.discard(1), 1);
                } else {
                    thread::yield_now();
                }
            }
            (seen, rx.metrics(), rx.readable_len())
        });

        let pm = prod.join().unwrap();
        let (seen, cm, rem) = cons.join().unwrap();
        let expected: Vec<u64> = (0..total).collect();
        assert_eq!(seen, expected);
        assert_eq!(rem, 0);
        assert!(pm.high_watermark <= 8);
        assert!(cm.high_watermark <= 8);
        assert_eq!(pm.pushed_total, cm.popped_total + cm.discarded_total);
    });
}

#[test]
fn spsc_u32_wraparound_grants_resplit_and_unwind() {
    for offset in 0u32..=11 {
        let seed = u32::MAX.wrapping_sub(3).wrapping_add(offset);
        let mut storage = RingStorageU32::<u64, 4>::new_with_initial_index(u64::from(seed));
        let (mut tx, mut rx) = storage.split();

        assert_eq!(tx.available_slots(), 4);
        assert_eq!(rx.readable_len(), 0);
        assert_eq!(tx.push_slice(&[10, 20, 30]), 3);
        assert_eq!(rx.peek(), Some(&10));
        let mut peek_buf = [0u64; 3];
        assert_eq!(rx.peek_slice(&mut peek_buf), 3);
        assert_eq!(peek_buf, [10, 20, 30]);
        assert_eq!(rx.discard(2), 2);
        assert_eq!(tx.write_grant(3).commit_copy(&[40, 50, 60]), 3);
        let rg = rx.read_grant(4);
        let mut out = [0u64; 4];
        assert_eq!(rg.copy_to_slice(&mut out), 4);
        assert_eq!(out, [30, 40, 50, 60]);
        rg.release(4);
        assert_eq!(rx.readable_len(), 0);
    }

    // split_static_u32 claim once
    static STATIC_U32: RingStorageU32<DropTracker, 4> =
        RingStorageU32::new_with_initial_index((u32::MAX - 1) as u64);
    let drops = Arc::new(AtomicUsize::new(0));
    let (mut stx, mut srx) = split_static_u32(&STATIC_U32).expect("first claim succeeds");
    assert!(split_static_u32(&STATIC_U32).is_none());
    assert!(stx.try_push(DropTracker::new(1, &drops)).is_ok());
    assert!(stx.try_push(DropTracker::new(2, &drops)).is_ok());
    assert_eq!(srx.discard(1), 1);
    assert_eq!(drops.load(Ordering::Relaxed), 1);
    drop(stx);
    drop(srx);
    assert_eq!(drops.load(Ordering::Relaxed), 2);

    // mem::forget re-split on RingStorageU32
    let drops2 = Arc::new(AtomicUsize::new(0));
    let mut storage2 =
        RingStorageU32::<DropTracker, 4>::new_with_initial_index((u32::MAX - 1) as u64);
    {
        let (mut tx, rx) = storage2.split();
        assert!(tx.try_push(DropTracker::new(10, &drops2)).is_ok());
        assert!(tx.try_push(DropTracker::new(11, &drops2)).is_ok());
        core::mem::forget(tx);
        drop(rx);
        assert_eq!(drops2.load(Ordering::Relaxed), 0);
    }
    {
        let (mut tx, mut rx) = storage2.split();
        assert_eq!(drops2.load(Ordering::Relaxed), 2);
        assert!(tx.try_push(DropTracker::new(12, &drops2)).is_ok());
        assert_eq!(rx.try_pop().unwrap().id, 12);
    }
    assert_eq!(drops2.load(Ordering::Relaxed), 3);

    // Unwind-safe discard across u32::MAX -> 0
    struct PanicOnId {
        id: u64,
        drops: Arc<AtomicUsize>,
    }
    impl Drop for PanicOnId {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::Relaxed);
            if self.id == 1 {
                panic!("intentional u32 discard panic");
            }
        }
    }
    let pdrops = Arc::new(AtomicUsize::new(0));
    let mut storage3 =
        RingStorageU32::<PanicOnId, 4>::new_with_initial_index((u32::MAX - 1) as u64);
    let (mut tx, mut rx) = storage3.split();
    for id in 0u64..4 {
        assert!(tx
            .try_push(PanicOnId {
                id,
                drops: Arc::clone(&pdrops),
            })
            .is_ok());
    }
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = rx.discard(3);
    }));
    assert!(res.is_err());
    assert_eq!(pdrops.load(Ordering::Relaxed), 2);
    assert_eq!(rx.readable_len(), 2);
    drop(tx);
    drop(rx);
    assert_eq!(pdrops.load(Ordering::Relaxed), 4);
}

#[test]
fn spsc_u32_concurrent_two_thread_wraparound() {
    let mut storage = RingStorageU32::<u64, 8>::new_with_initial_index((u32::MAX - 3) as u64);
    let (mut tx, mut rx) = storage.split();
    let total = 64u64;

    thread::scope(|s| {
        s.spawn(move || {
            for v in 0..total {
                while tx.try_push(v).is_err() {
                    thread::yield_now();
                }
            }
        });
        let received = s
            .spawn(move || {
                let mut out = Vec::with_capacity(total as usize);
                while out.len() < total as usize {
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
        let expected: Vec<u64> = (0..total).collect();
        assert_eq!(received, expected);
    });
}
