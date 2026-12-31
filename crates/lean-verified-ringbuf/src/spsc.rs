//! Lock-free Single-Producer Single-Consumer (SPSC) ring buffer backed by
//! Lean 4 fixed-width `UInt64` and `UInt32` proofs (`VerifiedRingbuf/Spsc.lean`
//! and `VerifiedRingbuf/IndexEpoch.lean`).

use core::cell::Cell;
use core::marker::PhantomData;
#[cfg(not(loom))]
use core::mem::MaybeUninit;
use core::ops::{Deref, DerefMut};
use core::ptr;

#[cfg(not(loom))]
use crate::sync::AtomicU32;
#[cfg(all(not(loom), target_has_atomic = "64"))]
use crate::sync::AtomicU64;
use crate::sync::{AtomicBool, AtomicU8, NativeIndex, Ordering, RingIndex, SlotArray};

/// Wrapper padded and aligned to 128 bytes to prevent false sharing across both
/// 64-byte x86_64 and 128-byte Apple Silicon / ARM64 cache lines.
#[repr(C, align(128))]
#[derive(Debug, Default)]
pub struct CachePadded<T>(pub T);

impl<T> Deref for CachePadded<T> {
    type Target = T;
    #[inline(always)]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<T> DerefMut for CachePadded<T> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

/// Local non-atomic producer telemetry stored on [`ProducerCore`] / [`crate::OwnedProducerCore`]
/// (zero extra atomics, zero fast-path watermark branches).
///
/// # Watermark Semantics
/// `high_watermark` records the largest occupancy (`<= CAP`) observed across producer
/// `Acquire` cache-refresh slow paths (`try_push`, `push_slice`, and `write_grant` when
/// cached free space is insufficient, plus [`ProducerCore::available_slots`] and
/// [`ProducerCore::is_full`]).
///
/// Each refresh sample is an upper bound on true occupancy at its refresh instant
/// (`true_len <= sampled_occ <= CAP`, proved by
/// `VerifiedRingbuf.Spsc.spsc_producer_refreshed_watermark_sound`). It is **not** the
/// exact global peak, and on lightly loaded rings refresh samples are sparse. Call
/// [`ProducerCore::reset_watermark`] to start a new monotonically non-decreasing epoch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ProducerMetrics {
    /// Maximum occupancy (`<= CAP`) observed across producer Acquire cache refreshes in the
    /// current reset-free epoch.
    pub high_watermark: usize,
    /// Total number of elements successfully published by this producer.
    pub pushed_total: u64,
    /// Number of full-ring push rejections (`try_push` returning `Err` or non-empty
    /// `push_slice` returning `0`).
    pub full_rejections: u64,
}

/// Local non-atomic consumer telemetry stored on [`ConsumerCore`] / [`crate::OwnedConsumerCore`]
/// (zero extra atomics, zero fast-path watermark branches).
///
/// # Watermark Semantics
/// `high_watermark` records the largest queue depth observed across consumer `Acquire`
/// cache-refresh slow paths (`try_pop`, `pop_slice`, `peek`, `peek_with`, `peek_slice`,
/// `discard`, and `read_grant` when cached depth is insufficient, plus
/// [`ConsumerCore::readable_len`] and [`ConsumerCore::is_empty`]).
///
/// Across any concurrent interleaving within a reset-free epoch,
/// `0 <= consumer.high_watermark <= true_high_watermark <= CAP` (exact lower bound on the
/// true peak occupancy, proved by `VerifiedRingbuf.Spsc.spsc_consumer_watermark_lower_bound`).
/// Call [`ConsumerCore::reset_watermark`] to start a new monotonically non-decreasing epoch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ConsumerMetrics {
    /// Maximum queue depth (`<= true_high_watermark <= CAP`) observed across consumer Acquire
    /// cache refreshes in the current reset-free epoch.
    pub high_watermark: usize,
    /// Total number of elements consumed via `try_pop`, `pop_slice`, and `ReadGrantCore::release`.
    pub popped_total: u64,
    /// Total number of elements dropped in place via `discard`.
    pub discarded_total: u64,
    /// Number of empty-ring pop polls (`try_pop` returning `None` or non-empty `pop_slice`
    /// returning `0`).
    pub empty_polls: u64,
}

/// Decomposes `count` contiguous logical elements starting at `idx` in a power-of-two ring of
/// capacity `CAP` into `(start, seg1, seg2)` matching `VerifiedRingbuf.Spsc.twoSegSplit`
/// and `VerifiedRingbuf.IndexEpoch.twoSegSplit32`.
#[inline(always)]
pub(crate) const fn two_segment_split<const CAP: usize>(
    idx: usize,
    count: usize,
) -> (usize, usize, usize) {
    let start = idx & (CAP - 1);
    let first_cap = CAP - start;
    let seg1 = if count < first_cap { count } else { first_cap };
    let seg2 = count - seg1;
    (start, seg1, seg2)
}

/// Fixed-capacity `#![no_std]` SPSC ring buffer storage parameterized over index width `I`.
///
/// `CAP` must be a power of two in `2..=(1 << 31)`, matching the Lean 4 validity predicate
/// `1 <= k <= 31` (`cap = 2^k`) in `VerifiedRingbuf/Spsc.lean` and
/// `VerifiedRingbuf.IndexEpoch.bitvec_epoch_capacity_tightness`.
pub struct RingStorageCore<T, I: RingIndex, const CAP: usize> {
    head: CachePadded<I::Atomic>,
    tail: CachePadded<I::Atomic>,
    claimed: AtomicBool,
    active_halves: AtomicU8,
    slots: SlotArray<T, CAP>,
}

/// Native-index fixed-capacity SPSC ring storage (`u64` on 64-bit targets, `u32` on 32-bit targets).
pub type RingStorage<T, const CAP: usize> = RingStorageCore<T, NativeIndex, CAP>;

/// Explicitly 32-bit-indexed fixed-capacity SPSC ring storage (`AtomicU32` on every host).
pub type RingStorageU32<T, const CAP: usize> = RingStorageCore<T, u32, CAP>;

// SAFETY: `RingStorageCore` enforces single-producer / single-consumer exclusive slot ownership
// via Acquire/Release synchronization on `head` and `tail`, disjoint slot indexing proved in
// `VerifiedRingbuf.Spsc.spsc_producer_slot_disjoint`, `spsc_producer_batch_disjoint`,
// `spsc_two_segment_disjoint_from_live`, `spsc_producer_slot_disjoint_u32`, and
// `VerifiedRingbuf.IndexEpoch.spsc_u32_batch_and_two_segment_disjoint`, and coordinated drop
// reclamation via `active_halves` (`AcqRel`). Elements move between threads, requiring `T: Send`.
unsafe impl<T: Send, I: RingIndex, const CAP: usize> Sync for RingStorageCore<T, I, CAP> {}

#[cfg(all(not(loom), target_has_atomic = "64"))]
impl<T, const CAP: usize> RingStorageCore<T, u64, CAP> {
    /// Creates an empty 64-bit-indexed ring storage starting at index `0`.
    pub const fn new() -> Self {
        Self::new_with_initial_index(0)
    }

    /// Creates an empty 64-bit-indexed ring storage seeded at `initial_index`.
    ///
    /// Useful for exercising `u64::MAX -> 0` modular wrap-around deterministically.
    pub const fn new_with_initial_index(initial_index: u64) -> Self {
        const { Self::assert_valid_cap() };
        Self {
            head: CachePadded(AtomicU64::new(initial_index)),
            tail: CachePadded(AtomicU64::new(initial_index)),
            claimed: AtomicBool::new(false),
            active_halves: AtomicU8::new(0),
            slots: SlotArray::new_uninit(),
        }
    }
}

#[cfg(not(loom))]
impl<T, const CAP: usize> RingStorageCore<T, u32, CAP> {
    /// Creates an empty 32-bit-indexed ring storage starting at index `0`.
    pub const fn new() -> Self {
        Self::new_with_initial_index(0)
    }

    /// Creates an empty 32-bit-indexed ring storage seeded at `initial_index as u32`.
    ///
    /// Useful for exercising `u32::MAX -> 0` modular wrap-around deterministically on every host.
    pub const fn new_with_initial_index(initial_index: u64) -> Self {
        const { Self::assert_valid_cap() };
        let seed = initial_index as u32;
        Self {
            head: CachePadded(AtomicU32::new(seed)),
            tail: CachePadded(AtomicU32::new(seed)),
            claimed: AtomicBool::new(false),
            active_halves: AtomicU8::new(0),
            slots: SlotArray::new_uninit(),
        }
    }
}

impl<T, I: RingIndex, const CAP: usize> RingStorageCore<T, I, CAP> {
    const MASK: usize = {
        Self::assert_valid_cap();
        CAP - 1
    };

    #[inline(always)]
    pub(crate) const fn assert_valid_cap() {
        assert!(
            CAP.is_power_of_two()
                && CAP >= 2
                && CAP <= ((u32::MAX as usize) >> 1) + 1
                && CAP <= (usize::MAX >> 1) + 1,
            "RingStorage CAP must be a power of two in 2..=(1 << 31)"
        );
    }

    /// Creates an empty ring storage starting at index `0` (loom model-checker build).
    #[cfg(loom)]
    pub fn new() -> Self {
        Self::new_with_initial_index(0)
    }

    /// Creates an empty ring storage seeded at `initial_index` (loom model-checker build).
    #[cfg(loom)]
    pub fn new_with_initial_index(initial_index: u64) -> Self {
        Self::new_runtime_with_initial_index(initial_index)
    }

    pub(crate) fn new_runtime_with_initial_index(initial_index: u64) -> Self {
        const { Self::assert_valid_cap() };
        let seed = I::from_u64(initial_index);
        Self {
            head: CachePadded(I::new_atomic(seed)),
            tail: CachePadded(I::new_atomic(seed)),
            claimed: AtomicBool::new(false),
            active_halves: AtomicU8::new(0),
            slots: SlotArray::new_uninit(),
        }
    }

    /// Splits a uniquely borrowed storage into paired [`ProducerCore`] and [`ConsumerCore`] handles.
    pub fn split(&mut self) -> (ProducerCore<'_, T, I, CAP>, ConsumerCore<'_, T, I, CAP>) {
        const { Self::assert_valid_cap() };
        if self.active_halves.load(Ordering::Acquire) != 0 {
            // Prior handles were forgotten (`mem::forget`); `&mut self` proves no references exist.
            // SAFETY: exclusive `&mut self` guarantees no concurrent endpoint accesses slots.
            unsafe { self.drain_live_slots() };
        }
        let head = I::load(&self.head.0, Ordering::Acquire);
        let tail = I::load(&self.tail.0, Ordering::Acquire);
        self.active_halves.store(2, Ordering::Release);
        (
            ProducerCore::from_parts(self, head, tail),
            ConsumerCore::from_parts(self, head, tail),
        )
    }

    pub(crate) fn arm_two_halves(&self) -> (I, I) {
        let head = I::load(&self.head.0, Ordering::Acquire);
        let tail = I::load(&self.tail.0, Ordering::Acquire);
        self.active_halves.store(2, Ordering::Release);
        (head, tail)
    }

    #[inline(always)]
    pub(crate) fn publish_tail_raw(&self, cached_tail: &mut I, next_tail: I) {
        *cached_tail = next_tail;
        I::store(&self.tail.0, next_tail, Ordering::Release);
    }

    /// Copies `src` into the two-segment physical slots starting at `start_tail`.
    ///
    /// # Safety
    /// Caller must ensure `src.len() <= free_slots` observed after `Acquire` on `head`,
    /// so every written slot is disjoint from all live consumer slots.
    #[inline(always)]
    pub(crate) unsafe fn copy_into_slots_raw(&self, start_tail: I, src: &[T])
    where
        T: Copy,
    {
        let n = src.len();
        if n == 0 {
            return;
        }
        let (start, seg1, seg2) = two_segment_split::<CAP>(start_tail.as_usize(), n);
        #[cfg(not(loom))]
        {
            // SAFETY: `spsc_two_segment_bounds`, `spsc_two_segment_index_bijection`,
            // `spsc_two_segment_disjoint_from_live`, `spsc_two_segment_push_pop_equiv`, and
            // `spsc_u32_batch_and_two_segment_disjoint` discharge in-bounds, non-overlapping,
            // FIFO-exact writes for `[start, start+seg1)` and `[0, seg2)`.
            let base = self.slots.as_mut_ptr().cast::<T>();
            if seg1 > 0 {
                unsafe {
                    ptr::copy_nonoverlapping(src.as_ptr(), base.add(start), seg1);
                }
            }
            if seg2 > 0 {
                unsafe {
                    ptr::copy_nonoverlapping(src.as_ptr().add(seg1), base, seg2);
                }
            }
        }
        #[cfg(loom)]
        {
            for (j, &item) in src[..seg1].iter().enumerate() {
                self.slots.with_slot_mut(start + j, |p| unsafe {
                    (*p).write(item);
                });
            }
            for (j, &item) in src[seg1..seg1 + seg2].iter().enumerate() {
                self.slots.with_slot_mut(j, |p| unsafe {
                    (*p).write(item);
                });
            }
        }
    }

    /// Copies `dst.len()` live elements from the two-segment physical slots starting at `start_head`.
    ///
    /// # Safety
    /// Caller must ensure `dst.len() <= available` observed after `Acquire` on `tail`,
    /// so every read slot is initialized and will not be overwritten until `head` advances.
    #[inline(always)]
    pub(crate) unsafe fn copy_from_slots_raw(&self, start_head: I, dst: &mut [T])
    where
        T: Copy,
    {
        let n = dst.len();
        if n == 0 {
            return;
        }
        let (start, seg1, seg2) = two_segment_split::<CAP>(start_head.as_usize(), n);
        #[cfg(not(loom))]
        {
            // SAFETY: `spsc_two_segment_bounds`, `spsc_two_segment_index_bijection`,
            // `spsc_two_segment_disjoint_from_live`, `spsc_two_segment_push_pop_equiv`, and
            // `spsc_u32_batch_and_two_segment_disjoint` discharge in-bounds, non-overlapping,
            // FIFO-exact reads for `[start, start+seg1)` and `[0, seg2)`.
            let base = self.slots.as_ptr().cast::<T>();
            if seg1 > 0 {
                unsafe {
                    ptr::copy_nonoverlapping(base.add(start), dst.as_mut_ptr(), seg1);
                }
            }
            if seg2 > 0 {
                unsafe {
                    ptr::copy_nonoverlapping(base, dst.as_mut_ptr().add(seg1), seg2);
                }
            }
        }
        #[cfg(loom)]
        {
            for (j, out) in dst[..seg1].iter_mut().enumerate() {
                *out = self
                    .slots
                    .with_slot(start + j, |p| unsafe { ptr::read(p).assume_init() });
            }
            for (j, out) in dst[seg1..seg1 + seg2].iter_mut().enumerate() {
                *out = self
                    .slots
                    .with_slot(j, |p| unsafe { ptr::read(p).assume_init() });
            }
        }
    }

    /// Drops `n` confirmed live elements starting at `*cached_head`, updates `counter` by the exact
    /// number of released slots, and publishes the new `head` with `Ordering::Release` strictly
    /// AFTER every element's `T::drop` finishes (both on normal exit and on panic unwind).
    ///
    /// # Safety
    /// Caller must ensure `n <= available` observed via `Acquire` on `tail` and hold exclusive
    /// consumer ownership.
    #[inline]
    pub(crate) unsafe fn discard_confirmed_raw(
        &self,
        cached_head: &mut I,
        counter: &mut u64,
        n: usize,
    ) {
        if n == 0 {
            return;
        }
        let head = *cached_head;
        if !core::mem::needs_drop::<T>() {
            let next_head = head.wrapping_add_usize(n);
            *cached_head = next_head;
            I::store(&self.head.0, next_head, Ordering::Release);
            *counter = counter.wrapping_add(n as u64);
            return;
        }

        struct DiscardGuard<'a, T, I: RingIndex, const CAP: usize> {
            storage: &'a RingStorageCore<T, I, CAP>,
            cached_head: &'a mut I,
            counter: &'a mut u64,
            dropped: u64,
            next_head: I,
        }

        impl<T, I: RingIndex, const CAP: usize> Drop for DiscardGuard<'_, T, I, CAP> {
            fn drop(&mut self) {
                *self.counter = self.counter.wrapping_add(self.dropped);
                *self.cached_head = self.next_head;
                I::store(&self.storage.head.0, self.next_head, Ordering::Release);
            }
        }

        let mut guard = DiscardGuard {
            storage: self,
            cached_head,
            counter,
            dropped: 0,
            next_head: head,
        };
        for _ in 0..n {
            let idx = guard.next_head.slot_index(Self::MASK);
            guard.next_head = guard.next_head.wrapping_add_usize(1);
            guard.dropped = guard.dropped.wrapping_add(1);
            // SAFETY: Slot `idx` is live in `[head, head + n)` and `self.head` remains
            // unpublished until `DiscardGuard::drop` runs strictly after `assume_init_drop()`
            // completes or unwinds, so no concurrent producer can reuse `idx` during `T::drop`.
            self.slots.with_slot_mut(idx, |p| unsafe {
                (*p).assume_init_drop();
            });
        }
    }

    #[inline(always)]
    pub(crate) fn try_push_raw(
        &self,
        cached_head: &mut I,
        cached_tail: &mut I,
        metrics: &mut ProducerMetrics,
        value: T,
    ) -> Result<(), T> {
        let tail = *cached_tail;
        if tail.wrapping_sub_usize(*cached_head) == CAP {
            *cached_head = I::load(&self.head.0, Ordering::Acquire);
            if tail.wrapping_sub_usize(*cached_head) == CAP {
                metrics.high_watermark = metrics.high_watermark.max(CAP);
                metrics.full_rejections = metrics.full_rejections.wrapping_add(1);
                return Err(value);
            }
            let idx = tail.slot_index(Self::MASK);
            // SAFETY: `tail - cached_head < CAP` after Acquire load of `head`.
            // Discharged by `spsc_producer_slot_disjoint` / `spsc_producer_slot_disjoint_u32`.
            self.slots.with_slot_mut(idx, |ptr| unsafe {
                (*ptr).write(value);
            });
            let next_tail = tail.wrapping_add_usize(1);
            self.publish_tail_raw(cached_tail, next_tail);
            let occ = next_tail.wrapping_sub_usize(*cached_head);
            metrics.high_watermark = metrics.high_watermark.max(occ);
            metrics.pushed_total = metrics.pushed_total.wrapping_add(1);
            return Ok(());
        }
        let idx = tail.slot_index(Self::MASK);
        // SAFETY: `tail - cached_head < CAP` and `*cached_head` was observed via Acquire.
        // By `spsc_producer_slot_disjoint` / `spsc_producer_slot_disjoint_u32`, `idx` does not
        // alias any live consumer slot.
        self.slots.with_slot_mut(idx, |ptr| unsafe {
            (*ptr).write(value);
        });
        self.publish_tail_raw(cached_tail, tail.wrapping_add_usize(1));
        metrics.pushed_total = metrics.pushed_total.wrapping_add(1);
        Ok(())
    }

    #[inline(always)]
    pub(crate) fn push_slice_raw(
        &self,
        cached_head: &mut I,
        cached_tail: &mut I,
        metrics: &mut ProducerMetrics,
        src: &[T],
    ) -> usize
    where
        T: Copy,
    {
        if src.is_empty() {
            return 0;
        }
        let tail = *cached_tail;
        let mut free = CAP - tail.wrapping_sub_usize(*cached_head);
        let refreshed = free < src.len();
        if refreshed {
            *cached_head = I::load(&self.head.0, Ordering::Acquire);
            free = CAP - tail.wrapping_sub_usize(*cached_head);
        }
        let n = src.len().min(free);
        if n == 0 {
            metrics.high_watermark = metrics.high_watermark.max(CAP);
            metrics.full_rejections = metrics.full_rejections.wrapping_add(1);
            return 0;
        }
        // SAFETY: `n <= free`, so `len + n <= CAP`. Discharged by `spsc_two_segment_*` and
        // `spsc_u32_batch_and_two_segment_disjoint`.
        unsafe { self.copy_into_slots_raw(tail, &src[..n]) };
        let next_tail = tail.wrapping_add_usize(n);
        self.publish_tail_raw(cached_tail, next_tail);
        metrics.pushed_total = metrics.pushed_total.wrapping_add(n as u64);
        if refreshed {
            let occ = next_tail.wrapping_sub_usize(*cached_head);
            metrics.high_watermark = metrics.high_watermark.max(occ);
        }
        n
    }

    #[cfg(not(loom))]
    #[inline]
    pub(crate) fn write_grant_raw<'a>(
        &'a self,
        cached_head: &mut I,
        cached_tail: &'a mut I,
        metrics: &'a mut ProducerMetrics,
        max_len: usize,
    ) -> WriteGrantCore<'a, T, I, CAP> {
        let tail = *cached_tail;
        if max_len == 0 {
            return WriteGrantCore {
                storage: self,
                cached_tail,
                metrics,
                refreshed_head: None,
                start_tail: tail,
                len: 0,
                _not_sync: PhantomData,
            };
        }
        let mut free = CAP - tail.wrapping_sub_usize(*cached_head);
        let refreshed_head = if free < max_len {
            let ch = I::load(&self.head.0, Ordering::Acquire);
            *cached_head = ch;
            free = CAP - tail.wrapping_sub_usize(ch);
            metrics.high_watermark = metrics.high_watermark.max(CAP - free);
            Some(ch)
        } else {
            None
        };
        WriteGrantCore {
            storage: self,
            cached_tail,
            metrics,
            refreshed_head,
            start_tail: tail,
            len: max_len.min(free),
            _not_sync: PhantomData,
        }
    }

    #[inline(always)]
    pub(crate) fn available_slots_raw(
        &self,
        cached_head: &mut I,
        cached_tail: I,
        metrics: &mut ProducerMetrics,
    ) -> usize {
        *cached_head = I::load(&self.head.0, Ordering::Acquire);
        let occ = cached_tail.wrapping_sub_usize(*cached_head);
        metrics.high_watermark = metrics.high_watermark.max(occ);
        CAP - occ
    }

    #[inline(always)]
    pub(crate) fn try_pop_raw(
        &self,
        cached_head: &mut I,
        cached_tail: &mut I,
        metrics: &mut ConsumerMetrics,
    ) -> Option<T> {
        let head = *cached_head;
        if *cached_tail == head {
            *cached_tail = I::load(&self.tail.0, Ordering::Acquire);
            let avail = cached_tail.wrapping_sub_usize(head);
            metrics.high_watermark = metrics.high_watermark.max(avail);
            if avail == 0 {
                metrics.empty_polls = metrics.empty_polls.wrapping_add(1);
                return None;
            }
        }
        let idx = head.slot_index(Self::MASK);
        // SAFETY: `*cached_tail != head` after Acquire load of `tail`, so slot `idx` was written
        // by the producer before its Release store to `tail` and will not be overwritten until
        // we publish `head + 1` with Release below.
        let value = self
            .slots
            .with_slot(idx, |ptr| unsafe { ptr::read(ptr).assume_init() });
        let next_head = head.wrapping_add_usize(1);
        *cached_head = next_head;
        I::store(&self.head.0, next_head, Ordering::Release);
        metrics.popped_total = metrics.popped_total.wrapping_add(1);
        Some(value)
    }

    #[inline(always)]
    pub(crate) fn pop_slice_raw(
        &self,
        cached_head: &mut I,
        cached_tail: &mut I,
        metrics: &mut ConsumerMetrics,
        dst: &mut [T],
    ) -> usize
    where
        T: Copy,
    {
        if dst.is_empty() {
            return 0;
        }
        let head = *cached_head;
        let mut avail = cached_tail.wrapping_sub_usize(head);
        if avail < dst.len() {
            *cached_tail = I::load(&self.tail.0, Ordering::Acquire);
            avail = cached_tail.wrapping_sub_usize(head);
            metrics.high_watermark = metrics.high_watermark.max(avail);
        }
        let n = dst.len().min(avail);
        if n == 0 {
            metrics.empty_polls = metrics.empty_polls.wrapping_add(1);
            return 0;
        }
        // SAFETY: `n <= tail - head`, all `n` slots were published via producer's Release on `tail`.
        unsafe { self.copy_from_slots_raw(head, &mut dst[..n]) };
        let next_head = head.wrapping_add_usize(n);
        *cached_head = next_head;
        I::store(&self.head.0, next_head, Ordering::Release);
        metrics.popped_total = metrics.popped_total.wrapping_add(n as u64);
        n
    }

    #[cfg(not(loom))]
    #[inline(always)]
    pub(crate) fn peek_raw<'a>(
        &'a self,
        cached_head: I,
        cached_tail: &mut I,
        metrics: &mut ConsumerMetrics,
    ) -> Option<&'a T> {
        if *cached_tail == cached_head {
            *cached_tail = I::load(&self.tail.0, Ordering::Acquire);
            let avail = cached_tail.wrapping_sub_usize(cached_head);
            metrics.high_watermark = metrics.high_watermark.max(avail);
            if avail == 0 {
                return None;
            }
        }
        let idx = cached_head.slot_index(Self::MASK);
        // SAFETY: `*cached_tail != cached_head` after Acquire on `tail`, so slot `idx` is
        // initialized and disjoint from all producer writes until the consumer advances `head`.
        Some(unsafe { (*self.slots.as_ptr().add(idx)).assume_init_ref() })
    }

    #[inline(always)]
    pub(crate) fn peek_with_raw<R>(
        &self,
        cached_head: I,
        cached_tail: &mut I,
        metrics: &mut ConsumerMetrics,
        f: impl FnOnce(&T) -> R,
    ) -> Option<R> {
        if *cached_tail == cached_head {
            *cached_tail = I::load(&self.tail.0, Ordering::Acquire);
            let avail = cached_tail.wrapping_sub_usize(cached_head);
            metrics.high_watermark = metrics.high_watermark.max(avail);
            if avail == 0 {
                return None;
            }
        }
        let idx = cached_head.slot_index(Self::MASK);
        // SAFETY: Slot `idx` is initialized and live until the consumer advances `head`.
        Some(
            self.slots
                .with_slot(idx, |ptr| unsafe { f((*ptr).assume_init_ref()) }),
        )
    }

    #[inline(always)]
    pub(crate) fn peek_slice_raw(
        &self,
        cached_head: I,
        cached_tail: &mut I,
        metrics: &mut ConsumerMetrics,
        dst: &mut [T],
    ) -> usize
    where
        T: Copy,
    {
        if dst.is_empty() {
            return 0;
        }
        let mut avail = cached_tail.wrapping_sub_usize(cached_head);
        if avail < dst.len() {
            *cached_tail = I::load(&self.tail.0, Ordering::Acquire);
            avail = cached_tail.wrapping_sub_usize(cached_head);
            metrics.high_watermark = metrics.high_watermark.max(avail);
        }
        let n = dst.len().min(avail);
        if n == 0 {
            return 0;
        }
        // SAFETY: `n <= avail`, all `n` slots are live and initialized; `head` is not advanced.
        unsafe { self.copy_from_slots_raw(cached_head, &mut dst[..n]) };
        n
    }

    #[inline]
    pub(crate) fn discard_raw(
        &self,
        cached_head: &mut I,
        cached_tail: &mut I,
        metrics: &mut ConsumerMetrics,
        count: usize,
    ) -> usize {
        if count == 0 {
            return 0;
        }
        let head = *cached_head;
        let mut avail = cached_tail.wrapping_sub_usize(head);
        if avail < count {
            *cached_tail = I::load(&self.tail.0, Ordering::Acquire);
            avail = cached_tail.wrapping_sub_usize(head);
            metrics.high_watermark = metrics.high_watermark.max(avail);
        }
        let n = count.min(avail);
        // SAFETY: `n <= avail` observed after Acquire on `tail`; `discard_confirmed_raw` drops
        // every slot strictly before publishing `head` with Release.
        unsafe {
            self.discard_confirmed_raw(cached_head, &mut metrics.discarded_total, n);
        }
        n
    }

    #[cfg(not(loom))]
    #[inline]
    pub(crate) fn read_grant_raw<'a>(
        &'a self,
        cached_head: &'a mut I,
        cached_tail: &mut I,
        metrics: &'a mut ConsumerMetrics,
        max_len: usize,
    ) -> ReadGrantCore<'a, T, I, CAP> {
        let head = *cached_head;
        if max_len == 0 {
            return ReadGrantCore {
                storage: self,
                cached_head,
                metrics,
                start_head: head,
                len: 0,
                _not_sync: PhantomData,
            };
        }
        let mut avail = cached_tail.wrapping_sub_usize(head);
        if avail < max_len {
            *cached_tail = I::load(&self.tail.0, Ordering::Acquire);
            avail = cached_tail.wrapping_sub_usize(head);
            metrics.high_watermark = metrics.high_watermark.max(avail);
        }
        ReadGrantCore {
            storage: self,
            cached_head,
            metrics,
            start_head: head,
            len: max_len.min(avail),
            _not_sync: PhantomData,
        }
    }

    #[inline(always)]
    pub(crate) fn readable_len_raw(
        &self,
        cached_head: I,
        cached_tail: &mut I,
        metrics: &mut ConsumerMetrics,
    ) -> usize {
        *cached_tail = I::load(&self.tail.0, Ordering::Acquire);
        let avail = cached_tail.wrapping_sub_usize(cached_head);
        metrics.high_watermark = metrics.high_watermark.max(avail);
        avail
    }

    pub(crate) fn release_half(&self) {
        if self.active_halves.fetch_sub(1, Ordering::AcqRel) == 1 {
            // SAFETY: Both halves have now dropped; `AcqRel` establishes happens-before from
            // the peer half's operations to this cleanup pass.
            unsafe { self.drain_live_slots() };
        }
    }

    /// Drops every initialized element in `[head..tail)` while advancing `head` prior to each
    /// element drop so an unwinding `T::drop` cannot double-drop already processed slots.
    ///
    /// # Safety
    /// Caller must hold exclusive access to `self` with no concurrent producer or consumer.
    pub(crate) unsafe fn drain_live_slots(&self) {
        let mut head = I::load(&self.head.0, Ordering::Acquire);
        let tail = I::load(&self.tail.0, Ordering::Acquire);
        while head != tail {
            let idx = head.slot_index(Self::MASK);
            head = head.wrapping_add_usize(1);
            I::store(&self.head.0, head, Ordering::Release);
            self.slots.with_slot_mut(idx, |ptr| unsafe {
                (*ptr).assume_init_drop();
            });
        }
    }
}

impl<T, I: RingIndex, const CAP: usize> Default for RingStorageCore<T, I, CAP> {
    fn default() -> Self {
        Self::new_runtime_with_initial_index(0)
    }
}

impl<T, I: RingIndex, const CAP: usize> Drop for RingStorageCore<T, I, CAP> {
    fn drop(&mut self) {
        // SAFETY: `&mut self` guarantees exclusive access; drains any slots left if a handle
        // was forgotten (`mem::forget`). If both halves dropped normally, `head == tail`.
        unsafe { self.drain_live_slots() };
    }
}

/// Zero-copy write reservation over up to two contiguous uninitialized physical ring segments.
///
/// Dropping a `WriteGrantCore` without committing publishes `0` elements. Strictly `!Sync` for
/// all `T` and `Send` iff `T: Send`.
#[cfg(not(loom))]
pub struct WriteGrantCore<'a, T, I: RingIndex, const CAP: usize> {
    storage: &'a RingStorageCore<T, I, CAP>,
    cached_tail: &'a mut I,
    metrics: &'a mut ProducerMetrics,
    refreshed_head: Option<I>,
    start_tail: I,
    len: usize,
    _not_sync: PhantomData<Cell<()>>,
}

/// Native-index zero-copy write grant alias.
#[cfg(not(loom))]
pub type WriteGrant<'a, T, const CAP: usize> = WriteGrantCore<'a, T, NativeIndex, CAP>;

/// 32-bit-indexed zero-copy write grant alias.
#[cfg(not(loom))]
pub type WriteGrantU32<'a, T, const CAP: usize> = WriteGrantCore<'a, T, u32, CAP>;

#[cfg(not(loom))]
impl<T, I: RingIndex, const CAP: usize> WriteGrantCore<'_, T, I, CAP> {
    /// Total number of reserved writable slots across both physical segments.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if no writable slots were available.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the two contiguous uninitialized physical write segments `(first, second)`.
    ///
    /// Logical slot order is `first` followed by `second`; `second` is empty when the reservation
    /// does not cross the physical array boundary.
    #[inline]
    pub fn slices(&mut self) -> (&mut [MaybeUninit<T>], &mut [MaybeUninit<T>]) {
        let (start, seg1, seg2) = two_segment_split::<CAP>(self.start_tail.as_usize(), self.len);
        let base = self.storage.slots.as_mut_ptr();
        // SAFETY: `spsc_two_segment_bounds`, `spsc_two_segment_disjoint_from_live`, and
        // `spsc_u32_batch_and_two_segment_disjoint` prove `[start, start + seg1)` and `[0, seg2)`
        // are in-bounds, mutually disjoint, and disjoint from all live consumer slots.
        let first = if seg1 == 0 {
            &mut []
        } else {
            unsafe { core::slice::from_raw_parts_mut(base.add(start), seg1) }
        };
        let second = if seg2 == 0 {
            &mut []
        } else {
            unsafe { core::slice::from_raw_parts_mut(base, seg2) }
        };
        (first, second)
    }

    #[inline(always)]
    fn finish_publish(self, written: usize) {
        let next_tail = self.start_tail.wrapping_add_usize(written);
        self.storage.publish_tail_raw(self.cached_tail, next_tail);
        self.metrics.pushed_total = self.metrics.pushed_total.wrapping_add(written as u64);
        if let Some(rh) = self.refreshed_head {
            let occ = next_tail.wrapping_sub_usize(rh);
            self.metrics.high_watermark = self.metrics.high_watermark.max(occ);
        }
    }

    /// Copies up to `self.len()` elements from `src` into the grant and commits them with `Release`.
    #[inline]
    pub fn commit_copy(self, src: &[T]) -> usize
    where
        T: Copy,
    {
        let n = src.len().min(self.len);
        if n == 0 {
            return 0;
        }
        // SAFETY: `n <= self.len <= free`, discharged by `spsc_two_segment_disjoint_from_live`.
        unsafe { self.storage.copy_into_slots_raw(self.start_tail, &src[..n]) };
        self.finish_publish(n);
        n
    }

    /// Initializes up to `count.min(self.len())` slots in FIFO order using `f(logical_index)` and
    /// publishes them atomically with `Release`.
    ///
    /// If `f` panics on slot `j`, slots `0..j` are dropped in reverse order and `tail` is never
    /// published (zero leaks, zero partial publication).
    #[inline]
    pub fn commit_with(self, count: usize, mut f: impl FnMut(usize) -> T) -> usize {
        let n = count.min(self.len);
        if n == 0 {
            return 0;
        }

        struct InitGuard<'a, T, I: RingIndex, const CAP: usize> {
            storage: &'a RingStorageCore<T, I, CAP>,
            start_tail: I,
            initialized: usize,
        }

        impl<T, I: RingIndex, const CAP: usize> Drop for InitGuard<'_, T, I, CAP> {
            fn drop(&mut self) {
                while self.initialized > 0 {
                    self.initialized -= 1;
                    let idx = self
                        .start_tail
                        .wrapping_add_usize(self.initialized)
                        .slot_index(RingStorageCore::<T, I, CAP>::MASK);
                    // SAFETY: Slots `0..initialized` were written by `f` and never published.
                    self.storage.slots.with_slot_mut(idx, |p| unsafe {
                        (*p).assume_init_drop();
                    });
                }
            }
        }

        let mut guard = InitGuard {
            storage: self.storage,
            start_tail: self.start_tail,
            initialized: 0,
        };
        for j in 0..n {
            let val = f(j);
            let idx = self
                .start_tail
                .wrapping_add_usize(j)
                .slot_index(RingStorageCore::<T, I, CAP>::MASK);
            // SAFETY: `j < n <= self.len <= free`; slot `idx` is disjoint from all live slots.
            self.storage.slots.with_slot_mut(idx, |p| unsafe {
                (*p).write(val);
            });
            guard.initialized = j + 1;
        }
        guard.initialized = 0;
        drop(guard);
        self.finish_publish(n);
        n
    }

    /// Publishes `written` caller-initialized elements with `Ordering::Release`.
    ///
    /// # Panics
    /// Panics if `written > self.len()`.
    ///
    /// # Safety
    /// The caller must have initialized the first `written` logical slots in FIFO order across
    /// the slices returned by [`WriteGrantCore::slices`] (filling `first`, then `second`).
    #[inline]
    pub unsafe fn commit(self, written: usize) {
        assert!(
            written <= self.len,
            "WriteGrant::commit written ({written}) exceeds grant length ({})",
            self.len
        );
        if written > 0 {
            self.finish_publish(written);
        }
    }
}

/// Zero-copy read reservation over up to two contiguous initialized physical ring segments.
///
/// Dropping a `ReadGrantCore` without calling [`ReadGrantCore::release`] leaves `head` unchanged
/// (non-destructive peek). Strictly `!Sync` for all `T` and `Send` iff `T: Send`.
#[cfg(not(loom))]
pub struct ReadGrantCore<'a, T, I: RingIndex, const CAP: usize> {
    storage: &'a RingStorageCore<T, I, CAP>,
    cached_head: &'a mut I,
    metrics: &'a mut ConsumerMetrics,
    start_head: I,
    len: usize,
    _not_sync: PhantomData<Cell<()>>,
}

/// Native-index zero-copy read grant alias.
#[cfg(not(loom))]
pub type ReadGrant<'a, T, const CAP: usize> = ReadGrantCore<'a, T, NativeIndex, CAP>;

/// 32-bit-indexed zero-copy read grant alias.
#[cfg(not(loom))]
pub type ReadGrantU32<'a, T, const CAP: usize> = ReadGrantCore<'a, T, u32, CAP>;

#[cfg(not(loom))]
impl<T, I: RingIndex, const CAP: usize> ReadGrantCore<'_, T, I, CAP> {
    /// Total number of readable elements across both physical segments.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if no readable elements were available.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns the two contiguous initialized physical read segments `(first, second)` in FIFO order.
    #[inline]
    pub fn slices(&self) -> (&[T], &[T]) {
        let (start, seg1, seg2) = two_segment_split::<CAP>(self.start_head.as_usize(), self.len);
        let base = self.storage.slots.as_ptr().cast::<T>();
        // SAFETY: `spsc_two_segment_bounds`, `spsc_two_segment_disjoint_from_live`, and
        // `spsc_u32_batch_and_two_segment_disjoint` prove `[start, start + seg1)` and `[0, seg2)`
        // are initialized, in-bounds, mutually disjoint, and disjoint from producer writes until
        // `release` advances `head`. `ReadGrantCore` is `!Sync`, preventing cross-thread `&T` races.
        let first = if seg1 == 0 {
            &[]
        } else {
            unsafe { core::slice::from_raw_parts(base.add(start), seg1) }
        };
        let second = if seg2 == 0 {
            &[]
        } else {
            unsafe { core::slice::from_raw_parts(base, seg2) }
        };
        (first, second)
    }

    /// Copies up to `dst.len().min(self.len())` readable elements into `dst` without advancing `head`.
    #[inline]
    pub fn copy_to_slice(&self, dst: &mut [T]) -> usize
    where
        T: Copy,
    {
        let n = dst.len().min(self.len);
        if n == 0 {
            return 0;
        }
        // SAFETY: `n <= self.len <= avail`, all `n` slots are live and initialized.
        unsafe {
            self.storage
                .copy_from_slots_raw(self.start_head, &mut dst[..n])
        };
        n
    }

    /// Drops the first `consumed` logical elements in FIFO order and publishes the updated `head`
    /// with `Ordering::Release` strictly after every `T::drop` completes.
    ///
    /// # Panics
    /// Panics if `consumed > self.len()`.
    #[inline]
    pub fn release(self, consumed: usize) {
        assert!(
            consumed <= self.len,
            "ReadGrant::release consumed ({consumed}) exceeds grant length ({})",
            self.len
        );
        // SAFETY: `consumed <= self.len <= avail` and consumer holds exclusive ownership.
        unsafe {
            self.storage.discard_confirmed_raw(
                self.cached_head,
                &mut self.metrics.popped_total,
                consumed,
            );
        }
    }
}

fn split_static_core<T: Send, I: RingIndex, const CAP: usize>(
    storage: &'static RingStorageCore<T, I, CAP>,
) -> Option<(
    ProducerCore<'static, T, I, CAP>,
    ConsumerCore<'static, T, I, CAP>,
)> {
    const { RingStorageCore::<T, I, CAP>::assert_valid_cap() };
    storage
        .claimed
        .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
        .ok()?;
    let (head, tail) = storage.arm_two_halves();
    Some((
        ProducerCore::from_parts(storage, head, tail),
        ConsumerCore::from_parts(storage, head, tail),
    ))
}

/// Claims a `&'static RingStorage` at most once and splits it into static [`Producer`] and
/// [`Consumer`] handles. Returns `None` on subsequent calls.
pub fn split_static<T: Send, const CAP: usize>(
    storage: &'static RingStorage<T, CAP>,
) -> Option<(Producer<'static, T, CAP>, Consumer<'static, T, CAP>)> {
    split_static_core(storage)
}

/// Claims a `&'static RingStorageU32` at most once and splits it into static [`ProducerU32`] and
/// [`ConsumerU32`] handles. Returns `None` on subsequent calls.
pub fn split_static_u32<T: Send, const CAP: usize>(
    storage: &'static RingStorageU32<T, CAP>,
) -> Option<(ProducerU32<'static, T, CAP>, ConsumerU32<'static, T, CAP>)> {
    split_static_core(storage)
}

/// Producer endpoint of a borrowed SPSC ring buffer parameterized by index width `I`.
pub struct ProducerCore<'a, T, I: RingIndex, const CAP: usize> {
    storage: &'a RingStorageCore<T, I, CAP>,
    cached_head: I,
    cached_tail: I,
    metrics: ProducerMetrics,
    _not_sync: PhantomData<Cell<()>>,
}

/// Native-index borrowed producer alias.
pub type Producer<'a, T, const CAP: usize> = ProducerCore<'a, T, NativeIndex, CAP>;

/// 32-bit-indexed borrowed producer alias.
pub type ProducerU32<'a, T, const CAP: usize> = ProducerCore<'a, T, u32, CAP>;

impl<'a, T, I: RingIndex, const CAP: usize> ProducerCore<'a, T, I, CAP> {
    fn from_parts(storage: &'a RingStorageCore<T, I, CAP>, head: I, tail: I) -> Self {
        Self {
            storage,
            cached_head: head,
            cached_tail: tail,
            metrics: ProducerMetrics::default(),
            _not_sync: PhantomData,
        }
    }

    /// Attempts to push one element into the ring. Returns `Err(value)` if full.
    #[inline]
    pub fn try_push(&mut self, value: T) -> Result<(), T> {
        self.storage.try_push_raw(
            &mut self.cached_head,
            &mut self.cached_tail,
            &mut self.metrics,
            value,
        )
    }

    /// Copies as many elements as fit from `src` into the ring and returns the count written.
    #[inline]
    pub fn push_slice(&mut self, src: &[T]) -> usize
    where
        T: Copy,
    {
        self.storage.push_slice_raw(
            &mut self.cached_head,
            &mut self.cached_tail,
            &mut self.metrics,
            src,
        )
    }

    /// Reserves up to `max_len` free writable slots for zero-copy two-segment population.
    #[cfg(not(loom))]
    #[inline]
    pub fn write_grant(&mut self, max_len: usize) -> WriteGrantCore<'_, T, I, CAP> {
        self.storage.write_grant_raw(
            &mut self.cached_head,
            &mut self.cached_tail,
            &mut self.metrics,
            max_len,
        )
    }

    /// Refreshes the consumer index and returns the number of free slots.
    #[inline]
    pub fn available_slots(&mut self) -> usize {
        self.storage
            .available_slots_raw(&mut self.cached_head, self.cached_tail, &mut self.metrics)
    }

    /// Refreshes the consumer index and returns `true` iff no free slots remain.
    #[inline]
    pub fn is_full(&mut self) -> bool {
        self.available_slots() == 0
    }

    /// Returns the fixed capacity `CAP` of the ring buffer.
    #[inline(always)]
    pub const fn capacity(&self) -> usize {
        CAP
    }

    /// Returns a snapshot of local non-atomic producer telemetry.
    #[inline(always)]
    pub const fn metrics(&self) -> ProducerMetrics {
        self.metrics
    }

    /// Resets `metrics().high_watermark` to `0`, starting a new monotonically non-decreasing epoch.
    #[inline(always)]
    pub fn reset_watermark(&mut self) {
        self.metrics.high_watermark = 0;
    }
}

impl<T, I: RingIndex, const CAP: usize> Drop for ProducerCore<'_, T, I, CAP> {
    fn drop(&mut self) {
        self.storage.release_half();
    }
}

/// Consumer endpoint of a borrowed SPSC ring buffer parameterized by index width `I`.
pub struct ConsumerCore<'a, T, I: RingIndex, const CAP: usize> {
    storage: &'a RingStorageCore<T, I, CAP>,
    cached_head: I,
    cached_tail: I,
    metrics: ConsumerMetrics,
    _not_sync: PhantomData<Cell<()>>,
}

/// Native-index borrowed consumer alias.
pub type Consumer<'a, T, const CAP: usize> = ConsumerCore<'a, T, NativeIndex, CAP>;

/// 32-bit-indexed borrowed consumer alias.
pub type ConsumerU32<'a, T, const CAP: usize> = ConsumerCore<'a, T, u32, CAP>;

impl<'a, T, I: RingIndex, const CAP: usize> ConsumerCore<'a, T, I, CAP> {
    fn from_parts(storage: &'a RingStorageCore<T, I, CAP>, head: I, tail: I) -> Self {
        Self {
            storage,
            cached_head: head,
            cached_tail: tail,
            metrics: ConsumerMetrics::default(),
            _not_sync: PhantomData,
        }
    }

    /// Attempts to pop the oldest element from the ring. Returns `None` if empty.
    #[inline]
    pub fn try_pop(&mut self) -> Option<T> {
        self.storage.try_pop_raw(
            &mut self.cached_head,
            &mut self.cached_tail,
            &mut self.metrics,
        )
    }

    /// Copies as many readable elements as fit into `dst` and returns the count read.
    #[inline]
    pub fn pop_slice(&mut self, dst: &mut [T]) -> usize
    where
        T: Copy,
    {
        self.storage.pop_slice_raw(
            &mut self.cached_head,
            &mut self.cached_tail,
            &mut self.metrics,
            dst,
        )
    }

    /// Returns a shared reference to the oldest queued element without advancing `head`.
    #[cfg(not(loom))]
    #[inline]
    pub fn peek(&mut self) -> Option<&T> {
        self.storage
            .peek_raw(self.cached_head, &mut self.cached_tail, &mut self.metrics)
    }

    /// Inspects the oldest queued element via closure `f` without advancing `head`.
    #[inline]
    pub fn peek_with<R>(&mut self, f: impl FnOnce(&T) -> R) -> Option<R> {
        self.storage.peek_with_raw(
            self.cached_head,
            &mut self.cached_tail,
            &mut self.metrics,
            f,
        )
    }

    /// Copies up to `dst.len()` oldest elements into `dst` without advancing `head`.
    #[inline]
    pub fn peek_slice(&mut self, dst: &mut [T]) -> usize
    where
        T: Copy,
    {
        self.storage.peek_slice_raw(
            self.cached_head,
            &mut self.cached_tail,
            &mut self.metrics,
            dst,
        )
    }

    /// Drops up to `count` oldest elements in FIFO order and returns the number discarded.
    ///
    /// Runs in `O(1)` when `!core::mem::needs_drop::<T>()`, and drops every element strictly
    /// before publishing `head` with `Ordering::Release` when `T` needs drop.
    #[inline]
    pub fn discard(&mut self, count: usize) -> usize {
        self.storage.discard_raw(
            &mut self.cached_head,
            &mut self.cached_tail,
            &mut self.metrics,
            count,
        )
    }

    /// Reserves up to `max_len` readable slots for zero-copy two-segment inspection and release.
    #[cfg(not(loom))]
    #[inline]
    pub fn read_grant(&mut self, max_len: usize) -> ReadGrantCore<'_, T, I, CAP> {
        self.storage.read_grant_raw(
            &mut self.cached_head,
            &mut self.cached_tail,
            &mut self.metrics,
            max_len,
        )
    }

    /// Refreshes the producer index and returns the number of queued elements.
    #[inline]
    pub fn readable_len(&mut self) -> usize {
        self.storage
            .readable_len_raw(self.cached_head, &mut self.cached_tail, &mut self.metrics)
    }

    /// Refreshes the producer index and returns `true` iff no queued elements remain.
    #[inline]
    pub fn is_empty(&mut self) -> bool {
        self.readable_len() == 0
    }

    /// Returns the fixed capacity `CAP` of the ring buffer.
    #[inline(always)]
    pub const fn capacity(&self) -> usize {
        CAP
    }

    /// Returns a snapshot of local non-atomic consumer telemetry.
    #[inline(always)]
    pub const fn metrics(&self) -> ConsumerMetrics {
        self.metrics
    }

    /// Resets `metrics().high_watermark` to `0`, starting a new monotonically non-decreasing epoch.
    #[inline(always)]
    pub fn reset_watermark(&mut self) {
        self.metrics.high_watermark = 0;
    }
}

impl<T, I: RingIndex, const CAP: usize> Drop for ConsumerCore<'_, T, I, CAP> {
    fn drop(&mut self) {
        self.storage.release_half();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cache_padded_head_and_tail_occupy_distinct_cache_lines() {
        assert_eq!(core::mem::align_of::<CachePadded<u64>>(), 128);
        let head_off = core::mem::offset_of!(RingStorage<u64, 4>, head);
        let tail_off = core::mem::offset_of!(RingStorage<u64, 4>, tail);
        assert!(head_off.abs_diff(tail_off) >= 128);

        let head32_off = core::mem::offset_of!(RingStorageU32<u64, 4>, head);
        let tail32_off = core::mem::offset_of!(RingStorageU32<u64, 4>, tail);
        assert!(head32_off.abs_diff(tail32_off) >= 128);
    }
}
