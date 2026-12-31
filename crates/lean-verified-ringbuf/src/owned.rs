//! Owned `Arc`-backed SPSC endpoints enabled via the `alloc` feature.

use core::cell::Cell;
use core::marker::PhantomData;

use crate::spsc::{ConsumerMetrics, ProducerMetrics, RingStorage};
#[cfg(not(loom))]
use crate::spsc::{ReadGrant, WriteGrant};
use crate::sync::{Arc, Index};

/// Allocates a new heap-backed SPSC ring buffer and returns owned `(Producer, Consumer)` handles.
pub fn new_spsc<T: Send, const CAP: usize>() -> (OwnedProducer<T, CAP>, OwnedConsumer<T, CAP>) {
    new_spsc_with_initial_index(0)
}

/// Allocates a new heap-backed SPSC ring buffer seeded at `initial_index`.
pub fn new_spsc_with_initial_index<T: Send, const CAP: usize>(
    initial_index: u64,
) -> (OwnedProducer<T, CAP>, OwnedConsumer<T, CAP>) {
    let storage = Arc::new(RingStorage::<T, CAP>::new_with_initial_index(initial_index));
    let (head, tail) = storage.arm_two_halves();
    (
        OwnedProducer {
            storage: Arc::clone(&storage),
            cached_head: head,
            cached_tail: tail,
            metrics: ProducerMetrics::default(),
            _not_sync: PhantomData,
        },
        OwnedConsumer {
            storage,
            cached_head: head,
            cached_tail: tail,
            metrics: ConsumerMetrics::default(),
            _not_sync: PhantomData,
        },
    )
}

/// Owned producer endpoint backed by `Arc<RingStorage<T, CAP>>`.
pub struct OwnedProducer<T, const CAP: usize> {
    storage: Arc<RingStorage<T, CAP>>,
    cached_head: Index,
    cached_tail: Index,
    metrics: ProducerMetrics,
    _not_sync: PhantomData<Cell<()>>,
}

impl<T, const CAP: usize> OwnedProducer<T, CAP> {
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
    pub fn write_grant(&mut self, max_len: usize) -> WriteGrant<'_, T, CAP> {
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

impl<T, const CAP: usize> Drop for OwnedProducer<T, CAP> {
    fn drop(&mut self) {
        self.storage.release_half();
    }
}

/// Owned consumer endpoint backed by `Arc<RingStorage<T, CAP>>`.
pub struct OwnedConsumer<T, const CAP: usize> {
    storage: Arc<RingStorage<T, CAP>>,
    cached_head: Index,
    cached_tail: Index,
    metrics: ConsumerMetrics,
    _not_sync: PhantomData<Cell<()>>,
}

impl<T, const CAP: usize> OwnedConsumer<T, CAP> {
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
    pub fn read_grant(&mut self, max_len: usize) -> ReadGrant<'_, T, CAP> {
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

impl<T, const CAP: usize> Drop for OwnedConsumer<T, CAP> {
    fn drop(&mut self) {
        self.storage.release_half();
    }
}
