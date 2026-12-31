//! Owned `Arc`-backed SPSC endpoints enabled via the `alloc` feature.

use core::cell::Cell;
use core::marker::PhantomData;

use crate::spsc::{ConsumerMetrics, ProducerMetrics, RingStorageCore};
#[cfg(not(loom))]
use crate::spsc::{ReadGrantCore, WriteGrantCore};
use crate::sync::{Arc, NativeIndex, RingIndex};

fn new_spsc_core<T: Send, I: RingIndex, const CAP: usize>(
    initial_index: u64,
) -> (OwnedProducerCore<T, I, CAP>, OwnedConsumerCore<T, I, CAP>) {
    let storage =
        Arc::new(RingStorageCore::<T, I, CAP>::new_runtime_with_initial_index(initial_index));
    let (head, tail) = storage.arm_two_halves();
    (
        OwnedProducerCore {
            storage: Arc::clone(&storage),
            cached_head: head,
            cached_tail: tail,
            metrics: ProducerMetrics::default(),
            _not_sync: PhantomData,
        },
        OwnedConsumerCore {
            storage,
            cached_head: head,
            cached_tail: tail,
            metrics: ConsumerMetrics::default(),
            _not_sync: PhantomData,
        },
    )
}

/// Allocates a new heap-backed native-index SPSC ring buffer and returns owned `(Producer, Consumer)` handles.
pub fn new_spsc<T: Send, const CAP: usize>() -> (OwnedProducer<T, CAP>, OwnedConsumer<T, CAP>) {
    new_spsc_with_initial_index(0)
}

/// Allocates a new heap-backed native-index SPSC ring buffer seeded at `initial_index`.
pub fn new_spsc_with_initial_index<T: Send, const CAP: usize>(
    initial_index: u64,
) -> (OwnedProducer<T, CAP>, OwnedConsumer<T, CAP>) {
    new_spsc_core(initial_index)
}

/// Allocates a new heap-backed 32-bit-indexed SPSC ring buffer and returns owned `(ProducerU32, ConsumerU32)` handles.
pub fn new_spsc_u32<T: Send, const CAP: usize>(
) -> (OwnedProducerU32<T, CAP>, OwnedConsumerU32<T, CAP>) {
    new_spsc_u32_with_initial_index(0)
}

/// Allocates a new heap-backed 32-bit-indexed SPSC ring buffer seeded at `initial_index`.
pub fn new_spsc_u32_with_initial_index<T: Send, const CAP: usize>(
    initial_index: u32,
) -> (OwnedProducerU32<T, CAP>, OwnedConsumerU32<T, CAP>) {
    new_spsc_core(u64::from(initial_index))
}

/// Owned producer endpoint backed by `Arc<RingStorageCore<T, I, CAP>>`.
pub struct OwnedProducerCore<T, I: RingIndex, const CAP: usize> {
    storage: Arc<RingStorageCore<T, I, CAP>>,
    cached_head: I,
    cached_tail: I,
    metrics: ProducerMetrics,
    _not_sync: PhantomData<Cell<()>>,
}

/// Native-index owned producer alias.
pub type OwnedProducer<T, const CAP: usize> = OwnedProducerCore<T, NativeIndex, CAP>;

/// 32-bit-indexed owned producer alias.
pub type OwnedProducerU32<T, const CAP: usize> = OwnedProducerCore<T, u32, CAP>;

impl<T, I: RingIndex, const CAP: usize> OwnedProducerCore<T, I, CAP> {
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

impl<T, I: RingIndex, const CAP: usize> Drop for OwnedProducerCore<T, I, CAP> {
    fn drop(&mut self) {
        self.storage.release_half();
    }
}

/// Owned consumer endpoint backed by `Arc<RingStorageCore<T, I, CAP>>`.
pub struct OwnedConsumerCore<T, I: RingIndex, const CAP: usize> {
    storage: Arc<RingStorageCore<T, I, CAP>>,
    cached_head: I,
    cached_tail: I,
    metrics: ConsumerMetrics,
    _not_sync: PhantomData<Cell<()>>,
}

/// Native-index owned consumer alias.
pub type OwnedConsumer<T, const CAP: usize> = OwnedConsumerCore<T, NativeIndex, CAP>;

/// 32-bit-indexed owned consumer alias.
pub type OwnedConsumerU32<T, const CAP: usize> = OwnedConsumerCore<T, u32, CAP>;

impl<T, I: RingIndex, const CAP: usize> OwnedConsumerCore<T, I, CAP> {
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

impl<T, I: RingIndex, const CAP: usize> Drop for OwnedConsumerCore<T, I, CAP> {
    fn drop(&mut self) {
        self.storage.release_half();
    }
}
