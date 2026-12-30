//! Lock-free Single-Producer Single-Consumer (SPSC) ring buffer backed by
//! Lean 4 fixed-width `UInt64` proofs (`VerifiedRingbuf/Spsc.lean`).

use core::cell::Cell;
use core::marker::PhantomData;
use core::mem::MaybeUninit;
use core::ops::{Deref, DerefMut};
use core::ptr;

use crate::sync::{AtomicBool, AtomicIndex, AtomicU8, Index, Ordering, SlotCell};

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

/// Fixed-capacity `#![no_std]` SPSC ring buffer storage.
///
/// `CAP` must be a power of two in `2..=(1 << 31)`, matching the Lean 4 validity
/// predicate `1 <= k <= 31` (`cap = 2^k`) in `VerifiedRingbuf/Spsc.lean`.
pub struct RingStorage<T, const CAP: usize> {
    head: CachePadded<AtomicIndex>,
    tail: CachePadded<AtomicIndex>,
    claimed: AtomicBool,
    active_halves: AtomicU8,
    slots: [SlotCell<MaybeUninit<T>>; CAP],
}

// SAFETY: `RingStorage` enforces single-producer / single-consumer exclusive slot ownership
// via Acquire/Release synchronization on `head` and `tail`, disjoint slot indexing proved in
// `VerifiedRingbuf.Spsc.spsc_producer_slot_disjoint` (and `spsc_producer_slot_disjoint_u32`
// for 32-bit embedded targets) + `spsc_producer_batch_disjoint`, and coordinated drop
// reclamation via `active_halves` (`AcqRel`). Elements move between threads, requiring `T: Send`.
unsafe impl<T: Send, const CAP: usize> Sync for RingStorage<T, CAP> {}

impl<T, const CAP: usize> RingStorage<T, CAP> {
    const MASK: Index = {
        Self::assert_valid_cap();
        (CAP as Index) - 1
    };

    #[inline(always)]
    const fn assert_valid_cap() {
        assert!(
            CAP.is_power_of_two() && CAP >= 2 && (CAP as u64) <= (1u64 << 31),
            "RingStorage CAP must be a power of two in 2..=(1 << 31)"
        );
    }

    /// Creates an empty ring storage starting at index `0`.
    #[cfg(not(loom))]
    pub const fn new() -> Self {
        Self::new_with_initial_index(0)
    }

    /// Creates an empty ring storage starting at index `0` (loom model-checker build).
    #[cfg(loom)]
    pub fn new() -> Self {
        Self::new_with_initial_index(0)
    }

    /// Creates an empty ring storage with both `head` and `tail` seeded at `initial_index`.
    ///
    /// Useful for exercising `u64::MAX -> 0` (or `u32::MAX -> 0` on 32-bit embedded targets)
    /// modular wrap-around deterministically.
    #[cfg(not(loom))]
    pub const fn new_with_initial_index(initial_index: u64) -> Self {
        const { Self::assert_valid_cap() };
        let seed = initial_index as Index;
        Self {
            head: CachePadded(AtomicIndex::new(seed)),
            tail: CachePadded(AtomicIndex::new(seed)),
            claimed: AtomicBool::new(false),
            active_halves: AtomicU8::new(0),
            slots: [const { SlotCell::new(MaybeUninit::uninit()) }; CAP],
        }
    }

    /// Creates an empty ring storage seeded at `initial_index` (loom model-checker build).
    #[cfg(loom)]
    pub fn new_with_initial_index(initial_index: u64) -> Self {
        const { Self::assert_valid_cap() };
        let seed = initial_index as Index;
        Self {
            head: CachePadded(AtomicIndex::new(seed)),
            tail: CachePadded(AtomicIndex::new(seed)),
            claimed: AtomicBool::new(false),
            active_halves: AtomicU8::new(0),
            slots: core::array::from_fn(|_| SlotCell::new(MaybeUninit::uninit())),
        }
    }

    /// Splits a uniquely borrowed storage into paired [`Producer`] and [`Consumer`] handles.
    pub fn split(&mut self) -> (Producer<'_, T, CAP>, Consumer<'_, T, CAP>) {
        const { Self::assert_valid_cap() };
        if self.active_halves.load(Ordering::Acquire) != 0 {
            // Prior handles were forgotten (`mem::forget`); `&mut self` proves no references exist.
            // SAFETY: exclusive `&mut self` guarantees no concurrent endpoint accesses slots.
            unsafe { self.drain_live_slots() };
        }
        let head = self.head.0.load(Ordering::Acquire);
        let tail = self.tail.0.load(Ordering::Acquire);
        self.active_halves.store(2, Ordering::Release);
        (
            Producer::from_parts(self, head, tail),
            Consumer::from_parts(self, head, tail),
        )
    }

    pub(crate) fn arm_two_halves(&self) -> (Index, Index) {
        let head = self.head.0.load(Ordering::Acquire);
        let tail = self.tail.0.load(Ordering::Acquire);
        self.active_halves.store(2, Ordering::Release);
        (head, tail)
    }

    #[inline(always)]
    pub(crate) fn try_push_raw(
        &self,
        cached_head: &mut Index,
        cached_tail: &mut Index,
        value: T,
    ) -> Result<(), T> {
        let tail = *cached_tail;
        if tail.wrapping_sub(*cached_head) == CAP as Index {
            *cached_head = self.head.0.load(Ordering::Acquire);
            if tail.wrapping_sub(*cached_head) == CAP as Index {
                return Err(value);
            }
        }
        let idx = (tail & Self::MASK) as usize;
        // SAFETY: `tail.wrapping_sub(*cached_head) < CAP` and `*cached_head` was observed via
        // Acquire. By `spsc_producer_slot_disjoint` / `spsc_producer_slot_disjoint_u32`, `idx`
        // does not alias any live consumer slot and any prior consumer read of `idx` happened-before
        // the consumer's Release on `head`.
        self.slots[idx].with_mut_ptr(|ptr| unsafe {
            (*ptr).write(value);
        });
        let next_tail = tail.wrapping_add(1);
        *cached_tail = next_tail;
        self.tail.0.store(next_tail, Ordering::Release);
        Ok(())
    }

    #[inline(always)]
    pub(crate) fn push_slice_raw(
        &self,
        cached_head: &mut Index,
        cached_tail: &mut Index,
        src: &[T],
    ) -> usize
    where
        T: Copy,
    {
        if src.is_empty() {
            return 0;
        }
        let tail = *cached_tail;
        let mut free = CAP - (tail.wrapping_sub(*cached_head) as usize);
        if free < src.len() {
            *cached_head = self.head.0.load(Ordering::Acquire);
            free = CAP - (tail.wrapping_sub(*cached_head) as usize);
        }
        let n = src.len().min(free);
        if n == 0 {
            return 0;
        }
        // SAFETY: `len + n <= CAP`. By `spsc_producer_batch_disjoint`, every written slot
        // `(tail + j) & MASK` is distinct and disjoint from all live consumer slots.
        for (j, &item) in src[..n].iter().enumerate() {
            let idx = (tail.wrapping_add(j as Index) & Self::MASK) as usize;
            self.slots[idx].with_mut_ptr(|ptr| unsafe {
                (*ptr).write(item);
            });
        }
        let next_tail = tail.wrapping_add(n as Index);
        *cached_tail = next_tail;
        self.tail.0.store(next_tail, Ordering::Release);
        n
    }

    #[inline(always)]
    pub(crate) fn available_slots_raw(&self, cached_head: &mut Index, cached_tail: Index) -> usize {
        *cached_head = self.head.0.load(Ordering::Acquire);
        CAP - (cached_tail.wrapping_sub(*cached_head) as usize)
    }

    #[inline(always)]
    pub(crate) fn try_pop_raw(
        &self,
        cached_head: &mut Index,
        cached_tail: &mut Index,
    ) -> Option<T> {
        let head = *cached_head;
        if *cached_tail == head {
            *cached_tail = self.tail.0.load(Ordering::Acquire);
            if *cached_tail == head {
                return None;
            }
        }
        let idx = (head & Self::MASK) as usize;
        // SAFETY: `*cached_tail != head` after Acquire load of `tail`, so slot `idx` was written
        // by the producer before its Release store to `tail` and will not be overwritten until
        // we publish `head + 1` with Release below.
        let value = self.slots[idx].with_ptr(|ptr| unsafe { ptr::read(ptr).assume_init() });
        let next_head = head.wrapping_add(1);
        *cached_head = next_head;
        self.head.0.store(next_head, Ordering::Release);
        Some(value)
    }

    #[inline(always)]
    pub(crate) fn pop_slice_raw(
        &self,
        cached_head: &mut Index,
        cached_tail: &mut Index,
        dst: &mut [T],
    ) -> usize
    where
        T: Copy,
    {
        if dst.is_empty() {
            return 0;
        }
        let head = *cached_head;
        let mut avail = cached_tail.wrapping_sub(head) as usize;
        if avail < dst.len() {
            *cached_tail = self.tail.0.load(Ordering::Acquire);
            avail = cached_tail.wrapping_sub(head) as usize;
        }
        let n = dst.len().min(avail);
        if n == 0 {
            return 0;
        }
        // SAFETY: `n <= tail - head`, all `n` slots were published via producer's Release on `tail`.
        for (j, out) in dst[..n].iter_mut().enumerate() {
            let idx = (head.wrapping_add(j as Index) & Self::MASK) as usize;
            *out = self.slots[idx].with_ptr(|ptr| unsafe { ptr::read(ptr).assume_init() });
        }
        let next_head = head.wrapping_add(n as Index);
        *cached_head = next_head;
        self.head.0.store(next_head, Ordering::Release);
        n
    }

    #[inline(always)]
    pub(crate) fn readable_len_raw(&self, cached_head: Index, cached_tail: &mut Index) -> usize {
        *cached_tail = self.tail.0.load(Ordering::Acquire);
        cached_tail.wrapping_sub(cached_head) as usize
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
        let mut head = self.head.0.load(Ordering::Acquire);
        let tail = self.tail.0.load(Ordering::Acquire);
        while head != tail {
            let idx = (head & Self::MASK) as usize;
            head = head.wrapping_add(1);
            self.head.0.store(head, Ordering::Release);
            self.slots[idx].with_mut_ptr(|ptr| unsafe {
                (*ptr).assume_init_drop();
            });
        }
    }
}

impl<T, const CAP: usize> Default for RingStorage<T, CAP> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T, const CAP: usize> Drop for RingStorage<T, CAP> {
    fn drop(&mut self) {
        // SAFETY: `&mut self` guarantees exclusive access; drains any slots left if a handle
        // was forgotten (`mem::forget`). If both halves dropped normally, `head == tail`.
        unsafe { self.drain_live_slots() };
    }
}

/// Claims a `&'static RingStorage` at most once and splits it into static [`Producer`] and
/// [`Consumer`] handles. Returns `None` on subsequent calls.
pub fn split_static<T: Send, const CAP: usize>(
    storage: &'static RingStorage<T, CAP>,
) -> Option<(Producer<'static, T, CAP>, Consumer<'static, T, CAP>)> {
    const { RingStorage::<T, CAP>::assert_valid_cap() };
    storage
        .claimed
        .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
        .ok()?;
    let (head, tail) = storage.arm_two_halves();
    Some((
        Producer::from_parts(storage, head, tail),
        Consumer::from_parts(storage, head, tail),
    ))
}

/// Producer endpoint of a borrowed SPSC ring buffer.
pub struct Producer<'a, T, const CAP: usize> {
    storage: &'a RingStorage<T, CAP>,
    cached_head: Index,
    cached_tail: Index,
    _not_sync: PhantomData<Cell<()>>,
}

impl<'a, T, const CAP: usize> Producer<'a, T, CAP> {
    fn from_parts(storage: &'a RingStorage<T, CAP>, head: Index, tail: Index) -> Self {
        Self {
            storage,
            cached_head: head,
            cached_tail: tail,
            _not_sync: PhantomData,
        }
    }

    /// Attempts to push one element into the ring. Returns `Err(value)` if full.
    #[inline]
    pub fn try_push(&mut self, value: T) -> Result<(), T> {
        self.storage
            .try_push_raw(&mut self.cached_head, &mut self.cached_tail, value)
    }

    /// Copies as many elements as fit from `src` into the ring and returns the count written.
    #[inline]
    pub fn push_slice(&mut self, src: &[T]) -> usize
    where
        T: Copy,
    {
        self.storage
            .push_slice_raw(&mut self.cached_head, &mut self.cached_tail, src)
    }

    /// Refreshes the consumer index and returns the number of free slots.
    #[inline]
    pub fn available_slots(&mut self) -> usize {
        self.storage
            .available_slots_raw(&mut self.cached_head, self.cached_tail)
    }
}

impl<T, const CAP: usize> Drop for Producer<'_, T, CAP> {
    fn drop(&mut self) {
        self.storage.release_half();
    }
}

/// Consumer endpoint of a borrowed SPSC ring buffer.
pub struct Consumer<'a, T, const CAP: usize> {
    storage: &'a RingStorage<T, CAP>,
    cached_head: Index,
    cached_tail: Index,
    _not_sync: PhantomData<Cell<()>>,
}

impl<'a, T, const CAP: usize> Consumer<'a, T, CAP> {
    fn from_parts(storage: &'a RingStorage<T, CAP>, head: Index, tail: Index) -> Self {
        Self {
            storage,
            cached_head: head,
            cached_tail: tail,
            _not_sync: PhantomData,
        }
    }

    /// Attempts to pop the oldest element from the ring. Returns `None` if empty.
    #[inline]
    pub fn try_pop(&mut self) -> Option<T> {
        self.storage
            .try_pop_raw(&mut self.cached_head, &mut self.cached_tail)
    }

    /// Copies as many readable elements as fit into `dst` and returns the count read.
    #[inline]
    pub fn pop_slice(&mut self, dst: &mut [T]) -> usize
    where
        T: Copy,
    {
        self.storage
            .pop_slice_raw(&mut self.cached_head, &mut self.cached_tail, dst)
    }

    /// Refreshes the producer index and returns the number of queued elements.
    #[inline]
    pub fn readable_len(&mut self) -> usize {
        self.storage
            .readable_len_raw(self.cached_head, &mut self.cached_tail)
    }
}

impl<T, const CAP: usize> Drop for Consumer<'_, T, CAP> {
    fn drop(&mut self) {
        self.storage.release_half();
    }
}
