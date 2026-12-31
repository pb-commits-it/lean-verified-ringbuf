//! Internal synchronization primitives abstracting native 64-bit atomics,
//! native 32-bit lock-free atomics (for embedded targets such as `thumbv7em-none-eabihf`
//! and 32-bit `wasm32-unknown-unknown`), and `loom` model checking.

use core::mem::MaybeUninit;

#[cfg(not(loom))]
pub(crate) use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU8, Ordering};

#[cfg(all(not(loom), target_has_atomic = "64"))]
pub(crate) type AtomicU64 = core::sync::atomic::AtomicU64;

#[cfg(all(feature = "alloc", not(loom)))]
pub(crate) use alloc::sync::Arc;

#[cfg(loom)]
pub(crate) use loom::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicU8, Ordering};

#[cfg(loom)]
pub(crate) use loom::sync::Arc;

/// Native lock-free SPSC index width: `u64` on 64-bit atomic targets, `u32` on 32-bit targets.
#[cfg(any(loom, target_has_atomic = "64"))]
pub type NativeIndex = u64;

/// Native lock-free 32-bit SPSC index on targets without 64-bit atomics (ISR-safe, 0 spinlocks).
#[cfg(all(not(loom), not(target_has_atomic = "64")))]
pub type NativeIndex = u32;

mod sealed {
    pub trait Sealed {}
    impl Sealed for u32 {}
    #[cfg(any(loom, target_has_atomic = "64"))]
    impl Sealed for u64 {}
}

/// Sealed trait parameterizing [`crate::RingStorageCore`] over fixed-width wrapping atomic
/// indices (`u32` universally, plus `u64` on targets with native 64-bit atomics).
pub trait RingIndex: Copy + Eq + sealed::Sealed {
    /// Underlying lock-free atomic type for this index width.
    #[doc(hidden)]
    type Atomic;

    #[doc(hidden)]
    fn new_atomic(val: Self) -> Self::Atomic;

    #[doc(hidden)]
    fn load(atomic: &Self::Atomic, order: Ordering) -> Self;

    #[doc(hidden)]
    fn store(atomic: &Self::Atomic, val: Self, order: Ordering);

    #[doc(hidden)]
    fn from_u64(val: u64) -> Self;

    #[doc(hidden)]
    fn wrapping_add_usize(self, rhs: usize) -> Self;

    #[doc(hidden)]
    fn wrapping_sub_usize(self, rhs: Self) -> usize;

    #[doc(hidden)]
    fn slot_index(self, cap_mask: usize) -> usize;

    #[doc(hidden)]
    fn as_usize(self) -> usize;
}

impl RingIndex for u32 {
    type Atomic = AtomicU32;

    #[inline(always)]
    fn new_atomic(val: Self) -> Self::Atomic {
        AtomicU32::new(val)
    }

    #[inline(always)]
    fn load(atomic: &Self::Atomic, order: Ordering) -> Self {
        atomic.load(order)
    }

    #[inline(always)]
    fn store(atomic: &Self::Atomic, val: Self, order: Ordering) {
        atomic.store(val, order)
    }

    #[inline(always)]
    fn from_u64(val: u64) -> Self {
        val as u32
    }

    #[inline(always)]
    fn wrapping_add_usize(self, rhs: usize) -> Self {
        self.wrapping_add(rhs as u32)
    }

    #[inline(always)]
    fn wrapping_sub_usize(self, rhs: Self) -> usize {
        self.wrapping_sub(rhs) as usize
    }

    #[inline(always)]
    fn slot_index(self, cap_mask: usize) -> usize {
        (self as usize) & cap_mask
    }

    #[inline(always)]
    fn as_usize(self) -> usize {
        self as usize
    }
}

#[cfg(any(loom, target_has_atomic = "64"))]
impl RingIndex for u64 {
    type Atomic = AtomicU64;

    #[inline(always)]
    fn new_atomic(val: Self) -> Self::Atomic {
        AtomicU64::new(val)
    }

    #[inline(always)]
    fn load(atomic: &Self::Atomic, order: Ordering) -> Self {
        atomic.load(order)
    }

    #[inline(always)]
    fn store(atomic: &Self::Atomic, val: Self, order: Ordering) {
        atomic.store(val, order)
    }

    #[inline(always)]
    fn from_u64(val: u64) -> Self {
        val
    }

    #[inline(always)]
    fn wrapping_add_usize(self, rhs: usize) -> Self {
        self.wrapping_add(rhs as u64)
    }

    #[inline(always)]
    fn wrapping_sub_usize(self, rhs: Self) -> usize {
        self.wrapping_sub(rhs) as usize
    }

    #[inline(always)]
    fn slot_index(self, cap_mask: usize) -> usize {
        (self as usize) & cap_mask
    }

    #[inline(always)]
    fn as_usize(self) -> usize {
        self as usize
    }
}

/// Array-level `UnsafeCell` storage providing shared read-write provenance across all `CAP`
/// slots for two-segment contiguous bulk copy and zero-copy slice grants.
#[cfg(not(loom))]
#[repr(transparent)]
pub(crate) struct SlotArray<T, const CAP: usize>(core::cell::UnsafeCell<[MaybeUninit<T>; CAP]>);

#[cfg(not(loom))]
impl<T, const CAP: usize> SlotArray<T, CAP> {
    pub(crate) const fn new_uninit() -> Self {
        Self(core::cell::UnsafeCell::new(
            [const { MaybeUninit::uninit() }; CAP],
        ))
    }

    #[inline(always)]
    pub(crate) fn as_mut_ptr(&self) -> *mut MaybeUninit<T> {
        self.0.get().cast::<MaybeUninit<T>>()
    }

    #[inline(always)]
    pub(crate) fn as_ptr(&self) -> *const MaybeUninit<T> {
        self.0.get().cast::<MaybeUninit<T>>() as *const MaybeUninit<T>
    }

    #[inline(always)]
    pub(crate) fn with_slot_mut<R>(
        &self,
        idx: usize,
        f: impl FnOnce(*mut MaybeUninit<T>) -> R,
    ) -> R {
        debug_assert!(idx < CAP);
        // SAFETY: Caller proves `idx < CAP` via power-of-two bitmasking; `as_mut_ptr()`
        // derives from the array-level `UnsafeCell`, giving valid provenance for all `CAP` slots.
        f(unsafe { self.as_mut_ptr().add(idx) })
    }

    #[inline(always)]
    pub(crate) fn with_slot<R>(&self, idx: usize, f: impl FnOnce(*const MaybeUninit<T>) -> R) -> R {
        debug_assert!(idx < CAP);
        // SAFETY: Caller proves `idx < CAP` via power-of-two bitmasking.
        f(unsafe { self.as_ptr().add(idx) })
    }
}

/// Per-slot `loom::cell::UnsafeCell` array preserving exhaustive causal race detection under `loom`.
#[cfg(loom)]
pub(crate) struct SlotArray<T, const CAP: usize>([loom::cell::UnsafeCell<MaybeUninit<T>>; CAP]);

#[cfg(loom)]
impl<T, const CAP: usize> SlotArray<T, CAP> {
    pub(crate) fn new_uninit() -> Self {
        Self(core::array::from_fn(|_| {
            loom::cell::UnsafeCell::new(MaybeUninit::uninit())
        }))
    }

    #[inline(always)]
    pub(crate) fn with_slot_mut<R>(
        &self,
        idx: usize,
        f: impl FnOnce(*mut MaybeUninit<T>) -> R,
    ) -> R {
        self.0[idx].with_mut(f)
    }

    #[inline(always)]
    pub(crate) fn with_slot<R>(&self, idx: usize, f: impl FnOnce(*const MaybeUninit<T>) -> R) -> R {
        self.0[idx].with(f)
    }
}
