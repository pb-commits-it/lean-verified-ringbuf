//! Internal synchronization primitives abstracting native 64-bit atomics,
//! native 32-bit lock-free atomics (for embedded targets such as `thumbv7em-none-eabihf`),
//! and `loom` model checking.

use core::mem::MaybeUninit;

#[cfg(not(loom))]
pub(crate) use core::sync::atomic::{AtomicBool, AtomicU8, Ordering};

/// Native lock-free SPSC index type: `u64` on 64-bit atomic targets, `u32` on 32-bit targets.
#[cfg(any(loom, target_has_atomic = "64"))]
pub(crate) type Index = u64;

#[cfg(all(not(loom), target_has_atomic = "64"))]
pub(crate) type AtomicU64 = core::sync::atomic::AtomicU64;

#[cfg(all(not(loom), target_has_atomic = "64"))]
pub(crate) type AtomicIndex = AtomicU64;

/// Native lock-free 32-bit SPSC index on targets without 64-bit atomics (ISR-safe, 0 spinlocks).
#[cfg(all(not(loom), not(target_has_atomic = "64")))]
pub(crate) type Index = u32;

#[cfg(all(not(loom), not(target_has_atomic = "64")))]
pub(crate) type AtomicIndex = core::sync::atomic::AtomicU32;

#[cfg(all(feature = "alloc", not(loom)))]
pub(crate) use alloc::sync::Arc;

#[cfg(loom)]
pub(crate) use loom::sync::atomic::{AtomicBool, AtomicU64, AtomicU8, Ordering};

#[cfg(loom)]
pub(crate) type AtomicIndex = AtomicU64;

#[cfg(loom)]
pub(crate) use loom::sync::Arc;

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
