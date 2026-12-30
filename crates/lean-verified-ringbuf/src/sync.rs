//! Internal synchronization primitives abstracting native 64-bit atomics,
//! native 32-bit lock-free atomics (for embedded targets such as `thumbv7em-none-eabihf`),
//! and `loom` model checking.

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

/// Wrapper around `UnsafeCell<T>` providing closure-scoped pointer access.
/// Under `cfg(loom)`, delegates to `loom::cell::UnsafeCell` for causal data-race tracking.
#[cfg(not(loom))]
#[repr(transparent)]
pub(crate) struct SlotCell<T>(core::cell::UnsafeCell<T>);

#[cfg(not(loom))]
impl<T> SlotCell<T> {
    pub(crate) const fn new(value: T) -> Self {
        Self(core::cell::UnsafeCell::new(value))
    }

    #[inline(always)]
    pub(crate) fn with_mut_ptr<R>(&self, f: impl FnOnce(*mut T) -> R) -> R {
        f(self.0.get())
    }

    #[inline(always)]
    pub(crate) fn with_ptr<R>(&self, f: impl FnOnce(*const T) -> R) -> R {
        f(self.0.get() as *const T)
    }
}

#[cfg(loom)]
pub(crate) struct SlotCell<T>(loom::cell::UnsafeCell<T>);

#[cfg(loom)]
impl<T> SlotCell<T> {
    pub(crate) fn new(value: T) -> Self {
        Self(loom::cell::UnsafeCell::new(value))
    }

    #[inline(always)]
    pub(crate) fn with_mut_ptr<R>(&self, f: impl FnOnce(*mut T) -> R) -> R {
        self.0.with_mut(f)
    }

    #[inline(always)]
    pub(crate) fn with_ptr<R>(&self, f: impl FnOnce(*const T) -> R) -> R {
        self.0.with(f)
    }
}
