//! Formally verified `#![no_std]` lock-free SPSC ring buffer and GCRA rate limiter
//! paired 1:1 with Lean 4 kernel proofs (`VerifiedRingbuf/*.lean`).
//!
//! # Negative Concurrency Trait Bounds (compile-fail verified)
//!
//! `Producer` and `Consumer` are `!Sync` (single-producer, single-consumer):
//!
//! ```compile_fail
//! use lean_verified_ringbuf::Producer;
//! fn assert_sync<T: Sync>() {}
//! assert_sync::<Producer<'static, u64, 4>>();
//! ```
//!
//! ```compile_fail
//! use lean_verified_ringbuf::Consumer;
//! fn assert_sync<T: Sync>() {}
//! assert_sync::<Consumer<'static, u64, 4>>();
//! ```
//!
//! `RingStorage<T, CAP>` requires `T: Send` to be `Sync`:
//!
//! ```compile_fail
//! use std::rc::Rc;
//! use lean_verified_ringbuf::RingStorage;
//! fn assert_sync<T: Sync>() {}
//! assert_sync::<RingStorage<Rc<()>, 4>>();
//! ```
//!
//! ```compile_fail
//! use std::rc::Rc;
//! use lean_verified_ringbuf::Producer;
//! fn assert_send<T: Send>() {}
//! assert_send::<Producer<'static, Rc<()>, 4>>();
//! ```
#![no_std]
#![warn(missing_docs)]

#[cfg(all(feature = "alloc", not(loom)))]
extern crate alloc;

#[forbid(unsafe_code)]
mod gcra;
mod spsc;
mod sync;

#[cfg(any(feature = "alloc", loom))]
mod owned;

#[cfg(any(loom, target_has_atomic = "64"))]
pub use gcra::AtomicGcra;
pub use gcra::{gcra_decide_pure, GcraConfig, GcraDecision};
pub use spsc::{split_static, CachePadded, Consumer, Producer, RingStorage};

#[cfg(any(feature = "alloc", loom))]
pub use owned::{new_spsc, new_spsc_with_initial_index, OwnedConsumer, OwnedProducer};
