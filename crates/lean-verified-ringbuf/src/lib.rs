//! Formally verified `#![no_std]` lock-free SPSC ring buffer and GCRA rate limiter
//! paired 1:1 with Lean 4 kernel proofs (`VerifiedRingbuf/*.lean`).
//!
//! # Negative Concurrency Trait Bounds (compile-fail verified)
//!
//! `Producer` and `Consumer` are `!Sync` (single-producer, single-consumer):
//!
//! ```compile_fail,E0277
//! use lean_verified_ringbuf::Producer;
//! fn assert_sync<T: Sync>() {}
//! assert_sync::<Producer<'static, u64, 4>>();
//! ```
//!
//! ```compile_fail,E0277
//! use lean_verified_ringbuf::Consumer;
//! fn assert_sync<T: Sync>() {}
//! assert_sync::<Consumer<'static, u64, 4>>();
//! ```
//!
//! `RingStorage<T, CAP>` requires `T: Send` to be `Sync`:
//!
//! ```compile_fail,E0277
//! use std::rc::Rc;
//! use lean_verified_ringbuf::RingStorage;
//! fn assert_sync<T: Sync>() {}
//! assert_sync::<RingStorage<Rc<()>, 4>>();
//! ```
//!
//! ```compile_fail,E0277
//! use std::rc::Rc;
//! use lean_verified_ringbuf::Producer;
//! fn assert_send<T: Send>() {}
//! assert_send::<Producer<'static, Rc<()>, 4>>();
//! ```
//!
//! `ReadGrant` and `WriteGrant` are strictly `!Sync` for all `T` (including `!Sync` interior-mutable
//! element types such as `Cell<u64>`) and `Send` iff `T: Send`:
//!
//! ```compile_fail,E0277
//! use core::cell::Cell;
//! use lean_verified_ringbuf::ReadGrant;
//! fn assert_sync<T: Sync>() {}
//! assert_sync::<ReadGrant<'static, Cell<u64>, 4>>();
//! ```
//!
//! ```compile_fail,E0277
//! use lean_verified_ringbuf::ReadGrant;
//! fn assert_sync<T: Sync>() {}
//! assert_sync::<ReadGrant<'static, u64, 4>>();
//! ```
//!
//! ```compile_fail,E0277
//! use lean_verified_ringbuf::WriteGrant;
//! fn assert_sync<T: Sync>() {}
//! assert_sync::<WriteGrant<'static, u64, 4>>();
//! ```
//!
//! ```compile_fail,E0277
//! use std::rc::Rc;
//! use lean_verified_ringbuf::ReadGrant;
//! fn assert_send<T: Send>() {}
//! assert_send::<ReadGrant<'static, Rc<()>, 4>>();
//! ```
//!
//! Grants hold an exclusive `&mut` borrow of their endpoint, preventing overlapping mutations:
//!
//! ```compile_fail,E0499
//! use lean_verified_ringbuf::RingStorage;
//! let mut ring = RingStorage::<u64, 4>::new();
//! let (mut tx, _rx) = ring.split();
//! let grant = tx.write_grant(2);
//! let _ = tx.try_push(1);
//! drop(grant);
//! ```
//!
//! ```compile_fail,E0499
//! use lean_verified_ringbuf::RingStorage;
//! let mut ring = RingStorage::<u64, 4>::new();
//! let (mut tx, mut rx) = ring.split();
//! let _ = tx.try_push(1);
//! let grant = rx.read_grant(1);
//! let _ = rx.try_pop();
//! drop(grant);
//! ```
//!
//! Explicitly 32-bit-indexed handles (`ProducerU32`, `ConsumerU32`, `ReadGrantU32`,
//! `RingStorageU32`) enforce the identical `!Sync` / `T: Send` bounds:
//!
//! ```compile_fail,E0277
//! use lean_verified_ringbuf::ProducerU32;
//! fn assert_sync<T: Sync>() {}
//! assert_sync::<ProducerU32<'static, u64, 4>>();
//! ```
//!
//! ```compile_fail,E0277
//! use lean_verified_ringbuf::ConsumerU32;
//! fn assert_sync<T: Sync>() {}
//! assert_sync::<ConsumerU32<'static, u64, 4>>();
//! ```
//!
//! ```compile_fail,E0277
//! use core::cell::Cell;
//! use lean_verified_ringbuf::ReadGrantU32;
//! fn assert_sync<T: Sync>() {}
//! assert_sync::<ReadGrantU32<'static, Cell<u64>, 4>>();
//! ```
//!
//! ```compile_fail,E0277
//! use std::rc::Rc;
//! use lean_verified_ringbuf::RingStorageU32;
//! fn assert_sync<T: Sync>() {}
//! assert_sync::<RingStorageU32<Rc<()>, 4>>();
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
pub use gcra::{gcra_decide_pure, gcra_remaining_cells_pure, GcraConfig, GcraDecision};
pub use spsc::{
    split_static, split_static_u32, CachePadded, Consumer, ConsumerCore, ConsumerMetrics,
    ConsumerU32, Producer, ProducerCore, ProducerMetrics, ProducerU32, RingStorage,
    RingStorageCore, RingStorageU32,
};
#[cfg(not(loom))]
pub use spsc::{ReadGrant, ReadGrantCore, ReadGrantU32, WriteGrant, WriteGrantCore, WriteGrantU32};
pub use sync::{NativeIndex, RingIndex};

#[cfg(any(feature = "alloc", loom))]
pub use owned::{
    new_spsc, new_spsc_u32, new_spsc_u32_with_initial_index, new_spsc_with_initial_index,
    OwnedConsumer, OwnedConsumerCore, OwnedConsumerU32, OwnedProducer, OwnedProducerCore,
    OwnedProducerU32,
};
