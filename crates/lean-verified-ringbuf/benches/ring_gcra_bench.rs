use std::num::NonZeroU64;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;

use criterion::{black_box, criterion_group, criterion_main, Criterion, Throughput};
use lean_verified_ringbuf::{gcra_decide_pure, AtomicGcra, GcraConfig, RingStorage};

fn bench_spsc_single_core(c: &mut Criterion) {
    let mut group = c.benchmark_group("spsc");
    group.throughput(Throughput::Elements(1));

    group.bench_function("try_push_pop_single_core", |b| {
        let mut storage = RingStorage::<u64, 1024>::new();
        let (mut tx, mut rx) = storage.split();
        let mut val = 0u64;
        b.iter(|| {
            val = val.wrapping_add(1);
            tx.try_push(black_box(val)).expect("ring has capacity");
            let out = rx.try_pop().expect("element present");
            black_box(out)
        });
    });

    group.throughput(Throughput::Elements(64));
    group.bench_function("push_pop_slice_64_single_core", |b| {
        let mut storage = RingStorage::<u64, 1024>::new();
        let (mut tx, mut rx) = storage.split();
        let src = [42u64; 64];
        let mut dst = [0u64; 64];
        b.iter(|| {
            let w = tx.push_slice(black_box(&src));
            let r = rx.pop_slice(black_box(&mut dst));
            black_box((w, r, dst[0]))
        });
    });

    group.finish();
}

fn bench_spsc_cross_core(c: &mut Criterion) {
    const BATCH: u64 = 16_384;
    let mut group = c.benchmark_group("spsc_cross_core");
    group.throughput(Throughput::Elements(BATCH));

    let mut storage = RingStorage::<u64, 4096>::new();
    let (mut tx, mut rx) = storage.split();
    let stop = AtomicBool::new(false);

    thread::scope(|scope| {
        let stop_rx = &stop;
        scope.spawn(move || {
            let mut acc = 0u64;
            while !stop_rx.load(Ordering::Relaxed) {
                if let Some(v) = rx.try_pop() {
                    acc = acc.wrapping_add(v);
                } else {
                    core::hint::spin_loop();
                }
            }
            while let Some(v) = rx.try_pop() {
                acc = acc.wrapping_add(v);
            }
            black_box(acc);
        });

        group.bench_function("stream_16384_u64_two_threads", |b| {
            b.iter(|| {
                for i in 0..BATCH {
                    while tx.try_push(black_box(i)).is_err() {
                        core::hint::spin_loop();
                    }
                }
                while tx.available_slots() < 4096 {
                    core::hint::spin_loop();
                }
            });
        });

        stop.store(true, Ordering::Release);
    });

    group.finish();
}

fn bench_gcra(c: &mut Criterion) {
    let mut group = c.benchmark_group("gcra");
    group.throughput(Throughput::Elements(1));

    let cfg = GcraConfig::from_burst(
        NonZeroU64::new(100).unwrap(),
        NonZeroU64::new(1_000_000).unwrap(),
    );
    let cost = NonZeroU64::new(1).unwrap();

    group.bench_function("gcra_decide_pure", |b| {
        let mut tat = 0u64;
        let mut now = 1_000u64;
        b.iter(|| {
            now = now.wrapping_add(100);
            let d = gcra_decide_pure(black_box(cfg), black_box(tat), black_box(now), cost);
            tat = d.tat_ns;
            black_box(d)
        });
    });

    group.bench_function("atomic_gcra_check_and_update", |b| {
        let limiter = AtomicGcra::new(cfg);
        let mut now = 1_000u64;
        b.iter(|| {
            now = now.wrapping_add(100);
            black_box(limiter.check_and_update(black_box(now), cost))
        });
    });

    group.finish();
}

criterion_group!(
    benches,
    bench_spsc_single_core,
    bench_spsc_cross_core,
    bench_gcra
);
criterion_main!(benches);
