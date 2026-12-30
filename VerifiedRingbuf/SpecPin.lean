/-
  VerifiedRingbuf.SpecPin
  Frozen theorem statement pins checked by the Lean 4 kernel so that weakening any
  theorem statement (e.g., to `True` or adding an absurd hypothesis) fails compilation.
-/
import VerifiedRingbuf.Spsc
import VerifiedRingbuf.Gcra

namespace VerifiedRingbuf.SpecPin

open VerifiedRingbuf.Spsc
open VerifiedRingbuf.Gcra

theorem pin_spsc_producer_slot_disjoint :
    ∀ {k : Nat} {α : Type} (s : SpscState k α)
      (_hlen : (s.tail - s.head).toNat = s.ghostQ.length)
      (_hnotfull : (s.tail - s.head) < cap64 k)
      (i : Nat) (_hi : i < (s.tail - s.head).toNat),
      (s.tail &&& mask64 k) ≠ ((s.head + i.toUInt64) &&& mask64 k) :=
  @spsc_producer_slot_disjoint

theorem pin_spsc_producer_batch_disjoint :
    ∀ {k : Nat} {α : Type} (s : SpscState k α) (n : Nat)
      (_hfit : (s.tail - s.head).toNat + n ≤ 2 ^ k),
      (∀ j < n, ∀ i < (s.tail - s.head).toNat,
        ((s.tail + j.toUInt64) &&& mask64 k) ≠ ((s.head + i.toUInt64) &&& mask64 k)) ∧
      (∀ j1 j2, j1 < j2 → j2 < n →
        ((s.tail + j1.toUInt64) &&& mask64 k) ≠ ((s.tail + j2.toUInt64) &&& mask64 k)) :=
  @spsc_producer_batch_disjoint

theorem pin_spsc_producer_slot_disjoint_u32 :
    ∀ {k : Nat} (_hk : 1 ≤ k ∧ k ≤ 31)
      (head tail : UInt32) (_hnotfull : (tail - head) < cap32 k)
      (i : Nat) (_hi : i < (tail - head).toNat),
      (tail &&& mask32 k) ≠ ((head + i.toUInt32) &&& mask32 k) :=
  @spsc_producer_slot_disjoint_u32

theorem pin_spsc_fifo_refinement_from :
    ∀ {k : Nat} {α : Type} (_hk : 1 ≤ k ∧ k ≤ 31)
      (initIdx : UInt64) (ops : List (SpscOp α)),
      (runSpscFrom k initIdx ops).popped = (runListModel (1 <<< k) ops).popped :=
  @spsc_fifo_refinement_from

theorem pin_spsc_fifo_refinement :
    ∀ {k : Nat} {α : Type} (_hk : 1 ≤ k ∧ k ≤ 31) (ops : List (SpscOp α)),
      (runSpsc k ops).popped = (runListModel (1 <<< k) ops).popped :=
  @spsc_fifo_refinement

theorem pin_gcra_tat_monotone :
    ∀ (t tau tat now cost : UInt64), tat ≤ (gcraStep t tau tat now cost).2 :=
  @gcra_tat_monotone

theorem pin_gcra_overflow_safe :
    ∀ (t tau tat now cost : UInt64),
      (gcraStep t tau tat now cost).1 = true →
        max tat.toNat now.toNat + t.toNat * cost.toNat = (gcraStep t tau tat now cost).2.toNat ∧
        (gcraStep t tau tat now cost).2.toNat ≤ now.toNat + tau.toNat :=
  @gcra_overflow_safe

theorem pin_gcra_retry_after_zero_iff_allowed :
    ∀ (t tau tat now cost : UInt64),
      (gcraStep t tau tat now cost).1 = true ↔ gcraRetryAfter t tau tat now cost = 0 :=
  @gcra_retry_after_zero_iff_allowed

theorem pin_gcra_retry_after_admits :
    ∀ (t tau tat now cost : UInt64)
      (_hrej : (gcraStep t tau tat now cost).1 = false)
      (_hfinite : gcraRetryAfter t tau tat now cost ≠ UInt64.ofNat (UInt64.size - 1)),
      now.toNat + (gcraRetryAfter t tau tat now cost).toNat < UInt64.size ∧
      (gcraStep t tau tat (now + gcraRetryAfter t tau tat now cost) cost).1 = true :=
  @gcra_retry_after_admits

theorem pin_gcra_window_rate_bound_unordered :
    ∀ (t tau lo hi : UInt64) (_hle : lo ≤ hi)
      (events : List UInt64) (_hbounds : ∀ e ∈ events, lo ≤ e ∧ e ≤ hi),
      let accepted := countAccepted t tau events
      accepted ≥ 1 → accepted * t.toNat ≤ (hi - lo).toNat + tau.toNat :=
  @gcra_window_rate_bound_unordered

theorem pin_gcra_window_rate_bound_tight :
    ∀ (t tau : UInt64) (_ht : 0 < t.toNat) (events : List UInt64)
      (_hmono : Chain' (· ≤ ·) events),
      let accepted := countAccepted t tau events
      accepted ≥ 1 → accepted * t.toNat ≤ (events.getLast! - events.head!).toNat + tau.toNat :=
  @gcra_window_rate_bound_tight

theorem pin_gcra_window_rate_bound :
    ∀ (t tau : UInt64) (_ht : 0 < t.toNat) (events : List UInt64)
      (_hmono : Chain' (· ≤ ·) events),
      let accepted := countAccepted t tau events
      accepted ≥ 1 → (accepted - 1) * t.toNat ≤ (events.getLast! - events.head!).toNat + tau.toNat :=
  @gcra_window_rate_bound

end VerifiedRingbuf.SpecPin
