/-
  VerifiedRingbuf.SpecPin
  Frozen theorem statement pins checked by the Lean 4 kernel so that weakening any
  theorem statement (e.g., to `True` or adding an absurd hypothesis) fails compilation.
-/
import VerifiedRingbuf.Spsc
import VerifiedRingbuf.IndexEpoch
import VerifiedRingbuf.Gcra

namespace VerifiedRingbuf.SpecPin

open VerifiedRingbuf.Spsc
open VerifiedRingbuf.IndexEpoch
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

theorem pin_spsc_two_segment_bounds :
    ∀ {k : Nat} (_hk : 1 ≤ k ∧ k ≤ 31) (idx : UInt64) (n : Nat) (_hn : n ≤ 2 ^ k),
      let (start, seg1, seg2) := twoSegSplit k idx n
      start < 2 ^ k ∧
      start + seg1 ≤ 2 ^ k ∧
      seg2 ≤ start ∧
      seg1 + seg2 = n :=
  @spsc_two_segment_bounds

theorem pin_spsc_two_segment_index_bijection :
    ∀ {k : Nat} (_hk : 1 ≤ k ∧ k ≤ 31) (idx : UInt64) (n : Nat) (_hn : n ≤ 2 ^ k),
      let (start, seg1, seg2) := twoSegSplit k idx n
      (∀ j < seg1, ((idx + j.toUInt64) &&& mask64 k).toNat = start + j) ∧
      (∀ j < seg2, ((idx + (seg1 + j).toUInt64) &&& mask64 k).toNat = j) :=
  @spsc_two_segment_index_bijection

theorem pin_spsc_two_segment_disjoint_from_live :
    ∀ {k : Nat} {α : Type} (s : SpscState k α) (w r : Nat)
      (_hw : (s.tail - s.head).toNat + w ≤ 2 ^ k)
      (_hr : r ≤ (s.tail - s.head).toNat),
      let (wStart, w1, w2) := twoSegSplit k s.tail w
      let (rStart, r1, r2) := twoSegSplit k s.head r
      (∀ j1 < w1, ∀ j2 < w2, wStart + j1 ≠ j2) ∧
      (∀ i1 < r1, ∀ i2 < r2, rStart + i1 ≠ i2) ∧
      (∀ j < w1, ∀ i < r1, wStart + j ≠ rStart + i) ∧
      (∀ j < w1, ∀ i < r2, wStart + j ≠ i) ∧
      (∀ j < w2, ∀ i < r1, j ≠ rStart + i) ∧
      (∀ j < w2, ∀ i < r2, j ≠ i) :=
  @spsc_two_segment_disjoint_from_live

theorem pin_spsc_two_segment_push_pop_equiv :
    ∀ {k : Nat} {α : Type} (_hk : 1 ≤ k ∧ k ≤ 31)
      (r : SpscRing k α) (_hle : (r.tail - r.head).toNat ≤ 2 ^ k)
      (vals : List α) (count : Nat),
      stepPushTwoSeg r vals = stepSpsc r (.pushSlice vals) ∧
      stepPopTwoSeg r count = stepSpsc r (.popSlice count) :=
  @spsc_two_segment_push_pop_equiv

theorem pin_spsc_ext_conservative_projection :
    ∀ {k : Nat} {α : Type} (_hk : 1 ≤ k ∧ k ≤ 31)
      (initIdx : UInt64) (ops : List (SpscOp α)),
      (runSpscExtFrom k initIdx (ops.map SpscExtOp.base)).core = runSpscFrom k initIdx ops ∧
      (runExtListModel (1 <<< k) (ops.map SpscExtOp.base)).core = runListModel (1 <<< k) ops :=
  @spsc_ext_conservative_projection

theorem pin_spsc_peek_preserves_ring_and_matches_prefix :
    ∀ {k : Nat} {α : Type} (_hk : 1 ≤ k ∧ k ≤ 31)
      (initIdx : UInt64) (prefixOps : List (SpscExtOp α)) (count : Nat),
      let r := runSpscExtFrom k initIdx prefixOps
      let m := runExtListModel (1 <<< k) prefixOps
      (stepSpscExt r .peek).core = r.core ∧
      (stepSpscExt r .peek).peeked = r.peeked ++ [m.core.queue.head?] ∧
      (stepSpscExt r (.peekSlice count)).core = r.core ∧
      (stepSpscExt r (.peekSlice count)).peeked = r.peeked ++ (m.core.queue.take count).map some :=
  @spsc_peek_preserves_ring_and_matches_prefix

theorem pin_spsc_discard_refines_drop :
    ∀ {k : Nat} {α : Type} (_hk : 1 ≤ k ∧ k ≤ 31)
      (initIdx : UInt64) (prefixOps : List (SpscExtOp α)) (count : Nat),
      let r := runSpscExtFrom k initIdx prefixOps
      let m := runExtListModel (1 <<< k) prefixOps
      let r' := stepSpscExt r (.discard count)
      let m' := stepExtList m (.discard count)
      let n := min count (r.core.tail - r.core.head).toNat
      r'.core.head = r.core.head + n.toUInt64 ∧
      r'.core.tail = r.core.tail ∧
      r'.discardedTotal = r.discardedTotal + n ∧
      ExtRingRefines r' m' :=
  @spsc_discard_refines_drop

theorem pin_spsc_consumer_watermark_lower_bound :
    ∀ {k : Nat} {α : Type} (_hk : 1 ≤ k ∧ k ≤ 31)
      (initIdx : UInt64) (ops : List (SpscExtOp α)) (tSnap : UInt64)
      (_hcausal : (tSnap - (runSpscExtFrom k initIdx ops).core.head).toNat ≤
        ((runSpscExtFrom k initIdx ops).core.tail - (runSpscExtFrom k initIdx ops).core.head).toNat),
      let r := runSpscExtFrom k initIdx ops
      r.consHwm ≤ r.trueHwm ∧
      max r.consHwm (tSnap - r.core.head).toNat ≤ r.trueHwm ∧
      r.trueHwm ≤ 2 ^ k :=
  @spsc_consumer_watermark_lower_bound

theorem pin_spsc_producer_refreshed_watermark_sound :
    ∀ {k : Nat} {α : Type} (_hk : 1 ≤ k ∧ k ≤ 31)
      (initIdx : UInt64) (ops : List (SpscExtOp α)) (hSnap : UInt64)
      (_hcausal : ((runSpscExtFrom k initIdx ops).core.head - hSnap).toNat +
        ((runSpscExtFrom k initIdx ops).core.tail - (runSpscExtFrom k initIdx ops).core.head).toNat =
        ((runSpscExtFrom k initIdx ops).core.tail - hSnap).toNat)
      (_hcapBound : ((runSpscExtFrom k initIdx ops).core.tail - hSnap).toNat ≤ 2 ^ k),
      let r := runSpscExtFrom k initIdx ops
      let trueLen := (r.core.tail - r.core.head).toNat
      let sampledOcc := (r.core.tail - hSnap).toNat
      trueLen ≤ sampledOcc ∧
      sampledOcc ≤ 2 ^ k ∧
      max r.prodHwm sampledOcc ≤ 2 ^ k ∧
      r.prodHwm ≤ 2 ^ k :=
  @spsc_producer_refreshed_watermark_sound

theorem pin_spsc_watermark_epoch_monotone :
    ∀ {k : Nat} {α : Type} (_hk : 1 ≤ k ∧ k ≤ 31)
      (initIdx : UInt64) (prefixOps epochOps : List (SpscExtOp α)),
      let r0 := runSpscExtFrom k initIdx prefixOps
      let r1 := runSpscExtFrom k initIdx (prefixOps ++ epochOps)
      ((∀ op ∈ epochOps, op ≠ .resetProdWatermark) → r0.prodHwm ≤ r1.prodHwm ∧ r1.prodHwm ≤ 2 ^ k) ∧
      ((∀ op ∈ epochOps, op ≠ .resetConsWatermark) → r0.consHwm ≤ r1.consHwm ∧ r1.consHwm ≤ 2 ^ k) ∧
      (stepSpscExt r0 .resetProdWatermark).prodHwm = 0 ∧
      (stepSpscExt r0 .resetConsWatermark).consHwm = 0 :=
  @spsc_watermark_epoch_monotone

theorem pin_spsc_telemetry_conservation :
    ∀ {k : Nat} {α : Type} (_hk : 1 ≤ k ∧ k ≤ 31)
      (initIdx : UInt64) (ops : List (SpscExtOp α)),
      let r := runSpscExtFrom k initIdx ops
      r.pushedTotal = r.poppedTotal + r.discardedTotal + (r.core.tail - r.core.head).toNat :=
  @spsc_telemetry_conservation

theorem pin_spsc_ext_observation_refinement_from :
    ∀ {k : Nat} {α : Type} (_hk : 1 ≤ k ∧ k ≤ 31)
      (initIdx : UInt64) (ops : List (SpscExtOp α)),
      let r := runSpscExtFrom k initIdx ops
      let m := runExtListModel (1 <<< k) ops
      r.core.popped = m.core.popped ∧
      r.peeked = m.peeked ∧
      r.trueHwm = m.trueHwm ∧
      r.pushedTotal = m.pushedTotal ∧
      r.poppedTotal = m.poppedTotal ∧
      r.discardedTotal = m.discardedTotal ∧
      r.consHwm ≤ r.trueHwm ∧
      r.trueHwm ≤ 2 ^ k ∧
      r.prodHwm ≤ 2 ^ k :=
  @spsc_ext_observation_refinement_from

theorem pin_bitvec_epoch_sub_exact :
    ∀ {w k : Nat} (_hk : 1 ≤ k ∧ k ≤ w - 1) (H T : Nat)
      (_hle : H ≤ T) (_hcap : T - H ≤ 2 ^ k),
      (BitVec.ofNat w T - BitVec.ofNat w H).toNat = T - H :=
  @bitvec_epoch_sub_exact

theorem pin_bitvec_epoch_mask_invariant :
    ∀ {w k : Nat} (_hk : 1 ≤ k ∧ k ≤ w - 1) (N : Nat),
      (BitVec.ofNat w N &&& BitVec.ofNat w (2 ^ k - 1)).toNat = N % 2 ^ k :=
  @bitvec_epoch_mask_invariant

theorem pin_bitvec_epoch_capacity_tightness :
    ∀ (w : Nat) (H : Nat),
      BitVec.ofNat w (H + 2 ^ w) - BitVec.ofNat w H = 0#w :=
  @bitvec_epoch_capacity_tightness

theorem pin_spsc_u32_batch_and_two_segment_disjoint :
    ∀ {k : Nat} (_hk : 1 ≤ k ∧ k ≤ 31)
      (head tail : UInt32) (w r : Nat)
      (_hw : (tail - head).toNat + w ≤ 2 ^ k) (_hr : r ≤ (tail - head).toNat),
      let (wStart, w1, w2) := twoSegSplit32 k tail w
      let (rStart, r1, r2) := twoSegSplit32 k head r
      (∀ j < w, ∀ i < (tail - head).toNat,
        ((tail + j.toUInt32) &&& mask32 k) ≠ ((head + i.toUInt32) &&& mask32 k)) ∧
      (∀ j1 j2, j1 < j2 → j2 < w →
        ((tail + j1.toUInt32) &&& mask32 k) ≠ ((tail + j2.toUInt32) &&& mask32 k)) ∧
      (∀ j1 < w1, ∀ j2 < w2, wStart + j1 ≠ j2) ∧
      (∀ i1 < r1, ∀ i2 < r2, rStart + i1 ≠ i2) ∧
      (∀ j < w1, ∀ i < r1, wStart + j ≠ rStart + i) ∧
      (∀ j < w1, ∀ i < r2, wStart + j ≠ i) ∧
      (∀ j < w2, ∀ i < r1, j ≠ rStart + i) ∧
      (∀ j < w2, ∀ i < r2, j ≠ i) :=
  @spsc_u32_batch_and_two_segment_disjoint

theorem pin_spsc_u32_fifo_refinement_from :
    ∀ {k : Nat} {α : Type} (_hk : 1 ≤ k ∧ k ≤ 31)
      (initIdx : UInt32) (ops : List (SpscExtOp α)),
      let r := runSpscExt32From k initIdx ops
      let m := runExtListModel (1 <<< k) ops
      r.core.popped = m.core.popped ∧
      r.peeked = m.peeked ∧
      r.trueHwm = m.trueHwm ∧
      r.pushedTotal = m.pushedTotal ∧
      r.poppedTotal = m.poppedTotal ∧
      r.discardedTotal = m.discardedTotal ∧
      r.pushedTotal = r.poppedTotal + r.discardedTotal + (r.core.tail - r.core.head).toNat ∧
      r.consHwm ≤ r.trueHwm ∧
      r.trueHwm ≤ 2 ^ k ∧
      r.prodHwm ≤ 2 ^ k :=
  @spsc_u32_fifo_refinement_from

theorem pin_spsc_u64_to_u32_projection_equiv :
    ∀ {k : Nat} {α : Type} (_hk : 1 ≤ k ∧ k ≤ 31)
      (initIdx : UInt64) (ops : List (SpscExtOp α)),
      projExtRing (runSpscExtFrom k initIdx ops) = runSpscExt32From k initIdx.toUInt32 ops :=
  @spsc_u64_to_u32_projection_equiv

theorem pin_gcra_weighted_window_rate_bound_unordered :
    ∀ (t tau lo hi : UInt64) (_hle : lo ≤ hi)
      (events : List (UInt64 × UInt64))
      (_hbounds : ∀ ev ∈ events, lo ≤ ev.1 ∧ ev.1 ≤ hi),
      countWeightedAccepted t tau events * t.toNat ≤ (hi - lo).toNat + tau.toNat :=
  @gcra_weighted_window_rate_bound_unordered

theorem pin_gcra_remaining_cells_exact :
    ∀ (t tau tat now cost : UInt64)
      (_ht : 0 < t.toNat) (_hcost : 0 < cost.toNat),
      (gcraStep t tau tat now cost).1 = true ↔ cost ≤ gcraRemainingCells t tau tat now :=
  @gcra_remaining_cells_exact

end VerifiedRingbuf.SpecPin
