/-
  VerifiedRingbuf.IndexEpoch
  Parametric `BitVec w` epoch wrap-around exactness, capacity-tightness (`k ≤ w - 1`),
  32-bit `UInt32` batch/two-segment non-aliasing, `UInt64 -> UInt32` projection commutation,
  and 32-bit extended FIFO refinement (`1 ≤ k ≤ 31`).
  Uses only `omega` / `bv_omega` (never `bv_decide`, so zero `Lean.ofReduceBool`).
-/
import VerifiedRingbuf.BitVecLemmas
import VerifiedRingbuf.Spsc

namespace VerifiedRingbuf.IndexEpoch

open VerifiedRingbuf.BitVecLemmas
open VerifiedRingbuf.Spsc

private theorem two_pow_lt_two_pow {a b : Nat} (hab : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
  have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
  rw [Nat.pow_succ] at h1
  omega

/-- Parametric `BitVec w` modular difference equals exact unbounded `T - H` across arbitrarily
    many `2^w` epoch wraps whenever `H ≤ T` and `T - H ≤ 2^k` with `1 ≤ k ≤ w - 1`. -/
theorem bitvec_epoch_sub_exact {w k : Nat} (hk : 1 ≤ k ∧ k ≤ w - 1) (H T : Nat)
    (hle : H ≤ T) (hcap : T - H ≤ 2 ^ k) :
    (BitVec.ofNat w T - BitVec.ofNat w H).toNat = T - H := by
  have hk_lt_w : k < w := by omega
  have h2k_lt_2w : 2 ^ k < 2 ^ w := two_pow_lt_two_pow hk_lt_w
  have hd_lt : T - H < 2 ^ w := Nat.lt_of_le_of_lt hcap h2k_lt_2w
  have hT : T = H + (T - H) := (Nat.add_sub_of_le hle).symm
  have hsub : BitVec.ofNat w T - BitVec.ofNat w H = BitVec.ofNat w (T - H) := by
    have h1 : BitVec.ofNat w T = BitVec.ofNat w (T - H) + BitVec.ofNat w H := by
      conv => lhs; rw [hT]
      rw [BitVec.ofNat_add, BitVec.add_comm]
    rw [h1]
    exact BitVec.add_sub_cancel _ _
  rw [hsub, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hd_lt

/-- Parametric `BitVec w` slot masking `(BitVec.ofNat w N) &&& (2^k - 1)` equals `N % 2^k`
    across arbitrarily many `2^w` epoch wraps whenever `1 ≤ k ≤ w - 1`. -/
theorem bitvec_epoch_mask_invariant {w k : Nat} (hk : 1 ≤ k ∧ k ≤ w - 1) (N : Nat) :
    (BitVec.ofNat w N &&& BitVec.ofNat w (2 ^ k - 1)).toNat = N % 2 ^ k := by
  have hk_le_w : k ≤ w := by omega
  have hk_lt_w : k < w := by omega
  have h2k_lt_2w : 2 ^ k < 2 ^ w := two_pow_lt_two_pow hk_lt_w
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hmask_lt : 2 ^ k - 1 < 2 ^ w := by omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmask_lt]
  rw [nat_and_two_pow_sub_one (N % 2 ^ w) k]
  exact Nat.mod_mod_of_dvd N (Nat.pow_dvd_pow 2 hk_le_w)

/-- Capacity-tightness counterexample: at `k = w`, full and empty indices collide under
    modular subtraction `(H + 2^w) - H = 0`, proving `CAP ≤ 2^(w - 1)` (`2^31` for `u32`) is tight. -/
theorem bitvec_epoch_capacity_tightness (w : Nat) (H : Nat) :
    BitVec.ofNat w (H + 2 ^ w) - BitVec.ofNat w H = 0#w := by
  have heq : BitVec.ofNat w (H + 2 ^ w) = BitVec.ofNat w H := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, Nat.add_mod_right]
  rw [heq, BitVec.sub_self]

private theorem two_pow_lt_u32_size {k : Nat} (hk : k ≤ 31) : 2 ^ k < UInt32.size := by
  have h1 : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hk
  have h2 : 2 ^ 31 < UInt32.size := by decide
  omega

private theorem cap32_toNat {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) : (cap32 k).toNat = 2 ^ k := by
  have hk32 : k % 32 = k := Nat.mod_eq_of_lt (by omega)
  have hkSize : k % UInt32.size = k := Nat.mod_eq_of_lt (by
    have : 31 < UInt32.size := by decide
    omega)
  have hlt : 2 ^ k < UInt32.size := two_pow_lt_u32_size hk.2
  simp [cap32, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat, hkSize, hk32, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt hlt

private theorem mask32_toNat {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) : (mask32 k).toNat = 2 ^ k - 1 := by
  have hcap : (cap32 k).toNat = 2 ^ k := cap32_toNat hk
  have hpos : 1 ≤ (cap32 k).toNat := by rw [hcap]; exact Nat.two_pow_pos k
  rw [mask32, UInt32.toNat_sub_of_le (cap32 k) 1 (by
    change (1 : UInt32).toNat ≤ (cap32 k).toNat; simpa using hpos), hcap]
  rfl

private theorem and_mask32_toNat {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) (x : UInt32) :
    (x &&& mask32 k).toNat = x.toNat % 2 ^ k := by
  rw [UInt32.toNat_and, mask32_toNat hk]
  exact nat_and_two_pow_sub_one x.toNat k

private theorem mod_u32_mod_cap {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) (n : Nat) :
    (n % UInt32.size) % 2 ^ k = n % 2 ^ k := by
  have hdvd : 2 ^ k ∣ UInt32.size := by
    change 2 ^ k ∣ 2 ^ 32
    exact Nat.pow_dvd_pow 2 (by omega)
  exact Nat.mod_mod_of_dvd n hdvd

private theorem add_and_mask32_toNat {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) (a b : UInt32) :
    ((a + b) &&& mask32 k).toNat = (a.toNat + b.toNat) % 2 ^ k := by
  rw [and_mask32_toNat hk, UInt32.toNat_add]
  exact mod_u32_mod_cap hk (a.toNat + b.toNat)

private theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  exact h

private theorem u32_add_sub_cancel (a b : UInt32) : a + (b - a) = b := by
  apply UInt32.eq_of_toBitVec_eq
  change a.toBitVec + (b.toBitVec - a.toBitVec) = b.toBitVec
  bv_omega

/-- Two-segment physical slice decomposition `(start, seg1, seg2)` for 32-bit `UInt32` indices. -/
def twoSegSplit32 (k : Nat) (idx : UInt32) (n : Nat) : Nat × Nat × Nat :=
  let start := (idx &&& mask32 k).toNat
  let firstCap := 2 ^ k - start
  let seg1 := min n firstCap
  let seg2 := n - seg1
  (start, seg1, seg2)

private theorem two_segment_bounds_u32 {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31)
    (idx : UInt32) (n : Nat) (hn : n ≤ 2 ^ k) :
    let (start, seg1, seg2) := twoSegSplit32 k idx n
    start < 2 ^ k ∧ start + seg1 ≤ 2 ^ k ∧ seg2 ≤ start ∧ seg1 + seg2 = n := by
  dsimp only [twoSegSplit32]
  have hstart : (idx &&& mask32 k).toNat < 2 ^ k := by
    rw [and_mask32_toNat hk]; exact Nat.mod_lt _ (Nat.two_pow_pos k)
  omega

private theorem two_segment_index_bijection_u32 {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31)
    (idx : UInt32) (n : Nat) (hn : n ≤ 2 ^ k) :
    let (start, seg1, seg2) := twoSegSplit32 k idx n
    (∀ j < seg1, ((idx + j.toUInt32) &&& mask32 k).toNat = start + j) ∧
    (∀ j < seg2, ((idx + (seg1 + j).toUInt32) &&& mask32 k).toNat = j) := by
  have hb := two_segment_bounds_u32 hk idx n hn
  have h2k_lt : 2 ^ k < UInt32.size := two_pow_lt_u32_size hk.2
  dsimp only [twoSegSplit32] at hb ⊢
  rcases hb with ⟨hstart, hseg1, hseg2, hsum⟩
  have hmod_start : idx.toNat % 2 ^ k = (idx &&& mask32 k).toNat := (and_mask32_toNat hk idx).symm
  constructor
  · intro j hj
    have hj_toNat : j.toUInt32.toNat = j := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < UInt32.size)]
    rw [add_and_mask32_toNat hk, hj_toNat, Nat.add_mod, hmod_start,
      Nat.mod_eq_of_lt (by omega : j < 2 ^ k)]
    exact Nat.mod_eq_of_lt (by omega)
  · intro j hj
    let seg1 := min n (2 ^ k - (idx &&& mask32 k).toNat)
    have hsg_toNat : (seg1 + j).toUInt32.toNat = seg1 + j := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : seg1 + j < UInt32.size)]
    change ((idx + (seg1 + j).toUInt32) &&& mask32 k).toNat = j
    rw [add_and_mask32_toNat hk, hsg_toNat]
    have hseg1_eq : (idx &&& mask32 k).toNat + seg1 = 2 ^ k := by omega
    rw [Nat.add_mod, hmod_start, Nat.mod_eq_of_lt (by omega : seg1 + j < 2 ^ k),
      ← Nat.add_assoc, hseg1_eq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)

/-- Discharges `RingStorageCore<T, u32, CAP>` (`AtomicU32`) bulk and two-segment `UnsafeCell`
    non-aliasing across arbitrary `u32::MAX -> 0` wrap-around for `1 ≤ k ≤ 31`. -/
theorem spsc_u32_batch_and_two_segment_disjoint {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31)
    (head tail : UInt32) (w r : Nat)
    (hw : (tail - head).toNat + w ≤ 2 ^ k) (hr : r ≤ (tail - head).toNat) :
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
    (∀ j < w2, ∀ i < r2, j ≠ i) := by
  have h2k_lt : 2 ^ k < UInt32.size := two_pow_lt_u32_size hk.2
  have hbatch1 : ∀ j < w, ∀ i < (tail - head).toNat,
      ((tail + j.toUInt32) &&& mask32 k) ≠ ((head + i.toUInt32) &&& mask32 k) := by
    intro j hj i hi heq
    have htonat := congrArg UInt32.toNat heq
    have htail_eq : tail = head + (tail - head) := (u32_add_sub_cancel head tail).symm
    rw [htail_eq, add_and_mask32_toNat hk, add_and_mask32_toNat hk,
        UInt32.toNat_add, Nat.add_mod, mod_u32_mod_cap hk, ← Nat.add_mod] at htonat
    have hj_toNat : j.toUInt32.toNat = j := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < UInt32.size)]
    have hi_toNat : i.toUInt32.toNat = i := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < UInt32.size)]
    rw [hj_toNat, hi_toNat, Nat.add_assoc] at htonat
    exact mod_add_ne_of_lt (by omega : i < (tail - head).toNat + j) (by omega) htonat
  have hbatch2 : ∀ j1 j2, j1 < j2 → j2 < w →
      ((tail + j1.toUInt32) &&& mask32 k) ≠ ((tail + j2.toUInt32) &&& mask32 k) := by
    intro j1 j2 hj12 hj2 heq
    have htonat := congrArg UInt32.toNat heq
    rw [add_and_mask32_toNat hk, add_and_mask32_toNat hk] at htonat
    have hj1_toNat : j1.toUInt32.toNat = j1 := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j1 < UInt32.size)]
    have hj2_toNat : j2.toUInt32.toNat = j2 := by
      simp [Nat.toUInt32, UInt32.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j2 < UInt32.size)]
    rw [hj1_toNat, hj2_toNat] at htonat
    exact mod_add_ne_of_lt hj12 (by omega) htonat.symm
  have hw_le : w ≤ 2 ^ k := by omega
  have hr_le : r ≤ 2 ^ k := by omega
  have hwb := two_segment_bounds_u32 hk tail w hw_le
  have hrb := two_segment_bounds_u32 hk head r hr_le
  have hwbij := two_segment_index_bijection_u32 hk tail w hw_le
  have hrbij := two_segment_index_bijection_u32 hk head r hr_le
  dsimp only [twoSegSplit32] at hwb hrb hwbij hrbij ⊢
  rcases hwb with ⟨hwStart, hw1, hw2, hwSum⟩
  rcases hrb with ⟨hrStart, hr1, hr2, hrSum⟩
  rcases hwbij with ⟨hwBij1, hwBij2⟩
  rcases hrbij with ⟨hrBij1, hrBij2⟩
  refine ⟨hbatch1, hbatch2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j1 hj1 j2 hj2; omega
  · intro i1 hi1 i2 hi2; omega
  · intro j hj i hi heq
    apply hbatch1 j (by omega) i (by omega)
    apply u32_eq_of_toNat_eq
    rw [hwBij1 j hj, hrBij1 i hi, heq]
  · intro j hj i hi heq
    apply hbatch1 j (by omega) (min r (2 ^ k - (head &&& mask32 k).toNat) + i) (by omega)
    apply u32_eq_of_toNat_eq
    rw [hwBij1 j hj, hrBij2 i hi, heq]
  · intro j hj i hi heq
    apply hbatch1 (min w (2 ^ k - (tail &&& mask32 k).toNat) + j) (by omega) i (by omega)
    apply u32_eq_of_toNat_eq
    rw [hwBij2 j hj, hrBij1 i hi, heq]
  · intro j hj i hi heq
    apply hbatch1 (min w (2 ^ k - (tail &&& mask32 k).toNat) + j) (by omega)
      (min r (2 ^ k - (head &&& mask32 k).toNat) + i) (by omega)
    apply u32_eq_of_toNat_eq
    rw [hwBij2 j hj, hrBij2 i hi, heq]

/-- Executable 32-bit masked-slot core ring state with wrapping `UInt32` indices. -/
structure SpscRing32 (k : Nat) (α : Type) where
  head   : UInt32
  tail   : UInt32
  slots  : Nat → Option α
  popped : List (Option α)

/-- Single element push on the masked `UInt32` ring. -/
def stepPushSpsc32 {k : Nat} {α : Type} (r : SpscRing32 k α) (v : α) : SpscRing32 k α :=
  if r.tail - r.head < cap32 k then
    let idx := (r.tail &&& mask32 k).toNat
    { r with
      tail := r.tail + 1
      slots := fun p => if p = idx then some v else r.slots p }
  else r

/-- Single element pop on the masked `UInt32` ring. -/
def stepPopSpsc32 {k : Nat} {α : Type} (r : SpscRing32 k α) : SpscRing32 k α :=
  if r.head = r.tail then { r with popped := r.popped ++ [none] }
  else
    let idx := (r.head &&& mask32 k).toNat
    { r with head := r.head + 1, popped := r.popped ++ [r.slots idx] }

/-- Single base operation step on the masked `UInt32` ring. -/
def stepSpsc32 {k : Nat} {α : Type} (r : SpscRing32 k α) : SpscOp α → SpscRing32 k α
  | .push v => stepPushSpsc32 r v
  | .pop => stepPopSpsc32 r
  | .pushSlice vals =>
    let free := (cap32 k).toNat - (r.tail - r.head).toNat
    (vals.take free).foldl stepPushSpsc32 r
  | .popSlice count =>
    let n := min count (r.tail - r.head).toNat
    (List.replicate n ()).foldl (fun acc _ => stepPopSpsc32 acc) r

/-- Executable 32-bit extended ring state mirroring `SpscExtRing` with `UInt32` indices. -/
structure SpscExtRing32 (k : Nat) (α : Type) where
  core           : SpscRing32 k α
  prodCachedHead : UInt32
  consCachedTail : UInt32
  prodHwm        : Nat
  consHwm        : Nat
  trueHwm        : Nat
  pushedTotal    : Nat
  poppedTotal    : Nat
  discardedTotal : Nat
  fullRejections : Nat
  emptyPolls     : Nat
  peeked         : List (Option α)

/-- Initial 32-bit extended ring state seeded at an arbitrary wrapping `initIdx : UInt32`. -/
def initSpscExtRing32 (k : Nat) {α : Type} (initIdx : UInt32) : SpscExtRing32 k α :=
  { core := { head := initIdx, tail := initIdx, slots := fun _ => none, popped := [] }
    prodCachedHead := initIdx
    consCachedTail := initIdx
    prodHwm := 0
    consHwm := 0
    trueHwm := 0
    pushedTotal := 0
    poppedTotal := 0
    discardedTotal := 0
    fullRejections := 0
    emptyPolls := 0
    peeked := [] }

/-- Single extended step on `SpscExtRing32`. -/
def stepSpscExt32 {k : Nat} {α : Type} (r : SpscExtRing32 k α) :
    SpscExtOp α → SpscExtRing32 k α
  | .base (.push v) =>
    let tail := r.core.tail
    if tail - r.prodCachedHead = cap32 k then
      let ch' := r.core.head
      if tail - ch' = cap32 k then
        let occ := (tail - ch').toNat
        { r with
          prodCachedHead := ch'
          prodHwm := max r.prodHwm occ
          fullRejections := r.fullRejections + 1 }
      else
        let core' := stepPushSpsc32 r.core v
        let occ := (core'.tail - ch').toNat
        let trueLen := (core'.tail - core'.head).toNat
        { r with
          core := core'
          prodCachedHead := ch'
          prodHwm := max r.prodHwm occ
          trueHwm := max r.trueHwm trueLen
          pushedTotal := r.pushedTotal + 1 }
    else
      let core' := stepPushSpsc32 r.core v
      let trueLen := (core'.tail - core'.head).toNat
      { r with
        core := core'
        trueHwm := max r.trueHwm trueLen
        pushedTotal := r.pushedTotal + 1 }
  | .base .pop =>
    let head := r.core.head
    if r.consCachedTail = head then
      let ct' := r.core.tail
      let avail := (ct' - head).toNat
      let consHwm' := max r.consHwm avail
      let core' := stepPopSpsc32 r.core
      if ct' = head then
        { r with
          core := core'
          consCachedTail := ct'
          consHwm := consHwm'
          emptyPolls := r.emptyPolls + 1 }
      else
        { r with
          core := core'
          consCachedTail := ct'
          consHwm := consHwm'
          poppedTotal := r.poppedTotal + 1 }
    else
      let core' := stepPopSpsc32 r.core
      { r with
        core := core'
        poppedTotal := r.poppedTotal + 1 }
  | .base (.pushSlice vals) =>
    if vals.isEmpty then r
    else
      let cap := (cap32 k).toNat
      let tail := r.core.tail
      let free0 := cap - (tail - r.prodCachedHead).toNat
      if free0 < vals.length then
        let ch' := r.core.head
        let free := cap - (tail - ch').toNat
        let n := min vals.length free
        let core' := stepSpsc32 r.core (.pushSlice vals)
        let occ := (core'.tail - ch').toNat
        let trueLen := (core'.tail - core'.head).toNat
        { r with
          core := core'
          prodCachedHead := ch'
          prodHwm := max r.prodHwm occ
          trueHwm := max r.trueHwm trueLen
          pushedTotal := r.pushedTotal + n
          fullRejections := if n = 0 then r.fullRejections + 1 else r.fullRejections }
      else
        let n := vals.length
        let core' := stepSpsc32 r.core (.pushSlice vals)
        let trueLen := (core'.tail - core'.head).toNat
        { r with
          core := core'
          trueHwm := max r.trueHwm trueLen
          pushedTotal := r.pushedTotal + n }
  | .base (.popSlice count) =>
    if count = 0 then r
    else
      let head := r.core.head
      let avail0 := (r.consCachedTail - head).toNat
      if avail0 < count then
        let ct' := r.core.tail
        let avail := (ct' - head).toNat
        let consHwm' := max r.consHwm avail
        let n := min count avail
        let core' := stepSpsc32 r.core (.popSlice count)
        { r with
          core := core'
          consCachedTail := ct'
          consHwm := consHwm'
          poppedTotal := r.poppedTotal + n
          emptyPolls := if n = 0 then r.emptyPolls + 1 else r.emptyPolls }
      else
        let core' := stepSpsc32 r.core (.popSlice count)
        { r with
          core := core'
          poppedTotal := r.poppedTotal + count }
  | .peek =>
    let head := r.core.head
    if r.consCachedTail = head then
      let ct' := r.core.tail
      let avail := (ct' - head).toNat
      let consHwm' := max r.consHwm avail
      if ct' = head then
        { r with
          consCachedTail := ct'
          consHwm := consHwm'
          peeked := r.peeked ++ [none] }
      else
        let idx := (head &&& mask32 k).toNat
        { r with
          consCachedTail := ct'
          consHwm := consHwm'
          peeked := r.peeked ++ [r.core.slots idx] }
    else
      let idx := (head &&& mask32 k).toNat
      { r with peeked := r.peeked ++ [r.core.slots idx] }
  | .peekSlice count =>
    if count = 0 then r
    else
      let head := r.core.head
      let avail0 := (r.consCachedTail - head).toNat
      if avail0 < count then
        let ct' := r.core.tail
        let avail := (ct' - head).toNat
        let consHwm' := max r.consHwm avail
        let n := min count avail
        let (start, seg1, seg2) := twoSegSplit32 k head n
        let out := readContiguous r.core.slots start seg1 ++ readContiguous r.core.slots 0 seg2
        { r with
          consCachedTail := ct'
          consHwm := consHwm'
          peeked := r.peeked ++ out }
      else
        let (start, seg1, seg2) := twoSegSplit32 k head count
        let out := readContiguous r.core.slots start seg1 ++ readContiguous r.core.slots 0 seg2
        { r with peeked := r.peeked ++ out }
  | .discard count =>
    if count = 0 then r
    else
      let head := r.core.head
      let avail0 := (r.consCachedTail - head).toNat
      if avail0 < count then
        let ct' := r.core.tail
        let avail := (ct' - head).toNat
        let consHwm' := max r.consHwm avail
        let n := min count avail
        { r with
          core := { r.core with head := head + n.toUInt32 }
          consCachedTail := ct'
          consHwm := consHwm'
          discardedTotal := r.discardedTotal + n }
      else
        { r with
          core := { r.core with head := head + count.toUInt32 }
          discardedTotal := r.discardedTotal + count }
  | .availableSlots =>
    let ch' := r.core.head
    let occ := (r.core.tail - ch').toNat
    { r with
      prodCachedHead := ch'
      prodHwm := max r.prodHwm occ }
  | .readableLen =>
    let ct' := r.core.tail
    let avail := (ct' - r.core.head).toNat
    { r with
      consCachedTail := ct'
      consHwm := max r.consHwm avail }
  | .resetProdWatermark => { r with prodHwm := 0 }
  | .resetConsWatermark => { r with consHwm := 0 }

/-- Execute an extended trace on `SpscExtRing32` starting from any wrapping `initIdx : UInt32`. -/
def runSpscExt32From (k : Nat) {α : Type} (initIdx : UInt32) (ops : List (SpscExtOp α)) :
    SpscExtRing32 k α :=
  ops.foldl stepSpscExt32 (initSpscExtRing32 k initIdx)

/-- Projection from 64-bit `SpscRing` to 32-bit `SpscRing32` by truncating indices modulo `2^32`. -/
def projRing {k : Nat} {α : Type} (r : SpscRing k α) : SpscRing32 k α :=
  { head := r.head.toUInt32
    tail := r.tail.toUInt32
    slots := r.slots
    popped := r.popped }

/-- Projection from 64-bit `SpscExtRing` to 32-bit `SpscExtRing32`. -/
def projExtRing {k : Nat} {α : Type} (r : SpscExtRing k α) : SpscExtRing32 k α :=
  { core := projRing r.core
    prodCachedHead := r.prodCachedHead.toUInt32
    consCachedTail := r.consCachedTail.toUInt32
    prodHwm := r.prodHwm
    consHwm := r.consHwm
    trueHwm := r.trueHwm
    pushedTotal := r.pushedTotal
    poppedTotal := r.poppedTotal
    discardedTotal := r.discardedTotal
    fullRejections := r.fullRejections
    emptyPolls := r.emptyPolls
    peeked := r.peeked }

private theorem u64_toUInt32_sub (a b : UInt64) :
    (a - b).toUInt32 = a.toUInt32 - b.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  change BitVec.truncate 32 (a.toBitVec - b.toBitVec) =
    BitVec.truncate 32 a.toBitVec - BitVec.truncate 32 b.toBitVec
  bv_omega

private theorem u64_toUInt32_add (a b : UInt64) :
    (a + b).toUInt32 = a.toUInt32 + b.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  change BitVec.truncate 32 (a.toBitVec + b.toBitVec) =
    BitVec.truncate 32 a.toBitVec + BitVec.truncate 32 b.toBitVec
  bv_omega

private theorem nat_toUInt64_toUInt32 (n : Nat) : n.toUInt64.toUInt32 = n.toUInt32 := by
  apply u32_eq_of_toNat_eq
  simp [Nat.toUInt64, Nat.toUInt32, UInt64.toUInt32, UInt32.toNat_ofNat, UInt64.toNat_ofNat]
  exact Nat.mod_mod_of_dvd n (by decide : UInt32.size ∣ UInt64.size)

private theorem u64_toUInt32_sub_toNat {a b : UInt64} (hlt : (a - b).toNat < UInt32.size) :
    (a.toUInt32 - b.toUInt32).toNat = (a - b).toNat := by
  rw [← u64_toUInt32_sub]
  simp only [UInt64.toUInt32, UInt32.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

private theorem u64_toUInt32_mask_eq {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) (x : UInt64) :
    (x.toUInt32 &&& mask32 k).toNat = (x &&& mask64 k).toNat := by
  rw [and_mask32_toNat hk, UInt64.toNat_and, mask64_toNat hk, nat_and_two_pow_sub_one x.toNat k]
  simp only [UInt64.toUInt32, UInt32.toNat_ofNat]
  exact mod_u32_mod_cap hk x.toNat

private theorem u64_toUInt32_twoSegSplit {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) (idx : UInt64) (n : Nat) :
    twoSegSplit32 k idx.toUInt32 n = twoSegSplit k idx n := by
  simp only [twoSegSplit32, twoSegSplit, u64_toUInt32_mask_eq hk]

private theorem u32_sub_self (a : UInt32) : a - a = 0 := by
  apply UInt32.eq_of_toBitVec_eq
  change a.toBitVec - a.toBitVec = 0#32
  bv_omega

private theorem u64_toUInt32_eq_iff {a b : UInt64} (hlt : (b - a).toNat < UInt32.size) :
    a.toUInt32 = b.toUInt32 ↔ a = b := by
  constructor
  · intro heq
    have h0 : (b.toUInt32 - a.toUInt32).toNat = 0 := by
      rw [heq, u32_sub_self]; rfl
    rw [u64_toUInt32_sub_toNat hlt] at h0
    have hsub0 : b - a = 0 := u64_eq_of_toNat_eq h0
    have hc := u64_add_sub_cancel a b
    rw [hsub0, u64_add_zero] at hc
    exact hc
  · intro heq; rw [heq]

private theorem proj_stepPush {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscRing k α) (hle : (r.tail - r.head).toNat ≤ 2 ^ k) (v : α) :
    projRing (stepPushSpsc r v) = stepPushSpsc32 (projRing r) v := by
  have h2k_lt32 : 2 ^ k < UInt32.size := two_pow_lt_u32_size hk.2
  have hcap64 : (cap64 k).toNat = 2 ^ k := cap64_toNat hk
  have hcap32 : (cap32 k).toNat = 2 ^ k := cap32_toNat hk
  have hdiff : (r.tail.toUInt32 - r.head.toUInt32).toNat = (r.tail - r.head).toNat :=
    u64_toUInt32_sub_toNat (by omega)
  simp only [projRing, stepPushSpsc, stepPushSpsc32]
  have hcond : (r.tail - r.head < cap64 k) ↔ (r.tail.toUInt32 - r.head.toUInt32 < cap32 k) := by
    change (r.tail - r.head).toNat < (cap64 k).toNat ↔
      (r.tail.toUInt32 - r.head.toUInt32).toNat < (cap32 k).toNat
    omega
  by_cases hlt : r.tail - r.head < cap64 k
  · have hlt32 := hcond.mp hlt
    simp only [hlt, hlt32, ↓reduceIte, u64_toUInt32_add, u64_toUInt32_mask_eq hk]
    rfl
  · have hnot32 : ¬ (r.tail.toUInt32 - r.head.toUInt32 < cap32 k) := fun h => hlt (hcond.mpr h)
    simp only [hlt, hnot32, ↓reduceIte]

private theorem proj_stepPop {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscRing k α) (hle : (r.tail - r.head).toNat ≤ 2 ^ k) :
    projRing (stepPopSpsc r) = stepPopSpsc32 (projRing r) := by
  have h2k_lt32 : 2 ^ k < UInt32.size := two_pow_lt_u32_size hk.2
  have heq_iff := u64_toUInt32_eq_iff (a := r.head) (b := r.tail) (by omega)
  simp only [projRing, stepPopSpsc, stepPopSpsc32]
  by_cases h : r.head = r.tail
  · have h32 := heq_iff.mpr h
    simp only [h, h32, ↓reduceIte]
  · have hnot32 : ¬ (r.head.toUInt32 = r.tail.toUInt32) := fun h' => h (heq_iff.mp h')
    simp only [h, hnot32, ↓reduceIte, u64_toUInt32_add, u64_toUInt32_mask_eq hk]
    rfl

private theorem proj_foldl_push {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (vs : List α) (r : SpscRing k α) (hle : (r.tail - r.head).toNat ≤ 2 ^ k) :
    projRing (vs.foldl stepPushSpsc r) = vs.foldl stepPushSpsc32 (projRing r) := by
  have h2k_lt64 : 2 ^ k < UInt64.size := by
    have h1 : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hk.2
    have h2 : 2 ^ 31 < UInt64.size := by decide
    omega
  have hcap64 : (cap64 k).toNat = 2 ^ k := cap64_toNat hk
  induction vs generalizing r with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.foldl_cons]
    have hle1 : ((stepPushSpsc r v).tail - (stepPushSpsc r v).head).toNat ≤ 2 ^ k := by
      simp only [stepPushSpsc]
      by_cases hlt : r.tail - r.head < cap64 k
      · simp only [hlt, ↓reduceIte]
        have hlt_nat : (r.tail - r.head).toNat < 2 ^ k := by
          have h1 : (r.tail - r.head).toNat < (cap64 k).toNat := hlt; omega
        rw [u64_sub_add_one_toNat (by omega)]; omega
      · simp only [hlt, ↓reduceIte]; exact hle
    rw [ih (stepPushSpsc r v) hle1, proj_stepPush hk r hle v]

private theorem proj_foldl_pop {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (ts : List Unit) (r : SpscRing k α) (hle : (r.tail - r.head).toNat ≤ 2 ^ k) :
    projRing (ts.foldl (fun acc _ => stepPopSpsc acc) r) =
      ts.foldl (fun acc _ => stepPopSpsc32 acc) (projRing r) := by
  induction ts generalizing r with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.foldl_cons]
    have hle1 : ((stepPopSpsc r).tail - (stepPopSpsc r).head).toNat ≤ 2 ^ k := by
      simp only [stepPopSpsc]
      by_cases h : r.head = r.tail
      · simp only [h, ↓reduceIte, u64_sub_self]; exact Nat.zero_le _
      · simp only [h, ↓reduceIte]
        rw [u64_sub_inc_head_toNat h]; omega
    rw [ih (stepPopSpsc r) hle1, proj_stepPop hk r hle]

private theorem proj_stepSpsc {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscRing k α) (hle : (r.tail - r.head).toNat ≤ 2 ^ k) (op : SpscOp α) :
    projRing (stepSpsc r op) = stepSpsc32 (projRing r) op := by
  have h2k_lt32 : 2 ^ k < UInt32.size := two_pow_lt_u32_size hk.2
  have hcap64 : (cap64 k).toNat = 2 ^ k := cap64_toNat hk
  have hcap32 : (cap32 k).toNat = 2 ^ k := cap32_toNat hk
  have hdiff : (r.tail.toUInt32 - r.head.toUInt32).toNat = (r.tail - r.head).toNat :=
    u64_toUInt32_sub_toNat (by omega)
  cases op with
  | push v => exact proj_stepPush hk r hle v
  | pop => exact proj_stepPop hk r hle
  | pushSlice vals =>
    simp only [stepSpsc, stepSpsc32, projRing] at *
    have hfree : (cap64 k).toNat - (r.tail - r.head).toNat =
        (cap32 k).toNat - (r.tail.toUInt32 - r.head.toUInt32).toNat := by omega
    rw [← hfree]
    exact proj_foldl_push hk _ r hle
  | popSlice count =>
    simp only [stepSpsc, stepSpsc32, projRing] at *
    rw [hdiff]
    exact proj_foldl_pop hk _ r hle

private theorem proj_stepSpscExt {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscExtRing k α) (m : ExtListModel (1 <<< k) α) (op : SpscExtOp α)
    (hinv : ExtRingRefines r m) :
    projExtRing (stepSpscExt r op) = stepSpscExt32 (projExtRing r) op := by
  rcases hinv with ⟨hcore, hpSum, hpLe, hcSum, _⟩
  have h2k_lt32 : 2 ^ k < UInt32.size := two_pow_lt_u32_size hk.2
  have h2k_lt64 : 2 ^ k < UInt64.size := by
    have h1 : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hk.2
    have h2 : 2 ^ 31 < UInt64.size := by decide
    omega
  have hcap64 : (cap64 k).toNat = 2 ^ k := cap64_toNat hk
  have hcap32 : (cap32 k).toNat = 2 ^ k := cap32_toNat hk
  have hlen_le : (r.core.tail - r.core.head).toNat ≤ 2 ^ k := by
    rw [hcore.1]; exact hcore.2.1
  have hdiff_core : (r.core.tail.toUInt32 - r.core.head.toUInt32).toNat =
      (r.core.tail - r.core.head).toNat := u64_toUInt32_sub_toNat (by omega)
  have hdiff_prod : (r.core.tail.toUInt32 - r.prodCachedHead.toUInt32).toNat =
      (r.core.tail - r.prodCachedHead).toNat := u64_toUInt32_sub_toNat (by omega)
  have hdiff_cons : (r.consCachedTail.toUInt32 - r.core.head.toUInt32).toNat =
      (r.consCachedTail - r.core.head).toNat := u64_toUInt32_sub_toNat (by omega)
  have hct_eq_iff := u64_toUInt32_eq_iff (a := r.core.head) (b := r.consCachedTail) (by omega)
  have ht_eq_iff := u64_toUInt32_eq_iff (a := r.core.head) (b := r.core.tail) (by omega)
  have hproj_head : (projRing r.core).head = r.core.head.toUInt32 := rfl
  have hproj_tail : (projRing r.core).tail = r.core.tail.toUInt32 := rfl
  cases op with
  | base bop =>
    cases bop with
    | push v =>
      simp only [stepSpscExt, stepExtPush, stepSpscExt32]
      have hfull0_iff : (r.core.tail - r.prodCachedHead = cap64 k) ↔
          (r.core.tail.toUInt32 - r.prodCachedHead.toUInt32 = cap32 k) := by
        constructor <;> intro h
        · apply u32_eq_of_toNat_eq; rw [hdiff_prod, h, hcap64, hcap32]
        · apply u64_eq_of_toNat_eq; rw [← hdiff_prod, h, hcap32, hcap64]
      have hfull_iff : (r.core.tail - r.core.head = cap64 k) ↔
          (r.core.tail.toUInt32 - r.core.head.toUInt32 = cap32 k) := by
        constructor <;> intro h
        · apply u32_eq_of_toNat_eq; rw [hdiff_core, h, hcap64, hcap32]
        · apply u64_eq_of_toNat_eq; rw [← hdiff_core, h, hcap32, hcap64]
      have hpush_proj := proj_stepPush hk r.core hlen_le v
      have hpush_le : ((stepPushSpsc r.core v).tail - (stepPushSpsc r.core v).head).toNat ≤ 2 ^ k := by
        simp only [stepPushSpsc]
        by_cases hlt : r.core.tail - r.core.head < cap64 k
        · simp only [hlt, ↓reduceIte]
          have h1 : (r.core.tail - r.core.head).toNat < (cap64 k).toNat := hlt
          rw [u64_sub_add_one_toNat (by omega)]; omega
        · simp only [hlt, ↓reduceIte]; exact hlen_le
      have hpush_head : (stepPushSpsc r.core v).head = r.core.head := by
        simp only [stepPushSpsc]; split <;> rfl
      have hpush_diff : ((stepPushSpsc32 (projRing r.core) v).tail -
          (stepPushSpsc32 (projRing r.core) v).head).toNat =
          ((stepPushSpsc r.core v).tail - (stepPushSpsc r.core v).head).toNat := by
        rw [← hpush_proj]; exact u64_toUInt32_sub_toNat (by omega)
      have hpush_occ : ((stepPushSpsc32 (projRing r.core) v).tail - r.core.head.toUInt32).toNat =
          ((stepPushSpsc r.core v).tail - r.core.head).toNat := by
        rw [← hpush_proj]; dsimp only [projRing]; rw [← hpush_head]
        exact u64_toUInt32_sub_toNat (by omega)
      by_cases h0 : r.core.tail - r.prodCachedHead = cap64 k
      · have h0' := hfull0_iff.mp h0
        simp only [h0, ↓reduceIte]
        by_cases h1 : r.core.tail - r.core.head = cap64 k
        · have h1' := hfull_iff.mp h1
          simp only [h1, ↓reduceIte, projExtRing, hproj_head, hproj_tail, h0', h1', hcap64, hcap32]
        · have h1' : ¬ (r.core.tail.toUInt32 - r.core.head.toUInt32 = cap32 k) :=
            fun h => h1 (hfull_iff.mpr h)
          simp only [h1, ↓reduceIte, projExtRing, hproj_head, hproj_tail, h0', h1']
          rw [← hpush_occ, ← hpush_diff, hpush_proj]
      · have h0' : ¬ (r.core.tail.toUInt32 - r.prodCachedHead.toUInt32 = cap32 k) :=
          fun h => h0 (hfull0_iff.mpr h)
        simp only [h0, ↓reduceIte, projExtRing, hproj_head, hproj_tail, h0']
        rw [← hpush_diff, hpush_proj]
    | pop =>
      simp only [stepSpscExt, stepExtPop, stepSpscExt32]
      have hpop_proj := proj_stepPop hk r.core hlen_le
      have h0_iff : (r.consCachedTail = r.core.head) ↔
          (r.consCachedTail.toUInt32 = r.core.head.toUInt32) := by
        constructor <;> intro h
        · exact (hct_eq_iff.mpr h.symm).symm
        · exact (hct_eq_iff.mp h.symm).symm
      have h1_iff : (r.core.tail = r.core.head) ↔
          (r.core.tail.toUInt32 = r.core.head.toUInt32) := by
        constructor <;> intro h
        · exact (ht_eq_iff.mpr h.symm).symm
        · exact (ht_eq_iff.mp h.symm).symm
      by_cases h0 : r.consCachedTail = r.core.head
      · have h0' := h0_iff.mp h0
        simp only [h0, ↓reduceIte]
        by_cases h1 : r.core.tail = r.core.head
        · have h1' := h1_iff.mp h1
          simp only [h1, ↓reduceIte, projExtRing, hproj_head, hproj_tail, h0', h1',
            u64_sub_self, u32_sub_self, hpop_proj]
          rfl
        · have h1' : ¬ (r.core.tail.toUInt32 = r.core.head.toUInt32) :=
            fun h => h1 (h1_iff.mpr h)
          simp only [h1, ↓reduceIte, projExtRing, hproj_head, hproj_tail, h0', h1',
            hdiff_core, hpop_proj]
      · have h0' : ¬ (r.consCachedTail.toUInt32 = r.core.head.toUInt32) :=
          fun h => h0 (h0_iff.mpr h)
        simp only [h0, ↓reduceIte, projExtRing, hproj_head, hproj_tail, h0', hpop_proj]
    | pushSlice vals =>
      simp only [stepSpscExt, stepExtPushSlice, stepSpscExt32]
      cases vals with
      | nil => simp
      | cons v vs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hstep_proj := proj_stepSpsc hk r.core hlen_le (.pushSlice (v :: vs))
        have hequiv := (spsc_two_segment_push_pop_equiv hk r.core hlen_le (v :: vs) 0).1
        have hhead_eq : (stepSpsc r.core (.pushSlice (v :: vs))).head = r.core.head := by
          rw [← hequiv]; rfl
        have hlen_after : ((stepSpsc r.core (.pushSlice (v :: vs))).tail -
            (stepSpsc r.core (.pushSlice (v :: vs))).head).toNat ≤ 2 ^ k := by
          have hdiff_le : ((stepPushTwoSeg r.core (v :: vs)).tail -
              (stepPushTwoSeg r.core (v :: vs)).head).toNat ≤ 2 ^ k := by
            simp only [stepPushTwoSeg]
            let takeLen := ((v :: vs).take ((cap64 k).toNat - (r.core.tail - r.core.head).toNat)).length
            have htl : takeLen ≤ (cap64 k).toNat - (r.core.tail - r.core.head).toNat :=
              List.length_take_le _ _
            have hsub : (r.core.tail + takeLen.toUInt64) - r.core.head =
                (r.core.tail - r.core.head) + takeLen.toUInt64 := by
              apply UInt64.eq_of_toBitVec_eq
              change (r.core.tail.toBitVec + _) - r.core.head.toBitVec =
                (r.core.tail.toBitVec - r.core.head.toBitVec) + _
              bv_omega
            change ((r.core.tail + takeLen.toUInt64) - r.core.head).toNat ≤ 2 ^ k
            rw [hsub, UInt64.toNat_add]
            have hl_lt : takeLen < UInt64.size := by omega
            have hl_nat : takeLen.toUInt64.toNat = takeLen := by
              rw [Nat.toUInt64, UInt64.toNat_ofNat]
              exact Nat.mod_eq_of_lt hl_lt
            have hsum_lt : (r.core.tail - r.core.head).toNat + takeLen < UInt64.size := by omega
            rw [hl_nat, Nat.mod_eq_of_lt hsum_lt]; omega
          rw [← hequiv]; exact hdiff_le
        have hdiff_after : ((stepSpsc32 (projRing r.core) (.pushSlice (v :: vs))).tail -
            (stepSpsc32 (projRing r.core) (.pushSlice (v :: vs))).head).toNat =
            ((stepSpsc r.core (.pushSlice (v :: vs))).tail -
              (stepSpsc r.core (.pushSlice (v :: vs))).head).toNat := by
          rw [← hstep_proj]; exact u64_toUInt32_sub_toNat (by omega)
        have hocc_after : ((stepSpsc32 (projRing r.core) (.pushSlice (v :: vs))).tail -
            r.core.head.toUInt32).toNat =
            ((stepSpsc r.core (.pushSlice (v :: vs))).tail - r.core.head).toNat := by
          rw [← hstep_proj]; dsimp only [projRing]; rw [← hhead_eq]
          exact u64_toUInt32_sub_toNat (by omega)
        have hrf_iff : ((cap64 k).toNat - (r.core.tail - r.prodCachedHead).toNat < (v :: vs).length) ↔
            ((cap32 k).toNat - (r.core.tail.toUInt32 - r.prodCachedHead.toUInt32).toNat < (v :: vs).length) := by
          rw [hcap64, hcap32, hdiff_prod]
        by_cases hrf : (cap64 k).toNat - (r.core.tail - r.prodCachedHead).toNat < (v :: vs).length
        · have hrf' := hrf_iff.mp hrf
          simp only [hrf, ↓reduceIte, projExtRing, hproj_head, hproj_tail, hrf']
          simp only [hcap64, hcap32, hdiff_core]
          rw [← hocc_after, ← hdiff_after, hstep_proj]
        · have hrf' : ¬ ((cap32 k).toNat - (r.core.tail.toUInt32 - r.prodCachedHead.toUInt32).toNat < (v :: vs).length) :=
            fun h => hrf (hrf_iff.mpr h)
          simp only [hrf, ↓reduceIte, projExtRing, hproj_head, hproj_tail, hrf']
          rw [← hdiff_after, hstep_proj]
    | popSlice count =>
      simp only [stepSpscExt, stepExtPopSlice, stepSpscExt32]
      cases count with
      | zero => simp
      | succ c =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hstep_proj := proj_stepSpsc hk r.core hlen_le (.popSlice (c + 1))
        have hrf_iff : ((r.consCachedTail - r.core.head).toNat < c + 1) ↔
            ((r.consCachedTail.toUInt32 - r.core.head.toUInt32).toNat < c + 1) := by
          rw [hdiff_cons]
        by_cases hrf : (r.consCachedTail - r.core.head).toNat < c + 1
        · have hrf' := hrf_iff.mp hrf
          simp only [hrf, ↓reduceIte, projExtRing, hproj_head, hproj_tail, hrf', hdiff_core, hstep_proj]
        · have hrf' : ¬ ((r.consCachedTail.toUInt32 - r.core.head.toUInt32).toNat < c + 1) :=
            fun h => hrf (hrf_iff.mpr h)
          simp only [hrf, ↓reduceIte, projExtRing, hproj_head, hproj_tail, hrf', hstep_proj]
  | peek =>
    simp only [stepSpscExt, stepExtPeek, stepSpscExt32]
    have h0_iff : (r.consCachedTail = r.core.head) ↔
        (r.consCachedTail.toUInt32 = r.core.head.toUInt32) := by
      constructor <;> intro h
      · exact (hct_eq_iff.mpr h.symm).symm
      · exact (hct_eq_iff.mp h.symm).symm
    have h1_iff : (r.core.tail = r.core.head) ↔
        (r.core.tail.toUInt32 = r.core.head.toUInt32) := by
      constructor <;> intro h
      · exact (ht_eq_iff.mpr h.symm).symm
      · exact (ht_eq_iff.mp h.symm).symm
    by_cases h0 : r.consCachedTail = r.core.head
    · have h0' := h0_iff.mp h0
      simp only [h0, ↓reduceIte]
      by_cases h1 : r.core.tail = r.core.head
      · have h1' := h1_iff.mp h1
        simp only [h1, ↓reduceIte, projExtRing, hproj_head, hproj_tail, h0', h1',
          u64_sub_self, u32_sub_self]
        rfl
      · have h1' : ¬ (r.core.tail.toUInt32 = r.core.head.toUInt32) :=
          fun h => h1 (h1_iff.mpr h)
        simp only [h1, ↓reduceIte, projExtRing, hproj_head, hproj_tail, h0', h1',
          hdiff_core, u64_toUInt32_mask_eq hk]
        rfl
    · have h0' : ¬ (r.consCachedTail.toUInt32 = r.core.head.toUInt32) :=
        fun h => h0 (h0_iff.mpr h)
      simp only [h0, ↓reduceIte, projExtRing, hproj_head, hproj_tail, h0', u64_toUInt32_mask_eq hk]
      rfl
  | peekSlice count =>
    simp only [stepSpscExt, stepExtPeekSlice, stepSpscExt32]
    cases count with
    | zero => simp
    | succ c =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hrf_iff : ((r.consCachedTail - r.core.head).toNat < c + 1) ↔
          ((r.consCachedTail.toUInt32 - r.core.head.toUInt32).toNat < c + 1) := by
        rw [hdiff_cons]
      by_cases hrf : (r.consCachedTail - r.core.head).toNat < c + 1
      · have hrf' := hrf_iff.mp hrf
        simp only [hrf, ↓reduceIte, projExtRing, hproj_head, hproj_tail, hrf', hdiff_core,
          u64_toUInt32_twoSegSplit hk]
        rfl
      · have hrf' : ¬ ((r.consCachedTail.toUInt32 - r.core.head.toUInt32).toNat < c + 1) :=
          fun h => hrf (hrf_iff.mpr h)
        simp only [hrf, ↓reduceIte, projExtRing, hproj_head, hproj_tail, hrf',
          u64_toUInt32_twoSegSplit hk]
        rfl
  | discard count =>
    simp only [stepSpscExt, stepExtDiscard, stepSpscExt32]
    cases count with
    | zero => simp
    | succ c =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hrf_iff : ((r.consCachedTail - r.core.head).toNat < c + 1) ↔
          ((r.consCachedTail.toUInt32 - r.core.head.toUInt32).toNat < c + 1) := by
        rw [hdiff_cons]
      by_cases hrf : (r.consCachedTail - r.core.head).toNat < c + 1
      · have hrf' := hrf_iff.mp hrf
        simp only [hrf, ↓reduceIte, projExtRing, hproj_head, hproj_tail, hrf', hdiff_core,
          projRing, u64_toUInt32_add, nat_toUInt64_toUInt32]
      · have hrf' : ¬ ((r.consCachedTail.toUInt32 - r.core.head.toUInt32).toNat < c + 1) :=
          fun h => hrf (hrf_iff.mpr h)
        simp only [hrf, ↓reduceIte, projExtRing, hproj_head, hproj_tail, hrf',
          projRing, u64_toUInt32_add, nat_toUInt64_toUInt32]
  | availableSlots =>
    simp only [stepSpscExt, stepSpscExt32, projExtRing, projRing, hdiff_core]
  | readableLen =>
    simp only [stepSpscExt, stepSpscExt32, projExtRing, projRing, hdiff_core]
  | resetProdWatermark => rfl
  | resetConsWatermark => rfl

/-- `UInt64 -> UInt32` index projection commutes with extended SPSC execution for `1 ≤ k ≤ 31`
    (discharging `u64`/`u32`/`usize` index width portability across wrap-around). -/
theorem spsc_u64_to_u32_projection_equiv {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (initIdx : UInt64) (ops : List (SpscExtOp α)) :
    projExtRing (runSpscExtFrom k initIdx ops) = runSpscExt32From k initIdx.toUInt32 ops := by
  have hgen : ∀ (pre rest : List (SpscExtOp α)),
      projExtRing (rest.foldl stepSpscExt (runSpscExtFrom k initIdx pre)) =
        rest.foldl stepSpscExt32 (projExtRing (runSpscExtFrom k initIdx pre)) := by
    intro pre rest
    induction rest generalizing pre with
    | nil => rfl
    | cons op tail ih =>
      simp only [List.foldl_cons]
      have hinv : ExtRingRefines (runSpscExtFrom k initIdx pre) (runExtListModel (1 <<< k) pre) := by
        have hstep := spsc_discard_refines_drop hk initIdx pre 0
        have h0_eq : stepSpscExt (runSpscExtFrom k initIdx pre) (.discard 0) =
            runSpscExtFrom k initIdx pre := rfl
        have h0_m : stepExtList (runExtListModel (1 <<< k) pre) (.discard 0) =
            runExtListModel (1 <<< k) pre := by
          simp [stepExtList]
        have hr := hstep.2.2.2
        rw [h0_eq, h0_m] at hr
        exact hr
      have hcomm := proj_stepSpscExt hk _ _ op hinv
      have hnext : stepSpscExt (runSpscExtFrom k initIdx pre) op =
          runSpscExtFrom k initIdx (pre ++ [op]) := by
        simp [runSpscExtFrom, List.foldl_append]
      rw [hnext, ih (pre ++ [op]), ← hnext, hcomm]
  have hbase := hgen [] ops
  simpa [runSpscExtFrom, runSpscExt32From, projExtRing, projRing, initSpscExtRing,
    initSpscExtRing32] using hbase

/-- 32-bit `RingStorageCore<T, u32, CAP>` (`AtomicU32`) refines all extended FIFO observations,
    peek prefixes, peak watermarks, and element conservation from any wrapping `initIdx : UInt32`. -/
theorem spsc_u32_fifo_refinement_from {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (initIdx : UInt32) (ops : List (SpscExtOp α)) :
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
    r.prodHwm ≤ 2 ^ k := by
  have h2k_lt32 : 2 ^ k < UInt32.size := two_pow_lt_u32_size hk.2
  have hround : initIdx.toUInt64.toUInt32 = initIdx := by
    apply u32_eq_of_toNat_eq
    have hlt32 : initIdx.toNat < UInt32.size := initIdx.toBitVec.isLt
    have hlt64 : initIdx.toNat < UInt64.size := Nat.lt_trans hlt32 (by decide)
    simp [UInt32.toUInt64, UInt64.toUInt32, UInt64.toNat_ofNat, UInt32.toNat_ofNat,
      Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt32]
  have hproj := spsc_u64_to_u32_projection_equiv hk initIdx.toUInt64 ops
  rw [hround] at hproj
  have href := spsc_ext_observation_refinement_from hk initIdx.toUInt64 ops
  have hcons := spsc_telemetry_conservation hk initIdx.toUInt64 ops
  have hlen_le : ((runSpscExtFrom k initIdx.toUInt64 ops).core.tail -
      (runSpscExtFrom k initIdx.toUInt64 ops).core.head).toNat ≤ 2 ^ k := by
    have hstep := spsc_discard_refines_drop hk initIdx.toUInt64 ops 0
    have h0_eq : stepSpscExt (runSpscExtFrom k initIdx.toUInt64 ops) (.discard 0) =
        runSpscExtFrom k initIdx.toUInt64 ops := rfl
    have h0_m : stepExtList (runExtListModel (1 <<< k) ops) (.discard 0) =
        runExtListModel (1 <<< k) ops := by simp [stepExtList]
    have hr := hstep.2.2.2
    rw [h0_eq, h0_m] at hr
    rw [hr.1.1]; exact hr.1.2.1
  dsimp only
  rw [← hproj]
  dsimp only [projExtRing, projRing]
  rw [u64_toUInt32_sub_toNat (by omega)]
  rcases href with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨h1, h2, h3, h4, h5, h6, hcons, h7, h8, h9⟩

end VerifiedRingbuf.IndexEpoch
