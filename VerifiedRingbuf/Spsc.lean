/-
  VerifiedRingbuf.Spsc
  Machine-checked Lean 4 specification and proofs for a fixed-width UInt64
  wrapping Single-Producer Single-Consumer (SPSC) lock-free ring buffer.
-/
import VerifiedRingbuf.BitVecLemmas

namespace VerifiedRingbuf.Spsc

open VerifiedRingbuf.BitVecLemmas

/-- Abstract ghost state for an SPSC ring buffer of capacity `2^k` (`1 ≤ k ≤ 31`). -/
structure SpscState (k : Nat) (α : Type) where
  hk     : 1 ≤ k ∧ k ≤ 31
  head   : UInt64
  tail   : UInt64
  ghostQ : List α

/-- Power-of-two capacity `2^k` as a `UInt64`. -/
def cap64 (k : Nat) : UInt64 := (1 : UInt64) <<< k.toUInt64

/-- Bitmask `2^k - 1` for indexing into a `2^k`-slot power-of-two ring. -/
def mask64 (k : Nat) : UInt64 := cap64 k - 1

private theorem two_pow_lt_u64_size {k : Nat} (hk : k ≤ 31) : 2 ^ k < UInt64.size := by
  have h1 : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hk
  have h2 : 2 ^ 31 < UInt64.size := by decide
  omega

theorem cap64_toNat {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) : (cap64 k).toNat = 2 ^ k := by
  have hk64 : k % 64 = k := Nat.mod_eq_of_lt (by omega)
  have hkSize : k % UInt64.size = k := Nat.mod_eq_of_lt (by
    have : 31 < UInt64.size := by decide
    omega)
  have hlt : 2 ^ k < UInt64.size := two_pow_lt_u64_size hk.2
  simp [cap64, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat, hkSize, hk64, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt hlt

theorem mask64_toNat {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) : (mask64 k).toNat = 2 ^ k - 1 := by
  have hcap : (cap64 k).toNat = 2 ^ k := cap64_toNat hk
  have hpos : 1 ≤ (cap64 k).toNat := by rw [hcap]; exact Nat.two_pow_pos k
  rw [mask64, UInt64.toNat_sub_of_le (cap64 k) 1 (by
    change (1 : UInt64).toNat ≤ (cap64 k).toNat; simpa using hpos), hcap]
  rfl

private theorem and_mask64_toNat {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) (x : UInt64) :
    (x &&& mask64 k).toNat = x.toNat % 2 ^ k := by
  rw [UInt64.toNat_and, mask64_toNat hk]
  exact nat_and_two_pow_sub_one x.toNat k

private theorem mod_u64_mod_cap {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) (n : Nat) :
    (n % UInt64.size) % 2 ^ k = n % 2 ^ k := by
  have hdvd : 2 ^ k ∣ UInt64.size := by
    change 2 ^ k ∣ 2 ^ 64
    exact Nat.pow_dvd_pow 2 (by omega)
  exact Nat.mod_mod_of_dvd n hdvd

private theorem add_and_mask64_toNat {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31) (a b : UInt64) :
    ((a + b) &&& mask64 k).toNat = (a.toNat + b.toNat) % 2 ^ k := by
  rw [and_mask64_toNat hk, UInt64.toNat_add]
  exact mod_u64_mod_cap hk (a.toNat + b.toNat)

/-- Discharges Rust `UnsafeCell` non-aliasing across arbitrary `2^64` `UInt64` wrap-around.
    Note: `_hlen` matches the canonical specification signature; the proof holds unconditionally
    for any ghost queue whenever `(s.tail - s.head) < cap64 k`. -/
theorem spsc_producer_slot_disjoint {k : Nat} {α : Type} (s : SpscState k α)
    (_hlen : (s.tail - s.head).toNat = s.ghostQ.length)
    (hnotfull : (s.tail - s.head) < cap64 k)
    (i : Nat) (hi : i < (s.tail - s.head).toNat) :
    (s.tail &&& mask64 k) ≠ ((s.head + i.toUInt64) &&& mask64 k) := by
  intro heq
  have htonat := congrArg UInt64.toNat heq
  have htail_eq : s.tail = s.head + (s.tail - s.head) := (u64_add_sub_cancel s.head s.tail).symm
  rw [htail_eq, add_and_mask64_toNat s.hk, add_and_mask64_toNat s.hk] at htonat
  have hd_lt : (s.tail - s.head).toNat < 2 ^ k := by
    have hlt : (s.tail - s.head).toNat < (cap64 k).toNat := hnotfull
    rwa [cap64_toNat s.hk] at hlt
  have hi_lt_size : i < UInt64.size := Nat.lt_trans (Nat.lt_trans hi hd_lt) (two_pow_lt_u64_size s.hk.2)
  have hi_toNat : i.toUInt64.toNat = i := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hi_lt_size]
  rw [hi_toNat] at htonat
  exact mod_add_ne_of_lt hi hd_lt htonat

/-- Discharges `push_slice` batch writes: every new slot `tail + j` is disjoint from every
    live slot `head + i` and from every other batch slot `tail + j'`. -/
theorem spsc_producer_batch_disjoint {k : Nat} {α : Type} (s : SpscState k α) (n : Nat)
    (hfit : (s.tail - s.head).toNat + n ≤ 2 ^ k) :
    (∀ j < n, ∀ i < (s.tail - s.head).toNat,
      ((s.tail + j.toUInt64) &&& mask64 k) ≠ ((s.head + i.toUInt64) &&& mask64 k)) ∧
    (∀ j1 j2, j1 < j2 → j2 < n →
      ((s.tail + j1.toUInt64) &&& mask64 k) ≠ ((s.tail + j2.toUInt64) &&& mask64 k)) := by
  have h2k_lt : 2 ^ k < UInt64.size := two_pow_lt_u64_size s.hk.2
  constructor
  · intro j hj i hi heq
    have htonat := congrArg UInt64.toNat heq
    have htail_eq : s.tail = s.head + (s.tail - s.head) := (u64_add_sub_cancel s.head s.tail).symm
    rw [htail_eq, add_and_mask64_toNat s.hk, add_and_mask64_toNat s.hk,
        UInt64.toNat_add, Nat.add_mod, mod_u64_mod_cap s.hk, ← Nat.add_mod] at htonat
    have hj_toNat : j.toUInt64.toNat = j := by
      simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < UInt64.size)]
    have hi_toNat : i.toUInt64.toNat = i := by
      simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < UInt64.size)]
    rw [hj_toNat, hi_toNat, Nat.add_assoc] at htonat
    exact mod_add_ne_of_lt (by omega : i < (s.tail - s.head).toNat + j) (by omega) htonat
  · intro j1 j2 hj12 hj2 heq
    have htonat := congrArg UInt64.toNat heq
    rw [add_and_mask64_toNat s.hk, add_and_mask64_toNat s.hk] at htonat
    have hj1_toNat : j1.toUInt64.toNat = j1 := by
      simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j1 < UInt64.size)]
    have hj2_toNat : j2.toUInt64.toNat = j2 := by
      simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j2 < UInt64.size)]
    rw [hj1_toNat, hj2_toNat] at htonat
    exact mod_add_ne_of_lt hj12 (by omega) htonat.symm

/-- Power-of-two capacity `2^k` as a `UInt32` for 32-bit embedded targets (`AtomicU32`). -/
def cap32 (k : Nat) : UInt32 := (1 : UInt32) <<< k.toUInt32

/-- Bitmask `2^k - 1` as a `UInt32` for 32-bit embedded targets (`AtomicU32`). -/
def mask32 (k : Nat) : UInt32 := cap32 k - 1

/-- Discharges 32-bit embedded targets (`AtomicU32` on `thumbv7em-none-eabihf`):
    for `1 ≤ k ≤ 31`, `2^k` divides `2^32`, so wrapping `UInt32` slot indexing is disjoint
    across arbitrary `u32::MAX -> 0` wrap-around with zero spinlocks. -/
theorem spsc_producer_slot_disjoint_u32 {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31)
    (head tail : UInt32) (hnotfull : (tail - head) < cap32 k)
    (i : Nat) (hi : i < (tail - head).toNat) :
    (tail &&& mask32 k) ≠ ((head + i.toUInt32) &&& mask32 k) := by
  have h2k_lt32 : 2 ^ k < UInt32.size := by
    have h1 : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hk.2
    have h2 : 2 ^ 31 < UInt32.size := by decide
    omega
  have hcap32 : (cap32 k).toNat = 2 ^ k := by
    have hk32 : k % 32 = k := Nat.mod_eq_of_lt (by omega)
    have hkSize : k % UInt32.size = k := Nat.mod_eq_of_lt (by
      have : 31 < UInt32.size := by decide
      omega)
    simp [cap32, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat, hkSize, hk32, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt h2k_lt32
  have hmask32 : (mask32 k).toNat = 2 ^ k - 1 := by
    have hpos : 1 ≤ (cap32 k).toNat := by rw [hcap32]; exact Nat.two_pow_pos k
    rw [mask32, UInt32.toNat_sub_of_le (cap32 k) 1 (by
      change (1 : UInt32).toNat ≤ (cap32 k).toNat; simpa using hpos), hcap32]
    rfl
  have hand32 : ∀ x : UInt32, (x &&& mask32 k).toNat = x.toNat % 2 ^ k := fun x => by
    rw [UInt32.toNat_and, hmask32]; exact nat_and_two_pow_sub_one x.toNat k
  have hmod32 : ∀ n : Nat, (n % UInt32.size) % 2 ^ k = n % 2 ^ k := fun n => by
    have hdvd : 2 ^ k ∣ UInt32.size := by
      change 2 ^ k ∣ 2 ^ 32; exact Nat.pow_dvd_pow 2 (by omega)
    exact Nat.mod_mod_of_dvd n hdvd
  have htail_eq : tail = head + (tail - head) := by
    apply UInt32.eq_of_toBitVec_eq
    change tail.toBitVec = head.toBitVec + (tail.toBitVec - head.toBitVec)
    bv_omega
  intro heq
  have htonat := congrArg UInt32.toNat heq
  rw [htail_eq, hand32, hand32, UInt32.toNat_add, UInt32.toNat_add, hmod32, hmod32] at htonat
  have hd_lt : (tail - head).toNat < 2 ^ k := by
    have hlt : (tail - head).toNat < (cap32 k).toNat := hnotfull
    rwa [hcap32] at hlt
  have hi_toNat : i.toUInt32.toNat = i := by
    have hi_lt : i < UInt32.size := Nat.lt_trans (Nat.lt_trans hi hd_lt) h2k_lt32
    simp [Nat.toUInt32, UInt32.toNat_ofNat, Nat.mod_eq_of_lt hi_lt]
  rw [hi_toNat] at htonat
  exact mod_add_ne_of_lt hi hd_lt htonat

/-- Operations on an SPSC queue, covering single-element and batch slice endpoints. -/
inductive SpscOp (α : Type) where
  | push (val : α)
  | pop
  | pushSlice (vals : List α)
  | popSlice (count : Nat)
  deriving Repr, DecidableEq

/-- Executable masked-slot ring state with wrapping `UInt64` indices. -/
structure SpscRing (k : Nat) (α : Type) where
  head   : UInt64
  tail   : UInt64
  slots  : Nat → Option α
  popped : List (Option α)

/-- Reference bounded-capacity FIFO list model. -/
structure ListModel (cap : Nat) (α : Type) where
  queue  : List α
  popped : List (Option α)

/-- Single element push on the masked `UInt64` ring. -/
def stepPushSpsc {k : Nat} {α : Type} (r : SpscRing k α) (v : α) : SpscRing k α :=
  if r.tail - r.head < cap64 k then
    let idx := (r.tail &&& mask64 k).toNat
    { r with
      tail  := r.tail + 1
      slots := fun p => if p = idx then some v else r.slots p }
  else r

/-- Single element pop on the masked `UInt64` ring. -/
def stepPopSpsc {k : Nat} {α : Type} (r : SpscRing k α) : SpscRing k α :=
  if r.head = r.tail then { r with popped := r.popped ++ [none] }
  else
    let idx := (r.head &&& mask64 k).toNat
    { r with head := r.head + 1, popped := r.popped ++ [r.slots idx] }

/-- Single operation step on the masked `UInt64` ring (single-element + batch slice ops). -/
def stepSpsc {k : Nat} {α : Type} (r : SpscRing k α) : SpscOp α → SpscRing k α
  | .push v => stepPushSpsc r v
  | .pop => stepPopSpsc r
  | .pushSlice vals =>
    let free := (cap64 k).toNat - (r.tail - r.head).toNat
    (vals.take free).foldl stepPushSpsc r
  | .popSlice count =>
    let n := min count (r.tail - r.head).toNat
    (List.replicate n ()).foldl (fun acc _ => stepPopSpsc acc) r

/-- Single element push on the bounded FIFO list model. -/
def stepPushList {cap : Nat} {α : Type} (m : ListModel cap α) (v : α) : ListModel cap α :=
  if m.queue.length < cap then { m with queue := m.queue ++ [v] } else m

/-- Single element pop on the bounded FIFO list model. -/
def stepPopList {cap : Nat} {α : Type} (m : ListModel cap α) : ListModel cap α :=
  match m.queue with
  | []      => { m with popped := m.popped ++ [none] }
  | x :: xs => { queue := xs, popped := m.popped ++ [some x] }

/-- Single operation step on the bounded FIFO list model (single-element + batch slice ops). -/
def stepList {cap : Nat} {α : Type} (m : ListModel cap α) : SpscOp α → ListModel cap α
  | .push v => stepPushList m v
  | .pop => stepPopList m
  | .pushSlice vals =>
    let free := cap - m.queue.length
    (vals.take free).foldl stepPushList m
  | .popSlice count =>
    let n := min count m.queue.length
    (List.replicate n ()).foldl (fun acc _ => stepPopList acc) m

/-- Execute a trace from an arbitrary wrapping initial index `initIdx`. -/
def runSpscFrom (k : Nat) {α : Type} (initIdx : UInt64) (ops : List (SpscOp α)) : SpscRing k α :=
  ops.foldl stepSpsc { head := initIdx, tail := initIdx, slots := fun _ => none, popped := [] }

/-- Execute a trace starting from index `0`. -/
def runSpsc (k : Nat) {α : Type} (ops : List (SpscOp α)) : SpscRing k α :=
  runSpscFrom k 0 ops

/-- Execute a trace on the reference bounded FIFO list model. -/
def runListModel (cap : Nat) {α : Type} (ops : List (SpscOp α)) : ListModel cap α :=
  ops.foldl stepList { queue := [], popped := [] }

private def RingRefines {k : Nat} {α : Type} (r : SpscRing k α) (m : ListModel (1 <<< k) α) : Prop :=
  (r.tail - r.head).toNat = m.queue.length ∧
  m.queue.length ≤ 2 ^ k ∧
  r.popped = m.popped ∧
  ∀ (i : Nat) (hi : i < m.queue.length),
    r.slots ((r.head + i.toUInt64 &&& mask64 k).toNat) = some (m.queue[i]'hi)

private theorem stepPush_preserves_refines {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscRing k α) (m : ListModel (1 <<< k) α) (v : α) (hinv : RingRefines r m) :
    RingRefines (stepPushSpsc r v) (stepPushList m v) := by
  rcases hinv with ⟨hlen, hle, hpop, hslots⟩
  have hcap_nat : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
  have hcap64 : (cap64 k).toNat = 2 ^ k := cap64_toNat hk
  have h2k_lt : 2 ^ k < UInt64.size := two_pow_lt_u64_size hk.2
  simp only [stepPushSpsc, stepPushList]
  have hcond : (r.tail - r.head < cap64 k) ↔ (m.queue.length < 1 <<< k) := by
    constructor <;> intro h
    · have h1 : (r.tail - r.head).toNat < (cap64 k).toNat := h; omega
    · change (r.tail - r.head).toNat < (cap64 k).toNat; omega
  by_cases hlt : r.tail - r.head < cap64 k
  · have hltM : m.queue.length < 1 <<< k := hcond.mp hlt
    simp only [hlt, hltM, ↓reduceIte]
    have hlt_nat : (r.tail - r.head).toNat < 2 ^ k := by
      have h' : (r.tail - r.head).toNat < (cap64 k).toNat := hlt; omega
    refine ⟨?_, ?_, hpop, ?_⟩
    · dsimp only; rw [u64_sub_add_one_toNat (by omega), hlen, List.length_append]; rfl
    · dsimp only; rw [List.length_append]; simp; omega
    · intro i hi
      dsimp only at hi ⊢
      have hi' : i < m.queue.length + 1 := by simpa [List.length_append] using hi
      by_cases hilt : i < m.queue.length
      · have hdisj : (r.tail &&& mask64 k) ≠ ((r.head + i.toUInt64) &&& mask64 k) :=
          spsc_producer_slot_disjoint ⟨hk, r.head, r.tail, m.queue⟩ hlen hlt i (by
            change i < (r.tail - r.head).toNat; omega)
        have hne_idx : (r.head + i.toUInt64 &&& mask64 k).toNat ≠ (r.tail &&& mask64 k).toNat :=
          fun heq => hdisj (u64_eq_of_toNat_eq heq.symm)
        simp only [hne_idx, ↓reduceIte]
        rw [hslots i hilt, List.getElem_append_left hilt]
      · have hieq : i = m.queue.length := by omega
        subst hieq
        have hid : r.head + m.queue.length.toUInt64 = r.tail := by
          have hconv : m.queue.length.toUInt64 = r.tail - r.head := by
            apply u64_eq_of_toNat_eq
            have : m.queue.length < UInt64.size := by omega
            simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt this, hlen]
          rw [hconv]; exact u64_add_sub_cancel r.head r.tail
        rw [hid]; simp [List.getElem_append_right (Nat.le_refl _)]
  · have hnotM : ¬ (m.queue.length < 1 <<< k) := fun h => hlt (hcond.mpr h)
    simp only [hlt, hnotM, ↓reduceIte]
    exact ⟨hlen, hle, hpop, hslots⟩

private theorem stepPop_preserves_refines {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscRing k α) (m : ListModel (1 <<< k) α) (hinv : RingRefines r m) :
    RingRefines (stepPopSpsc r) (stepPopList m) := by
  rcases hinv with ⟨hlen, hle, hpop, hslots⟩
  have h2k_lt : 2 ^ k < UInt64.size := two_pow_lt_u64_size hk.2
  simp only [stepPopSpsc, stepPopList]
  cases hq : m.queue with
  | nil =>
    have heq : r.head = r.tail := by
      have hsub0 : r.tail - r.head = 0 := u64_eq_of_toNat_eq (by rw [hlen, hq]; rfl)
      have hc := u64_add_sub_cancel r.head r.tail
      rw [hsub0, u64_add_zero] at hc; exact hc
    simp only [heq, ↓reduceIte]
    refine ⟨by dsimp only; rw [u64_sub_self]; rfl, by simp, by dsimp only; rw [hpop], fun _ hi => nomatch hi⟩
  | cons x xs =>
    have hne : r.head ≠ r.tail := by
      intro heq; rw [heq, u64_sub_self] at hlen; rw [hq] at hlen; simp at hlen
    simp only [hne, ↓reduceIte]
    have hhead_slot : r.slots ((r.head &&& mask64 k).toNat) = some x := by
      have h0 := hslots 0 (by rw [hq]; simp)
      have hz : r.head + (0 : Nat).toUInt64 = r.head := u64_add_zero r.head
      rw [hz] at h0; simpa [hq] using h0
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only; rw [u64_sub_inc_head_toNat hne, hlen, hq]; simp
    · dsimp only; rw [hq] at hle; simp at hle; omega
    · dsimp only; rw [hpop, hhead_slot]
    · intro i hi
      dsimp only at hi ⊢
      have hi1 : i + 1 < m.queue.length := by rw [hq]; simp; exact hi
      have hidx : (r.head + 1) + i.toUInt64 = r.head + (i + 1).toUInt64 :=
        u64_add_one_add_nat r.head i (by omega)
      rw [hidx]
      have hs := hslots (i + 1) hi1
      simpa [hq] using hs

private theorem foldl_push_preserves_refines {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (vs : List α) (r : SpscRing k α) (m : ListModel (1 <<< k) α) (hinv : RingRefines r m) :
    RingRefines (vs.foldl stepPushSpsc r) (vs.foldl stepPushList m) := by
  induction vs generalizing r m with
  | nil => exact hinv
  | cons v rest ih => exact ih _ _ (stepPush_preserves_refines hk r m v hinv)

private theorem foldl_pop_preserves_refines {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (ts : List Unit) (r : SpscRing k α) (m : ListModel (1 <<< k) α) (hinv : RingRefines r m) :
    RingRefines (ts.foldl (fun acc _ => stepPopSpsc acc) r)
      (ts.foldl (fun acc _ => stepPopList acc) m) := by
  induction ts generalizing r m with
  | nil => exact hinv
  | cons _ rest ih => exact ih _ _ (stepPop_preserves_refines hk r m hinv)

private theorem step_preserves_refines {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscRing k α) (m : ListModel (1 <<< k) α) (op : SpscOp α)
    (hinv : RingRefines r m) :
    RingRefines (stepSpsc r op) (stepList m op) := by
  cases op with
  | push v => exact stepPush_preserves_refines hk r m v hinv
  | pop => exact stepPop_preserves_refines hk r m hinv
  | pushSlice vals =>
    simp only [stepSpsc, stepList]
    have hcap_eq : (cap64 k).toNat = 1 <<< k := by rw [cap64_toNat hk]; simp [Nat.shiftLeft_eq]
    rw [hcap_eq, hinv.1]
    exact foldl_push_preserves_refines hk _ r m hinv
  | popSlice count =>
    simp only [stepSpsc, stepList]
    rw [hinv.1]
    exact foldl_pop_preserves_refines hk _ r m hinv

/-- FIFO refinement starting from any arbitrary `UInt64` wrap-around index `initIdx`. -/
theorem spsc_fifo_refinement_from {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (initIdx : UInt64) (ops : List (SpscOp α)) :
    (runSpscFrom k initIdx ops).popped = (runListModel (1 <<< k) ops).popped := by
  suffices h : ∀ (r : SpscRing k α) (m : ListModel (1 <<< k) α) (l : List (SpscOp α)),
      RingRefines r m → RingRefines (l.foldl stepSpsc r) (l.foldl stepList m) by
    have h0 : RingRefines
        ({ head := initIdx, tail := initIdx, slots := fun _ => none, popped := [] } : SpscRing k α)
        ({ queue := [], popped := [] } : ListModel (1 <<< k) α) :=
      ⟨by rw [u64_sub_self]; rfl, Nat.zero_le _, rfl, fun _ hi => nomatch hi⟩
    exact (h _ _ ops h0).2.2.1
  intro r m l
  induction l generalizing r m with
  | nil => intro hinv; exact hinv
  | cons op rest ih =>
    intro hinv
    exact ih (stepSpsc r op) (stepList m op) (step_preserves_refines hk r m op hinv)

/-- FIFO refinement: popped elements equal exact prefix of pushed elements across wrap-around. -/
theorem spsc_fifo_refinement {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31) (ops : List (SpscOp α)) :
    (runSpsc k ops).popped = (runListModel (1 <<< k) ops).popped :=
  spsc_fifo_refinement_from hk 0 ops

/-- Two-segment physical slice decomposition `(start, seg1, seg2)` for `n` contiguous
    logical elements starting at wrapping index `idx` in a `2^k`-slot power-of-two ring. -/
def twoSegSplit (k : Nat) (idx : UInt64) (n : Nat) : Nat × Nat × Nat :=
  let start := (idx &&& mask64 k).toNat
  let firstCap := 2 ^ k - start
  let seg1 := min n firstCap
  let seg2 := n - seg1
  (start, seg1, seg2)

/-- Writes a contiguous slice `vs` into physical slots `[base, base + vs.length)`. -/
def writeContiguous {α : Type} (slots : Nat → Option α) (base : Nat) : List α → (Nat → Option α)
  | [] => slots
  | v :: rest =>
    let slots' := fun p => if p = base then some v else slots p
    writeContiguous slots' (base + 1) rest

/-- Reads `len` contiguous physical slots `[base, base + len)` in FIFO order. -/
def readContiguous {α : Type} (slots : Nat → Option α) (base : Nat) : Nat → List (Option α)
  | 0 => []
  | len + 1 => slots base :: readContiguous slots (base + 1) len

/-- Two-segment bulk push matching `ptr::copy_nonoverlapping` across wrap-around. -/
def stepPushTwoSeg {k : Nat} {α : Type} (r : SpscRing k α) (vals : List α) : SpscRing k α :=
  let free := (cap64 k).toNat - (r.tail - r.head).toNat
  let toWrite := vals.take free
  let n := toWrite.length
  let (start, seg1, _seg2) := twoSegSplit k r.tail n
  let seg1Vals := toWrite.take seg1
  let seg2Vals := toWrite.drop seg1
  let slots1 := writeContiguous r.slots start seg1Vals
  let slots2 := writeContiguous slots1 0 seg2Vals
  { r with
    tail := r.tail + n.toUInt64
    slots := slots2 }

/-- Two-segment bulk pop matching `ptr::copy_nonoverlapping` across wrap-around. -/
def stepPopTwoSeg {k : Nat} {α : Type} (r : SpscRing k α) (count : Nat) : SpscRing k α :=
  let n := min count (r.tail - r.head).toNat
  let (start, seg1, seg2) := twoSegSplit k r.head n
  let out1 := readContiguous r.slots start seg1
  let out2 := readContiguous r.slots 0 seg2
  { r with
    head := r.head + n.toUInt64
    popped := r.popped ++ out1 ++ out2 }

/-- Discharges in-bounds `ptr::copy_nonoverlapping` and `slice::from_raw_parts(_mut)` for
    both physical segments returned by `twoSegSplit`. -/
theorem spsc_two_segment_bounds {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31)
    (idx : UInt64) (n : Nat) (hn : n ≤ 2 ^ k) :
    let (start, seg1, seg2) := twoSegSplit k idx n
    start < 2 ^ k ∧
    start + seg1 ≤ 2 ^ k ∧
    seg2 ≤ start ∧
    seg1 + seg2 = n := by
  dsimp only [twoSegSplit]
  have hstart : (idx &&& mask64 k).toNat < 2 ^ k := by
    rw [and_mask64_toNat hk]
    exact Nat.mod_lt _ (Nat.two_pow_pos k)
  omega

/-- Discharges that physical offsets `start + j` (segment 1) and `j` (segment 2) equal the
    masked wrapping index `(idx + offset) & MASK` across `u64::MAX -> 0` wrap-around. -/
theorem spsc_two_segment_index_bijection {k : Nat} (hk : 1 ≤ k ∧ k ≤ 31)
    (idx : UInt64) (n : Nat) (hn : n ≤ 2 ^ k) :
    let (start, seg1, seg2) := twoSegSplit k idx n
    (∀ j < seg1, ((idx + j.toUInt64) &&& mask64 k).toNat = start + j) ∧
    (∀ j < seg2, ((idx + (seg1 + j).toUInt64) &&& mask64 k).toNat = j) := by
  have hb := spsc_two_segment_bounds hk idx n hn
  have h2k_lt : 2 ^ k < UInt64.size := two_pow_lt_u64_size hk.2
  dsimp only [twoSegSplit] at hb ⊢
  rcases hb with ⟨hstart, hseg1, hseg2, hsum⟩
  have hmod_start : idx.toNat % 2 ^ k = (idx &&& mask64 k).toNat := (and_mask64_toNat hk idx).symm
  constructor
  · intro j hj
    have hj_toNat : j.toUInt64.toNat = j := by
      simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < UInt64.size)]
    rw [add_and_mask64_toNat hk, hj_toNat]
    rw [Nat.add_mod, hmod_start, Nat.mod_eq_of_lt (by omega : j < 2 ^ k)]
    exact Nat.mod_eq_of_lt (by omega)
  · intro j hj
    let seg1 := min n (2 ^ k - (idx &&& mask64 k).toNat)
    have hsg_toNat : (seg1 + j).toUInt64.toNat = seg1 + j := by
      simp [Nat.toUInt64, UInt64.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : seg1 + j < UInt64.size)]
    change ((idx + (seg1 + j).toUInt64) &&& mask64 k).toNat = j
    rw [add_and_mask64_toNat hk, hsg_toNat]
    have hseg1_eq : (idx &&& mask64 k).toNat + seg1 = 2 ^ k := by omega
    rw [Nat.add_mod, hmod_start, Nat.mod_eq_of_lt (by omega : seg1 + j < 2 ^ k),
      ← Nat.add_assoc, hseg1_eq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)

/-- Discharges `WriteGrant`/`push_slice` and `ReadGrant`/`pop_slice` non-aliasing:
    within each endpoint the two segments are disjoint, and every producer write slot
    across both segments is disjoint from every live consumer read slot across both segments. -/
theorem spsc_two_segment_disjoint_from_live {k : Nat} {α : Type} (s : SpscState k α)
    (w r : Nat) (hw : (s.tail - s.head).toNat + w ≤ 2 ^ k)
    (hr : r ≤ (s.tail - s.head).toNat) :
    let (wStart, w1, w2) := twoSegSplit k s.tail w
    let (rStart, r1, r2) := twoSegSplit k s.head r
    (∀ j1 < w1, ∀ j2 < w2, wStart + j1 ≠ j2) ∧
    (∀ i1 < r1, ∀ i2 < r2, rStart + i1 ≠ i2) ∧
    (∀ j < w1, ∀ i < r1, wStart + j ≠ rStart + i) ∧
    (∀ j < w1, ∀ i < r2, wStart + j ≠ i) ∧
    (∀ j < w2, ∀ i < r1, j ≠ rStart + i) ∧
    (∀ j < w2, ∀ i < r2, j ≠ i) := by
  have hw_le : w ≤ 2 ^ k := by omega
  have hr_le : r ≤ 2 ^ k := by omega
  have hwb := spsc_two_segment_bounds s.hk s.tail w hw_le
  have hrb := spsc_two_segment_bounds s.hk s.head r hr_le
  have hwbij := spsc_two_segment_index_bijection s.hk s.tail w hw_le
  have hrbij := spsc_two_segment_index_bijection s.hk s.head r hr_le
  have hbatch := (spsc_producer_batch_disjoint s w hw).1
  dsimp only [twoSegSplit] at hwb hrb hwbij hrbij ⊢
  rcases hwb with ⟨hwStart, hw1, hw2, hwSum⟩
  rcases hrb with ⟨hrStart, hr1, hr2, hrSum⟩
  rcases hwbij with ⟨hwBij1, hwBij2⟩
  rcases hrbij with ⟨hrBij1, hrBij2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j1 hj1 j2 hj2; omega
  · intro i1 hi1 i2 hi2; omega
  · intro j hj i hi heq
    have hneq := hbatch j (by omega) i (by omega)
    apply hneq
    apply u64_eq_of_toNat_eq
    rw [hwBij1 j hj, hrBij1 i hi, heq]
  · intro j hj i hi heq
    have hneq := hbatch j (by omega) (min r (2 ^ k - (s.head &&& mask64 k).toNat) + i) (by omega)
    apply hneq
    apply u64_eq_of_toNat_eq
    rw [hwBij1 j hj, hrBij2 i hi, heq]
  · intro j hj i hi heq
    have hneq := hbatch (min w (2 ^ k - (s.tail &&& mask64 k).toNat) + j) (by omega) i (by omega)
    apply hneq
    apply u64_eq_of_toNat_eq
    rw [hwBij2 j hj, hrBij1 i hi, heq]
  · intro j hj i hi heq
    have hneq := hbatch (min w (2 ^ k - (s.tail &&& mask64 k).toNat) + j) (by omega)
      (min r (2 ^ k - (s.head &&& mask64 k).toNat) + i) (by omega)
    apply hneq
    apply u64_eq_of_toNat_eq
    rw [hwBij2 j hj, hrBij2 i hi, heq]

private theorem u64_add_nat_add (a : UInt64) (m n : Nat) (hmn : m + n < UInt64.size) :
    (a + m.toUInt64) + n.toUInt64 = a + (m + n).toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  have hm : m < UInt64.size := by omega
  have hn : n < UInt64.size := by omega
  change (a.toBitVec + BitVec.ofNat 64 m) + BitVec.ofNat 64 n =
    a.toBitVec + BitVec.ofNat 64 (m + n)
  bv_omega

private theorem nat_toUInt64_zero : (0 : Nat).toUInt64 = 0 := rfl

private theorem replicate_add_unit (a b : Nat) :
    List.replicate (a + b) () = List.replicate a () ++ List.replicate b () := by
  induction a with
  | zero => simp
  | succ m ih =>
    have h : m + 1 + b = (m + b) + 1 := by omega
    rw [h, List.replicate_succ, ih, List.replicate_succ, List.cons_append]

private theorem foldl_stepPush_contiguous {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (vs : List α) (r : SpscRing k α) (base : Nat)
    (hfit : (r.tail - r.head).toNat + vs.length ≤ 2 ^ k)
    (hidx : ∀ j < vs.length, ((r.tail + j.toUInt64) &&& mask64 k).toNat = base + j) :
    vs.foldl stepPushSpsc r =
      { r with
        tail := r.tail + vs.length.toUInt64
        slots := writeContiguous r.slots base vs } := by
  have h2k_lt : 2 ^ k < UInt64.size := two_pow_lt_u64_size hk.2
  induction vs generalizing r base with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, writeContiguous, nat_toUInt64_zero, u64_add_zero]
  | cons v rest ih =>
    have hlt_nat : (r.tail - r.head).toNat < 2 ^ k := by simp at hfit; omega
    have hlt : r.tail - r.head < cap64 k := by
      change (r.tail - r.head).toNat < (cap64 k).toNat
      rw [cap64_toNat hk]; exact hlt_nat
    have h0 : (r.tail &&& mask64 k).toNat = base := by
      have hh := hidx 0 (by simp)
      rw [nat_toUInt64_zero, u64_add_zero, Nat.add_zero] at hh
      exact hh
    let r1 : SpscRing k α :=
      { r with
        tail := r.tail + 1
        slots := fun p => if p = base then some v else r.slots p }
    have hstep : stepPushSpsc r v = r1 := by
      simp [stepPushSpsc, hlt, h0, r1]
    rw [List.foldl_cons, hstep]
    have hfit1 : (r1.tail - r1.head).toNat + rest.length ≤ 2 ^ k := by
      dsimp only [r1]
      rw [u64_sub_add_one_toNat (by omega)]
      simp at hfit; omega
    have hidx1 : ∀ j < rest.length, ((r1.tail + j.toUInt64) &&& mask64 k).toNat = (base + 1) + j := by
      intro j hj
      dsimp only [r1]
      have hj1 : j + 1 < (v :: rest).length := by simp; omega
      have hlen_lt : rest.length < 2 ^ k := by simp at hfit; omega
      rw [u64_add_one_add_nat r.tail j (by omega)]
      have hh := hidx (j + 1) hj1
      omega
    have hrec := ih r1 (base + 1) hfit1 hidx1
    dsimp only [r1] at hrec
    rw [hrec]
    have hlen_lt : rest.length + 1 < UInt64.size := by simp at hfit; omega
    have htail_eq : (r.tail + 1) + rest.length.toUInt64 = r.tail + (v :: rest).length.toUInt64 := by
      simpa [List.length_cons] using u64_add_one_add_nat r.tail rest.length hlen_lt
    simp [writeContiguous, htail_eq]

private theorem foldl_stepPop_contiguous {k : Nat} {α : Type}
    (len : Nat) (r : SpscRing k α) (base : Nat)
    (hle : len ≤ (r.tail - r.head).toNat)
    (hlen_lt : len < UInt64.size)
    (hidx : ∀ j < len, ((r.head + j.toUInt64) &&& mask64 k).toNat = base + j) :
    (List.replicate len ()).foldl (fun acc _ => stepPopSpsc acc) r =
      { r with
        head := r.head + len.toUInt64
        popped := r.popped ++ readContiguous r.slots base len } := by
  induction len generalizing r base with
  | zero =>
    simp only [List.replicate_zero, List.foldl_nil, readContiguous, List.append_nil,
      nat_toUInt64_zero, u64_add_zero]
  | succ m ih =>
    have hne : r.head ≠ r.tail := by
      intro heq
      rw [heq, u64_sub_self] at hle
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [h0] at hle
      omega
    have h0 : (r.head &&& mask64 k).toNat = base := by
      have hh := hidx 0 (by omega)
      rw [nat_toUInt64_zero, u64_add_zero, Nat.add_zero] at hh
      exact hh
    let r1 : SpscRing k α :=
      { r with head := r.head + 1, popped := r.popped ++ [r.slots base] }
    have hstep : stepPopSpsc r = r1 := by
      simp [stepPopSpsc, hne, h0, r1]
    rw [List.replicate_succ, List.foldl_cons, hstep]
    have hle1 : m ≤ (r1.tail - r1.head).toNat := by
      dsimp only [r1]
      rw [u64_sub_inc_head_toNat hne]
      omega
    have hidx1 : ∀ j < m, ((r1.head + j.toUInt64) &&& mask64 k).toNat = (base + 1) + j := by
      intro j hj
      dsimp only [r1]
      rw [u64_add_one_add_nat r.head j (by omega)]
      have hh := hidx (j + 1) (by omega)
      omega
    have hrec := ih r1 (base + 1) hle1 (by omega) hidx1
    dsimp only [r1] at hrec
    rw [hrec]
    have hhead_eq : (r.head + 1) + m.toUInt64 = r.head + (m + 1).toUInt64 :=
      u64_add_one_add_nat r.head m (by omega)
    simp [readContiguous, hhead_eq, List.append_assoc]

/-- Proves two-segment bulk copy (`stepPushTwoSeg` / `stepPopTwoSeg`) is state-identical to
    the single-element-folded `stepSpsc` `.pushSlice` / `.popSlice` specification, hence
    refines the bounded FIFO `ListModel` bit-for-bit. -/
theorem spsc_two_segment_push_pop_equiv {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscRing k α) (hle : (r.tail - r.head).toNat ≤ 2 ^ k)
    (vals : List α) (count : Nat) :
    stepPushTwoSeg r vals = stepSpsc r (.pushSlice vals) ∧
    stepPopTwoSeg r count = stepSpsc r (.popSlice count) := by
  have h2k_lt : 2 ^ k < UInt64.size := two_pow_lt_u64_size hk.2
  have hcap : (cap64 k).toNat = 2 ^ k := cap64_toNat hk
  constructor
  · -- Push equivalence
    simp only [stepPushTwoSeg, stepSpsc, twoSegSplit]
    let free := (cap64 k).toNat - (r.tail - r.head).toNat
    let toWrite := vals.take free
    let n := toWrite.length
    have hlen_le_free : toWrite.length ≤ free := List.length_take_le free vals
    have hn_le : n ≤ 2 ^ k := by omega
    have hfit_n : (r.tail - r.head).toNat + n ≤ 2 ^ k := by omega
    have hb := spsc_two_segment_bounds hk r.tail n hn_le
    have hbij := spsc_two_segment_index_bijection hk r.tail n hn_le
    dsimp only [twoSegSplit] at hb hbij
    let start := (r.tail &&& mask64 k).toNat
    let seg1 := min n (2 ^ k - start)
    let seg2 := n - seg1
    rcases hb with ⟨hstart, hseg1_b, hseg2_b, hsum⟩
    rcases hbij with ⟨hbij1, hbij2⟩
    have hlen1 : (toWrite.take seg1).length = seg1 := by
      rw [List.length_take]; omega
    have hlen2 : (toWrite.drop seg1).length = seg2 := by
      rw [List.length_drop]
    have hsplit : toWrite = toWrite.take seg1 ++ toWrite.drop seg1 :=
      (List.take_append_drop seg1 toWrite).symm
    change { r with
        tail := r.tail + n.toUInt64
        slots := writeContiguous (writeContiguous r.slots start (toWrite.take seg1)) 0 (toWrite.drop seg1) } =
      toWrite.foldl stepPushSpsc r
    have hfold : toWrite.foldl stepPushSpsc r =
        (toWrite.drop seg1).foldl stepPushSpsc ((toWrite.take seg1).foldl stepPushSpsc r) := by
      conv => lhs; rw [hsplit, List.foldl_append]
    rw [hfold]
    have h1 := foldl_stepPush_contiguous hk (toWrite.take seg1) r start
      (by rw [hlen1]; omega)
      (by intro j hj; rw [hlen1] at hj; exact hbij1 j hj)
    rw [h1, hlen1]
    let rMid : SpscRing k α :=
      { r with
        tail := r.tail + seg1.toUInt64
        slots := writeContiguous r.slots start (toWrite.take seg1) }
    have hmid_diff : (rMid.tail - rMid.head).toNat = (r.tail - r.head).toNat + seg1 := by
      dsimp only [rMid]
      have hsub_eq : (r.tail + seg1.toUInt64) - r.head = (r.tail - r.head) + seg1.toUInt64 := by
        apply UInt64.eq_of_toBitVec_eq
        change (r.tail.toBitVec + BitVec.ofNat 64 seg1) - r.head.toBitVec =
          (r.tail.toBitVec - r.head.toBitVec) + BitVec.ofNat 64 seg1
        bv_omega
      rw [hsub_eq, UInt64.toNat_add]
      have hseg1_le_n : seg1 ≤ n := Nat.min_le_left _ _
      have hseg1_lt : seg1 < UInt64.size := by omega
      have hseg1_toNat : seg1.toUInt64.toNat = seg1 := by
        simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hseg1_lt]
      rw [hseg1_toNat]
      have hsize : UInt64.size = 2 ^ 64 := rfl
      exact Nat.mod_eq_of_lt (by omega)
    have h2 := foldl_stepPush_contiguous hk (toWrite.drop seg1) rMid 0
      (by rw [hmid_diff, hlen2]; omega)
      (by
        intro j hj
        rw [hlen2] at hj
        dsimp only [rMid]
        rw [u64_add_nat_add r.tail seg1 j (by omega)]
        simpa using hbij2 j hj)
    dsimp only [rMid] at h2
    rw [h2, hlen2, u64_add_nat_add r.tail seg1 seg2 (by omega), hsum]
  · -- Pop equivalence
    simp only [stepPopTwoSeg, stepSpsc, twoSegSplit]
    let n := min count (r.tail - r.head).toNat
    have hn_le : n ≤ 2 ^ k := by omega
    have hb := spsc_two_segment_bounds hk r.head n hn_le
    have hbij := spsc_two_segment_index_bijection hk r.head n hn_le
    dsimp only [twoSegSplit] at hb hbij
    let start := (r.head &&& mask64 k).toNat
    let seg1 := min n (2 ^ k - start)
    let seg2 := n - seg1
    rcases hb with ⟨hstart, hseg1_b, hseg2_b, hsum⟩
    rcases hbij with ⟨hbij1, hbij2⟩
    have hrep : List.replicate n () = List.replicate seg1 () ++ List.replicate seg2 () := by
      rw [← replicate_add_unit, hsum]
    change { r with
        head := r.head + n.toUInt64
        popped := r.popped ++ readContiguous r.slots start seg1 ++ readContiguous r.slots 0 seg2 } =
      (List.replicate n ()).foldl (fun acc _ => stepPopSpsc acc) r
    have hfold : (List.replicate n ()).foldl (fun acc _ => stepPopSpsc acc) r =
        (List.replicate seg2 ()).foldl (fun acc _ => stepPopSpsc acc)
          ((List.replicate seg1 ()).foldl (fun acc _ => stepPopSpsc acc) r) := by
      conv => lhs; rw [hrep, List.foldl_append]
    rw [hfold]
    have h1 := foldl_stepPop_contiguous seg1 r start (by omega) (by omega) hbij1
    rw [h1]
    let rMid : SpscRing k α :=
      { r with
        head := r.head + seg1.toUInt64
        popped := r.popped ++ readContiguous r.slots start seg1 }
    have hmid_diff : (rMid.tail - rMid.head).toNat = (r.tail - r.head).toNat - seg1 := by
      dsimp only [rMid]
      have hsub_eq : r.tail - (r.head + seg1.toUInt64) = (r.tail - r.head) - seg1.toUInt64 := by
        apply UInt64.eq_of_toBitVec_eq
        change r.tail.toBitVec - (r.head.toBitVec + BitVec.ofNat 64 seg1) =
          (r.tail.toBitVec - r.head.toBitVec) - BitVec.ofNat 64 seg1
        bv_omega
      have hseg1_le_n : seg1 ≤ n := Nat.min_le_left _ _
      have hseg1_lt : seg1 < UInt64.size := by omega
      have hseg1_toNat : seg1.toUInt64.toNat = seg1 := by
        simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hseg1_lt]
      rw [hsub_eq, UInt64.toNat_sub_of_le (r.tail - r.head) seg1.toUInt64 (by
        change seg1.toUInt64.toNat ≤ (r.tail - r.head).toNat
        rw [hseg1_toNat]; omega), hseg1_toNat]
    have h2 := foldl_stepPop_contiguous seg2 rMid 0
      (by rw [hmid_diff]; omega)
      (by omega)
      (by
        intro j hj
        dsimp only [rMid]
        rw [u64_add_nat_add r.head seg1 j (by omega)]
        simpa using hbij2 j hj)
    dsimp only [rMid] at h2
    rw [h2, u64_add_nat_add r.head seg1 seg2 (by omega), hsum]

/-!
  Conservative v0.2.0 extension: `peek`, `peekSlice`, `discard`, explicit cache-refresh
  sampling for producer/consumer watermarks, watermark epoch resets, and element conservation.
  All v0.1.0 definitions (`SpscOp`, `SpscRing`, `ListModel`, `step*`, `run*`) above remain
  verbatim unchanged; `SpscExtRing` and `ExtListModel` extend them strictly by composition.
-/

/-- Extended SPSC operations built strictly by composition over v0.1.0 `SpscOp`. -/
inductive SpscExtOp (α : Type) where
  | base (op : SpscOp α)
  | peek
  | peekSlice (count : Nat)
  | discard (count : Nat)
  | availableSlots
  | readableLen
  | resetProdWatermark
  | resetConsWatermark
  deriving Repr, DecidableEq

/-- Extended masked-slot ring state wrapping untouched v0.1.0 `SpscRing` with exact
    endpoint cached indices, refresh-sampled watermarks, and element-conservation counters. -/
structure SpscExtRing (k : Nat) (α : Type) where
  core           : SpscRing k α
  prodCachedHead : UInt64
  consCachedTail : UInt64
  prodHwm        : Nat
  consHwm        : Nat
  trueHwm        : Nat
  pushedTotal    : Nat
  poppedTotal    : Nat
  discardedTotal : Nat
  fullRejections : Nat
  emptyPolls     : Nat
  peeked         : List (Option α)

/-- Extended reference bounded-capacity FIFO model wrapping untouched v0.1.0 `ListModel`. -/
structure ExtListModel (cap : Nat) (α : Type) where
  core           : ListModel cap α
  peeked         : List (Option α)
  trueHwm        : Nat
  pushedTotal    : Nat
  poppedTotal    : Nat
  discardedTotal : Nat

/-- Initial extended ring state seeded at an arbitrary wrapping index `initIdx`. -/
def initSpscExtRing (k : Nat) {α : Type} (initIdx : UInt64) : SpscExtRing k α :=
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

/-- Initial extended reference bounded-FIFO list model. -/
def initExtListModel (cap : Nat) {α : Type} : ExtListModel cap α :=
  { core := { queue := [], popped := [] }
    peeked := []
    trueHwm := 0
    pushedTotal := 0
    poppedTotal := 0
    discardedTotal := 0 }

/-- Extended single-element push with Acquire cache-refresh watermark sampling. -/
def stepExtPush {k : Nat} {α : Type} (r : SpscExtRing k α) (v : α) : SpscExtRing k α :=
  let tail := r.core.tail
  if tail - r.prodCachedHead = cap64 k then
    let ch' := r.core.head
    if tail - ch' = cap64 k then
      let occ := (tail - ch').toNat
      { r with
        prodCachedHead := ch'
        prodHwm := max r.prodHwm occ
        fullRejections := r.fullRejections + 1 }
    else
      let core' := stepPushSpsc r.core v
      let occ := (core'.tail - ch').toNat
      let trueLen := (core'.tail - core'.head).toNat
      { r with
        core := core'
        prodCachedHead := ch'
        prodHwm := max r.prodHwm occ
        trueHwm := max r.trueHwm trueLen
        pushedTotal := r.pushedTotal + 1 }
  else
    let core' := stepPushSpsc r.core v
    let trueLen := (core'.tail - core'.head).toNat
    { r with
      core := core'
      trueHwm := max r.trueHwm trueLen
      pushedTotal := r.pushedTotal + 1 }

/-- Extended single-element pop with Acquire cache-refresh watermark sampling. -/
def stepExtPop {k : Nat} {α : Type} (r : SpscExtRing k α) : SpscExtRing k α :=
  let head := r.core.head
  if r.consCachedTail = head then
    let ct' := r.core.tail
    let avail := (ct' - head).toNat
    let consHwm' := max r.consHwm avail
    let core' := stepPopSpsc r.core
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
    let core' := stepPopSpsc r.core
    { r with
      core := core'
      poppedTotal := r.poppedTotal + 1 }

/-- Extended slice push with Acquire cache-refresh watermark sampling. -/
def stepExtPushSlice {k : Nat} {α : Type} (r : SpscExtRing k α) (vals : List α) : SpscExtRing k α :=
  if vals.isEmpty then r
  else
    let cap := (cap64 k).toNat
    let tail := r.core.tail
    let free0 := cap - (tail - r.prodCachedHead).toNat
    if free0 < vals.length then
      let ch' := r.core.head
      let free := cap - (tail - ch').toNat
      let n := min vals.length free
      let core' := stepSpsc r.core (.pushSlice vals)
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
      let core' := stepSpsc r.core (.pushSlice vals)
      let trueLen := (core'.tail - core'.head).toNat
      { r with
        core := core'
        trueHwm := max r.trueHwm trueLen
        pushedTotal := r.pushedTotal + n }

/-- Extended slice pop with Acquire cache-refresh watermark sampling. -/
def stepExtPopSlice {k : Nat} {α : Type} (r : SpscExtRing k α) (count : Nat) : SpscExtRing k α :=
  if count = 0 then r
  else
    let head := r.core.head
    let avail0 := (r.consCachedTail - head).toNat
    if avail0 < count then
      let ct' := r.core.tail
      let avail := (ct' - head).toNat
      let consHwm' := max r.consHwm avail
      let n := min count avail
      let core' := stepSpsc r.core (.popSlice count)
      { r with
        core := core'
        consCachedTail := ct'
        consHwm := consHwm'
        poppedTotal := r.poppedTotal + n
        emptyPolls := if n = 0 then r.emptyPolls + 1 else r.emptyPolls }
    else
      let core' := stepSpsc r.core (.popSlice count)
      { r with
        core := core'
        poppedTotal := r.poppedTotal + count }

/-- Non-destructive head peek with Acquire cache-refresh watermark sampling. -/
def stepExtPeek {k : Nat} {α : Type} (r : SpscExtRing k α) : SpscExtRing k α :=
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
      let idx := (head &&& mask64 k).toNat
      { r with
        consCachedTail := ct'
        consHwm := consHwm'
        peeked := r.peeked ++ [r.core.slots idx] }
  else
    let idx := (head &&& mask64 k).toNat
    { r with peeked := r.peeked ++ [r.core.slots idx] }

/-- Non-destructive two-segment prefix peek with Acquire cache-refresh watermark sampling. -/
def stepExtPeekSlice {k : Nat} {α : Type} (r : SpscExtRing k α) (count : Nat) : SpscExtRing k α :=
  if count = 0 then r
  else
    let head := r.core.head
    let avail0 := (r.consCachedTail - head).toNat
    if avail0 < count then
      let ct' := r.core.tail
      let avail := (ct' - head).toNat
      let consHwm' := max r.consHwm avail
      let n := min count avail
      let (start, seg1, seg2) := twoSegSplit k head n
      let out := readContiguous r.core.slots start seg1 ++ readContiguous r.core.slots 0 seg2
      { r with
        consCachedTail := ct'
        consHwm := consHwm'
        peeked := r.peeked ++ out }
    else
      let (start, seg1, seg2) := twoSegSplit k head count
      let out := readContiguous r.core.slots start seg1 ++ readContiguous r.core.slots 0 seg2
      { r with peeked := r.peeked ++ out }

/-- Prefix discard advancing `head` without popping, with Acquire cache-refresh watermark sampling. -/
def stepExtDiscard {k : Nat} {α : Type} (r : SpscExtRing k α) (count : Nat) : SpscExtRing k α :=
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
        core := { r.core with head := head + n.toUInt64 }
        consCachedTail := ct'
        consHwm := consHwm'
        discardedTotal := r.discardedTotal + n }
    else
      { r with
        core := { r.core with head := head + count.toUInt64 }
        discardedTotal := r.discardedTotal + count }

/-- Single extended step on `SpscExtRing`, modeling exact Acquire cache-refresh slow paths
    for watermark sampling and zero-branch fast paths. -/
def stepSpscExt {k : Nat} {α : Type} (r : SpscExtRing k α) : SpscExtOp α → SpscExtRing k α
  | .base (.push v) => stepExtPush r v
  | .base .pop => stepExtPop r
  | .base (.pushSlice vals) => stepExtPushSlice r vals
  | .base (.popSlice count) => stepExtPopSlice r count
  | .peek => stepExtPeek r
  | .peekSlice count => stepExtPeekSlice r count
  | .discard count => stepExtDiscard r count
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
  | .resetProdWatermark =>
    { r with prodHwm := 0 }
  | .resetConsWatermark =>
    { r with consHwm := 0 }

/-- Single extended step on `ExtListModel`. -/
def stepExtList {cap : Nat} {α : Type} (m : ExtListModel cap α) : SpscExtOp α → ExtListModel cap α
  | .base op =>
    let core' := stepList m.core op
    match op with
    | .push _ =>
      let added := if m.core.queue.length < cap then 1 else 0
      { m with
        core := core'
        trueHwm := max m.trueHwm core'.queue.length
        pushedTotal := m.pushedTotal + added }
    | .pop =>
      let removed := if m.core.queue.isEmpty then 0 else 1
      { m with
        core := core'
        poppedTotal := m.poppedTotal + removed }
    | .pushSlice vals =>
      let added := min vals.length (cap - m.core.queue.length)
      { m with
        core := core'
        trueHwm := max m.trueHwm core'.queue.length
        pushedTotal := m.pushedTotal + added }
    | .popSlice count =>
      let removed := min count m.core.queue.length
      { m with
        core := core'
        poppedTotal := m.poppedTotal + removed }
  | .peek =>
    { m with peeked := m.peeked ++ [m.core.queue.head?] }
  | .peekSlice count =>
    { m with peeked := m.peeked ++ (m.core.queue.take count).map some }
  | .discard count =>
    let n := min count m.core.queue.length
    { m with
      core := { m.core with queue := m.core.queue.drop n }
      discardedTotal := m.discardedTotal + n }
  | .availableSlots => m
  | .readableLen => m
  | .resetProdWatermark => m
  | .resetConsWatermark => m

/-- Execute an extended trace on `SpscExtRing` from any arbitrary wrapping `initIdx`. -/
def runSpscExtFrom (k : Nat) {α : Type} (initIdx : UInt64) (ops : List (SpscExtOp α)) :
    SpscExtRing k α :=
  ops.foldl stepSpscExt (initSpscExtRing k initIdx)

/-- Execute an extended trace on `ExtListModel`. -/
def runExtListModel (cap : Nat) {α : Type} (ops : List (SpscExtOp α)) : ExtListModel cap α :=
  ops.foldl stepExtList (initExtListModel cap)

/-- Joint refinement invariant relating `SpscExtRing` and `ExtListModel` across all operations. -/
def ExtRingRefines {k : Nat} {α : Type} (r : SpscExtRing k α) (m : ExtListModel (1 <<< k) α) :
    Prop :=
  RingRefines r.core m.core ∧
  (r.core.head - r.prodCachedHead).toNat + (r.core.tail - r.core.head).toNat =
    (r.core.tail - r.prodCachedHead).toNat ∧
  (r.core.tail - r.prodCachedHead).toNat ≤ 2 ^ k ∧
  (r.consCachedTail - r.core.head).toNat + (r.core.tail - r.consCachedTail).toNat =
    (r.core.tail - r.core.head).toNat ∧
  r.peeked = m.peeked ∧
  r.trueHwm = m.trueHwm ∧
  r.pushedTotal = m.pushedTotal ∧
  r.poppedTotal = m.poppedTotal ∧
  r.discardedTotal = m.discardedTotal ∧
  r.pushedTotal = r.poppedTotal + r.discardedTotal + (r.core.tail - r.core.head).toNat ∧
  r.consHwm ≤ r.trueHwm ∧
  r.trueHwm ≤ 2 ^ k ∧
  r.prodHwm ≤ 2 ^ k ∧
  (r.core.tail - r.core.head).toNat ≤ r.trueHwm

private theorem u64_sub_add_nat_toNat {a b : UInt64} {n : Nat}
    (hlt : (b - a).toNat + n < UInt64.size) :
    ((b + n.toUInt64) - a).toNat = (b - a).toNat + n := by
  have hsub : (b + n.toUInt64) - a = (b - a) + n.toUInt64 := by
    apply UInt64.eq_of_toBitVec_eq
    change (b.toBitVec + BitVec.ofNat 64 n) - a.toBitVec =
      (b.toBitVec - a.toBitVec) + BitVec.ofNat 64 n
    bv_omega
  have hn_lt : n < UInt64.size := by omega
  have hn_toNat : n.toUInt64.toNat = n := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]
  rw [hsub, UInt64.toNat_add, hn_toNat]
  exact Nat.mod_eq_of_lt hlt

private theorem u64_sub_inc_nat_toNat {a b : UInt64} {n : Nat}
    (hle : n ≤ (b - a).toNat) :
    (b - (a + n.toUInt64)).toNat = (b - a).toNat - n := by
  have hsub : b - (a + n.toUInt64) = (b - a) - n.toUInt64 := by
    apply UInt64.eq_of_toBitVec_eq
    change b.toBitVec - (a.toBitVec + BitVec.ofNat 64 n) =
      (b.toBitVec - a.toBitVec) - BitVec.ofNat 64 n
    bv_omega
  have hba_lt : (b - a).toNat < UInt64.size := (b - a).toBitVec.isLt
  have hn_lt : n < UInt64.size := by omega
  have hn_toNat : n.toUInt64.toNat = n := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]
  rw [hsub, UInt64.toNat_sub_of_le (b - a) n.toUInt64 (by
    change n.toUInt64.toNat ≤ (b - a).toNat; rw [hn_toNat]; exact hle), hn_toNat]

private theorem readContiguous_eq_map_slice {α : Type} (slots : Nat → Option α) (q : List α)
    (base offset len : Nat) (hbound : offset + len ≤ q.length)
    (hmatch : ∀ (j : Nat) (_hj : j < len), slots (base + j) = some (q[offset + j]'(by omega))) :
    readContiguous slots base len = ((q.drop offset).take len).map some := by
  induction len generalizing base offset with
  | zero => simp [readContiguous]
  | succ m ih =>
    have h0 : slots base = some (q[offset]'(by omega)) := by
      have hh := hmatch 0 (by omega)
      simpa using hh
    have hih := ih (base + 1) (offset + 1) (by omega) (fun j hj => by
      have hh := hmatch (j + 1) (by omega)
      have heq1 : base + (j + 1) = (base + 1) + j := by omega
      have heq2 : offset + (j + 1) = (offset + 1) + j := by omega
      simpa [heq1, heq2] using hh)
    simp only [readContiguous, h0, hih]
    have hdrop : q.drop offset = q[offset]'(by omega) :: q.drop (offset + 1) := by
      exact List.drop_eq_getElem_cons (by omega)
    rw [hdrop, List.take_succ_cons, List.map_cons]

private theorem peekSlice_read_eq_take {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscRing k α) (m : ListModel (1 <<< k) α) (hinv : RingRefines r m)
    (n : Nat) (hn : n ≤ m.queue.length) :
    let (start, seg1, seg2) := twoSegSplit k r.head n
    readContiguous r.slots start seg1 ++ readContiguous r.slots 0 seg2 =
      (m.queue.take n).map some := by
  rcases hinv with ⟨hlen, hle, _, hslots⟩
  have hn_cap : n ≤ 2 ^ k := by omega
  have hb := spsc_two_segment_bounds hk r.head n hn_cap
  have hbij := spsc_two_segment_index_bijection hk r.head n hn_cap
  dsimp only [twoSegSplit] at hb hbij ⊢
  let start := (r.head &&& mask64 k).toNat
  let seg1 := min n (2 ^ k - start)
  let seg2 := n - seg1
  rcases hb with ⟨_, _, _, hsum⟩
  rcases hbij with ⟨hbij1, hbij2⟩
  have h1 : readContiguous r.slots start seg1 = ((m.queue.drop 0).take seg1).map some :=
    readContiguous_eq_map_slice r.slots m.queue start 0 seg1 (by omega) (fun j hj => by
      have hslot := hslots j (by omega)
      rw [hbij1 j hj] at hslot
      simpa using hslot)
  have h2 : readContiguous r.slots 0 seg2 = ((m.queue.drop seg1).take seg2).map some :=
    readContiguous_eq_map_slice r.slots m.queue 0 seg1 seg2 (by omega) (fun j hj => by
      have hslot := hslots (seg1 + j) (by omega)
      rw [hbij2 j hj] at hslot
      simpa using hslot)
  change readContiguous r.slots start seg1 ++ readContiguous r.slots 0 seg2 =
    (m.queue.take n).map some
  rw [h1, h2, ← List.map_append]
  congr 1
  simp only [List.drop_zero]
  have htake : m.queue.take seg1 ++ (m.queue.drop seg1).take seg2 = m.queue.take (seg1 + seg2) := by
    rw [← List.take_append_drop seg1 (m.queue.take (seg1 + seg2))]
    congr 1
    · rw [List.take_take, Nat.min_eq_left (by omega)]
    · rw [List.drop_take]; congr 1; omega
  rw [htake, hsum]

private theorem extStep_push_refines {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscExtRing k α) (m : ExtListModel (1 <<< k) α) (v : α)
    (hinv : ExtRingRefines r m) :
    ExtRingRefines (stepSpscExt r (.base (.push v))) (stepExtList m (.base (.push v))) := by
  rcases hinv with ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc, hcons, hchwm,
    htle, hphwm, hlenLe⟩
  have h2k_lt : 2 ^ k < UInt64.size := two_pow_lt_u64_size hk.2
  have hcap64 : (cap64 k).toNat = 2 ^ k := cap64_toNat hk
  have hcap_nat : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
  have hlen : (r.core.tail - r.core.head).toNat = m.core.queue.length := hcore.1
  have hqle : m.core.queue.length ≤ 2 ^ k := hcore.2.1
  unfold ExtRingRefines
  simp only [stepSpscExt, stepExtPush, stepExtList]
  have hcore' := stepPush_preserves_refines hk r.core m.core v hcore
  by_cases hfull0 : r.core.tail - r.prodCachedHead = cap64 k
  · simp only [hfull0, ↓reduceIte]
    by_cases hfull : r.core.tail - r.core.head = cap64 k
    · simp only [hfull, ↓reduceIte]
      have hnotlt : ¬ (m.core.queue.length < 1 <<< k) := by
        have := congrArg UInt64.toNat hfull; omega
      have hcore_eq : stepList m.core (.push v) = m.core := by
        simp [stepList, stepPushList, hnotlt]
      have hq_eq : (stepList m.core (.push v)).queue.length = m.core.queue.length := by
        rw [hcore_eq]
      have hocc : (cap64 k).toNat ≤ 2 ^ k := by omega
      have hcSum' : (r.consCachedTail - r.core.head).toNat + (r.core.tail - r.consCachedTail).toNat = (cap64 k).toNat := by
        rw [← hfull]; exact hcSum
      have hcons' : r.pushedTotal = r.poppedTotal + r.discardedTotal + (cap64 k).toNat := by
        rw [← hfull]; exact hcons
      have hlenLe' : (cap64 k).toNat ≤ r.trueHwm := by
        rw [← hfull]; exact hlenLe
      refine ⟨by rw [hcore_eq]; exact hcore, by rw [u64_sub_self]; simp, hocc, hcSum',
        hpeek, ?_, ?_, hpop, hdisc, hcons', hchwm, htle, Nat.max_le.mpr ⟨hphwm, hocc⟩, hlenLe'⟩
      · rw [hq_eq, hthwm, Nat.max_eq_left (by omega)]
      · simp [hnotlt, hpush]
    · simp only [hfull, ↓reduceIte]
      have hlt_u64 : r.core.tail - r.core.head < cap64 k := by
        change (r.core.tail - r.core.head).toNat < (cap64 k).toNat
        have hne_nat : (r.core.tail - r.core.head).toNat ≠ (cap64 k).toNat :=
          fun heq => hfull (u64_eq_of_toNat_eq heq)
        omega
      have hlt_m : m.core.queue.length < 1 <<< k := by
        have h1 : (r.core.tail - r.core.head).toNat < (cap64 k).toNat := hlt_u64; omega
      have hhead_eq : (stepPushSpsc r.core v).head = r.core.head := by
        simp [stepPushSpsc, hlt_u64]
      have htail_eq : (stepPushSpsc r.core v).tail = r.core.tail + 1 := by
        simp [stepPushSpsc, hlt_u64]
      have hdiff' : ((stepPushSpsc r.core v).tail - r.core.head).toNat =
          (r.core.tail - r.core.head).toNat + 1 := by
        rw [htail_eq, u64_sub_add_one_toNat (by omega)]
      have hct_diff' : ((stepPushSpsc r.core v).tail - r.consCachedTail).toNat =
          (r.core.tail - r.consCachedTail).toNat + 1 := by
        rw [htail_eq, u64_sub_add_one_toNat (by omega)]
      have hlen' : ((stepPushSpsc r.core v).tail - (stepPushSpsc r.core v).head).toNat =
          (stepList m.core (.push v)).queue.length := hcore'.1
      refine ⟨hcore', ?_, ?_, ?_, hpeek, ?_, ?_, hpop, hdisc, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [hhead_eq, u64_sub_self]; simp
      · dsimp only; rw [hdiff']; omega
      · dsimp only; rw [hhead_eq, hct_diff', hdiff']; omega
      · dsimp only; rw [hthwm, hlen']
      · dsimp only; simp [hlt_m, hpush]
      · dsimp only; rw [hhead_eq, hdiff']; omega
      · dsimp only; exact Nat.le_trans hchwm (Nat.le_max_left _ _)
      · dsimp only; rw [hhead_eq, hdiff']; exact Nat.max_le.mpr ⟨htle, by omega⟩
      · dsimp only; rw [hdiff']; exact Nat.max_le.mpr ⟨hphwm, by omega⟩
      · dsimp only; exact Nat.le_max_right _ _
  · simp only [hfull0, ↓reduceIte]
    have hlt_cache : (r.core.tail - r.prodCachedHead).toNat < 2 ^ k := by
      have hne_nat : (r.core.tail - r.prodCachedHead).toNat ≠ (cap64 k).toNat :=
        fun heq => hfull0 (u64_eq_of_toNat_eq heq)
      omega
    have hlt_u64 : r.core.tail - r.core.head < cap64 k := by
      change (r.core.tail - r.core.head).toNat < (cap64 k).toNat; omega
    have hlt_m : m.core.queue.length < 1 <<< k := by omega
    have hhead_eq : (stepPushSpsc r.core v).head = r.core.head := by
      simp [stepPushSpsc, hlt_u64]
    have htail_eq : (stepPushSpsc r.core v).tail = r.core.tail + 1 := by
      simp [stepPushSpsc, hlt_u64]
    have hdiff' : ((stepPushSpsc r.core v).tail - r.core.head).toNat =
        (r.core.tail - r.core.head).toNat + 1 := by
      rw [htail_eq, u64_sub_add_one_toNat (by omega)]
    have hp_diff' : ((stepPushSpsc r.core v).tail - r.prodCachedHead).toNat =
        (r.core.tail - r.prodCachedHead).toNat + 1 := by
      rw [htail_eq, u64_sub_add_one_toNat (by omega)]
    have hct_diff' : ((stepPushSpsc r.core v).tail - r.consCachedTail).toNat =
        (r.core.tail - r.consCachedTail).toNat + 1 := by
      rw [htail_eq, u64_sub_add_one_toNat (by omega)]
    have hlen' : ((stepPushSpsc r.core v).tail - (stepPushSpsc r.core v).head).toNat =
        (stepList m.core (.push v)).queue.length := hcore'.1
    refine ⟨hcore', ?_, ?_, ?_, hpeek, ?_, ?_, hpop, hdisc, ?_, ?_, ?_, hphwm, ?_⟩
    · dsimp only; rw [hhead_eq, hdiff', hp_diff']; omega
    · dsimp only; rw [hp_diff']; omega
    · dsimp only; rw [hhead_eq, hct_diff', hdiff']; omega
    · dsimp only; rw [hthwm, hlen']
    · dsimp only; simp [hlt_m, hpush]
    · dsimp only; rw [hhead_eq, hdiff']; omega
    · dsimp only; exact Nat.le_trans hchwm (Nat.le_max_left _ _)
    · dsimp only; rw [hhead_eq, hdiff']; exact Nat.max_le.mpr ⟨htle, by omega⟩
    · dsimp only; exact Nat.le_max_right _ _

private theorem extStep_pop_refines {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscExtRing k α) (m : ExtListModel (1 <<< k) α)
    (hinv : ExtRingRefines r m) :
    ExtRingRefines (stepSpscExt r (.base .pop)) (stepExtList m (.base .pop)) := by
  rcases hinv with ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc, hcons, hchwm,
    htle, hphwm, hlenLe⟩
  have h2k_lt : 2 ^ k < UInt64.size := two_pow_lt_u64_size hk.2
  have hlen : (r.core.tail - r.core.head).toNat = m.core.queue.length := hcore.1
  unfold ExtRingRefines
  simp only [stepSpscExt, stepExtPop, stepExtList]
  have hcore' := stepPop_preserves_refines hk r.core m.core hcore
  by_cases hempty0 : r.consCachedTail = r.core.head
  · simp only [hempty0, ↓reduceIte]
    by_cases hempty : r.core.tail = r.core.head
    · simp only [hempty, ↓reduceIte]
      have hq_empty : m.core.queue = [] := by
        have h0 : (r.core.tail - r.core.head).toNat = 0 := by
          rw [hempty, u64_sub_self]; rfl
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hhead_eq : (stepPopSpsc r.core).head = r.core.head := by
        simp [stepPopSpsc, hempty.symm]
      have htail_eq : (stepPopSpsc r.core).tail = r.core.tail := by
        simp [stepPopSpsc, hempty.symm]
      refine ⟨hcore', ?_, ?_, ?_, hpeek, hthwm, hpush, ?_, hdisc, ?_, ?_, htle, hphwm, ?_⟩
      · dsimp only; rw [hhead_eq, htail_eq]; exact hpSum
      · dsimp only; rw [htail_eq]; exact hpLe
      · dsimp only; rw [hhead_eq, htail_eq, u64_sub_self]; simp
      · dsimp only; simp [hq_empty, hpop]
      · dsimp only; rw [hhead_eq, htail_eq]; exact hcons
      · rw [u64_sub_self]; exact Nat.max_le.mpr ⟨hchwm, Nat.zero_le _⟩
      · dsimp only; rw [hhead_eq, htail_eq]; exact hlenLe
    · simp only [hempty, ↓reduceIte]
      have hne : r.core.head ≠ r.core.tail := fun h => hempty h.symm
      have hq_ne : m.core.queue.isEmpty = false := by
        cases hq : m.core.queue with
        | nil =>
          have h0 : r.core.tail - r.core.head = 0 :=
            u64_eq_of_toNat_eq (by rw [hlen, hq]; rfl)
          have hc := u64_add_sub_cancel r.core.head r.core.tail
          rw [h0, u64_add_zero] at hc
          exact absurd hc hne
        | cons _ _ => rfl
      have hpos : 0 < (r.core.tail - r.core.head).toNat := by
        cases hq : m.core.queue with
        | nil => simp [hq] at hq_ne
        | cons _ _ => rw [hlen, hq]; simp
      have hhead_eq : (stepPopSpsc r.core).head = r.core.head + 1 := by
        simp [stepPopSpsc, hne]
      have htail_eq : (stepPopSpsc r.core).tail = r.core.tail := by
        simp [stepPopSpsc, hne]
      have hdiff' : (r.core.tail - (r.core.head + 1)).toNat =
          (r.core.tail - r.core.head).toNat - 1 := u64_sub_inc_head_toNat hne
      have hp_head' : ((r.core.head + 1) - r.prodCachedHead).toNat =
          (r.core.head - r.prodCachedHead).toNat + 1 :=
        u64_sub_add_one_toNat (by omega)
      refine ⟨hcore', ?_, ?_, ?_, hpeek, hthwm, hpush, ?_, hdisc, ?_, ?_, htle, hphwm, ?_⟩
      · dsimp only; rw [hhead_eq, htail_eq, hp_head', hdiff']; omega
      · dsimp only; rw [htail_eq]; exact hpLe
      · dsimp only; rw [hhead_eq, htail_eq, u64_sub_self]; simp
      · dsimp only; simp [hq_ne, hpop]
      · dsimp only; rw [hhead_eq, htail_eq, hdiff']; omega
      · exact Nat.max_le.mpr ⟨hchwm, hlenLe⟩
      · dsimp only; rw [hhead_eq, htail_eq, hdiff']; exact Nat.le_trans (Nat.sub_le _ _) hlenLe
  · simp only [hempty0, ↓reduceIte]
    have hpos_ct : 0 < (r.consCachedTail - r.core.head).toNat := by
      cases h : (r.consCachedTail - r.core.head).toNat with
      | zero =>
        have h0 : r.consCachedTail - r.core.head = 0 := u64_eq_of_toNat_eq h
        have hc := u64_add_sub_cancel r.core.head r.consCachedTail
        rw [h0, u64_add_zero] at hc
        exact absurd hc.symm hempty0
      | succ _ => exact Nat.succ_pos _
    have hne : r.core.head ≠ r.core.tail := by
      intro heq
      have hz : (r.core.tail - r.core.head).toNat = 0 := by rw [heq, u64_sub_self]; rfl
      omega
    have hq_ne : m.core.queue.isEmpty = false := by
      cases hq : m.core.queue with
      | nil => rw [hq] at hlen; simp at hlen; omega
      | cons _ _ => rfl
    have hhead_eq : (stepPopSpsc r.core).head = r.core.head + 1 := by
      simp [stepPopSpsc, hne]
    have htail_eq : (stepPopSpsc r.core).tail = r.core.tail := by
      simp [stepPopSpsc, hne]
    have hdiff' : (r.core.tail - (r.core.head + 1)).toNat =
        (r.core.tail - r.core.head).toNat - 1 := u64_sub_inc_head_toNat hne
    have hct_diff' : (r.consCachedTail - (r.core.head + 1)).toNat =
        (r.consCachedTail - r.core.head).toNat - 1 :=
      u64_sub_inc_head_toNat (fun h => hempty0 h.symm)
    have hp_head' : ((r.core.head + 1) - r.prodCachedHead).toNat =
        (r.core.head - r.prodCachedHead).toNat + 1 :=
      u64_sub_add_one_toNat (by omega)
    refine ⟨hcore', ?_, ?_, ?_, hpeek, hthwm, hpush, ?_, hdisc, ?_, hchwm, htle, hphwm, ?_⟩
    · dsimp only; rw [hhead_eq, htail_eq, hp_head', hdiff']; omega
    · dsimp only; rw [htail_eq]; exact hpLe
    · dsimp only; rw [hhead_eq, htail_eq, hct_diff', hdiff']; omega
    · dsimp only; simp [hq_ne, hpop]
    · dsimp only; rw [hhead_eq, htail_eq, hdiff']; omega
    · dsimp only; rw [hhead_eq, htail_eq, hdiff']; omega

private theorem extStep_pushSlice_refines {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscExtRing k α) (m : ExtListModel (1 <<< k) α) (vals : List α)
    (hinv : ExtRingRefines r m) :
    ExtRingRefines (stepSpscExt r (.base (.pushSlice vals))) (stepExtList m (.base (.pushSlice vals))) := by
  rcases hinv with ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc, hcons, hchwm,
    htle, hphwm, hlenLe⟩
  have h2k_lt : 2 ^ k < UInt64.size := two_pow_lt_u64_size hk.2
  have hcap64 : (cap64 k).toNat = 2 ^ k := cap64_toNat hk
  have hcap_nat : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
  have hlen : (r.core.tail - r.core.head).toNat = m.core.queue.length := hcore.1
  have hqle : m.core.queue.length ≤ 2 ^ k := hcore.2.1
  unfold ExtRingRefines
  simp only [stepSpscExt, stepExtPushSlice, stepExtList]
  have hcore' := step_preserves_refines hk r.core m.core (.pushSlice vals) hcore
  have hequiv := (spsc_two_segment_push_pop_equiv hk r.core (by omega) vals 0).1
  have hcore_head : (stepSpsc r.core (.pushSlice vals)).head = r.core.head := by
    rw [← hequiv]; rfl
  let n := min vals.length (2 ^ k - (r.core.tail - r.core.head).toNat)
  have hcore_tail : (stepSpsc r.core (.pushSlice vals)).tail = r.core.tail + n.toUInt64 := by
    rw [← hequiv]
    simp only [stepPushTwoSeg, hcap64, List.length_take, n, Nat.min_comm]
  have hdiff' : ((stepSpsc r.core (.pushSlice vals)).tail - r.core.head).toNat =
      (r.core.tail - r.core.head).toNat + n := by
    rw [hcore_tail, u64_sub_add_nat_toNat (by omega)]
  have hct_diff' : ((stepSpsc r.core (.pushSlice vals)).tail - r.consCachedTail).toNat =
      (r.core.tail - r.consCachedTail).toNat + n := by
    rw [hcore_tail, u64_sub_add_nat_toNat (by omega)]
  have hlen' : ((stepSpsc r.core (.pushSlice vals)).tail -
      (stepSpsc r.core (.pushSlice vals)).head).toNat =
      (stepList m.core (.pushSlice vals)).queue.length := hcore'.1
  cases vals with
  | nil =>
    have hstep_nil : stepList m.core (.pushSlice []) = m.core := by simp [stepList]
    simp only [List.isEmpty_nil, ↓reduceIte]
    refine ⟨by rw [hstep_nil]; exact hcore, hpSum, hpLe, hcSum, hpeek, ?_, ?_,
      hpop, hdisc, hcons, hchwm, htle, hphwm, hlenLe⟩
    · dsimp only; rw [hstep_nil, hthwm, Nat.max_eq_left (by omega)]
    · dsimp only; simp [hpush]
  | cons v vs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hn_def : n = min (v :: vs).length (2 ^ k - (r.core.tail - r.core.head).toNat) := rfl
    have hn_le_free : n ≤ 2 ^ k - (r.core.tail - r.core.head).toNat := Nat.min_le_right _ _
    by_cases hrf : (cap64 k).toNat - (r.core.tail - r.prodCachedHead).toNat < (v :: vs).length
    · simp only [hrf, ↓reduceIte]
      have hn_eq : min (v :: vs).length ((cap64 k).toNat - (r.core.tail - r.core.head).toNat) = n := by
        simp only [hcap64, n]
      refine ⟨hcore', ?_, ?_, ?_, hpeek, ?_, ?_, hpop, hdisc, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; rw [hcore_head, u64_sub_self]; simp
      · dsimp only; rw [hdiff']; omega
      · dsimp only; rw [hcore_head, hct_diff', hdiff']; omega
      · dsimp only; rw [hthwm, hlen']
      · dsimp only; rw [hn_eq, hpush]; omega
      · dsimp only; rw [hn_eq, hcore_head, hdiff']; omega
      · dsimp only; exact Nat.le_trans hchwm (Nat.le_max_left _ _)
      · dsimp only; rw [hcore_head, hdiff']; exact Nat.max_le.mpr ⟨htle, by omega⟩
      · dsimp only; rw [hdiff']; exact Nat.max_le.mpr ⟨hphwm, by omega⟩
      · dsimp only; exact Nat.le_max_right _ _
    · simp only [hrf, ↓reduceIte]
      have hn_eq : n = (v :: vs).length := by
        rw [hn_def]; apply Nat.min_eq_left; omega
      have hp_diff' : ((stepSpsc r.core (.pushSlice (v :: vs))).tail - r.prodCachedHead).toNat =
          (r.core.tail - r.prodCachedHead).toNat + (v :: vs).length := by
        rw [hcore_tail, hn_eq, u64_sub_add_nat_toNat (by omega)]
      refine ⟨hcore', ?_, ?_, ?_, hpeek, ?_, ?_, hpop, hdisc, ?_, ?_, ?_, hphwm, ?_⟩
      · dsimp only; rw [hcore_head, hdiff', hp_diff', hn_eq]; omega
      · dsimp only; rw [hp_diff']; omega
      · dsimp only; rw [hcore_head, hct_diff', hdiff']; omega
      · dsimp only; rw [hthwm, hlen']
      · dsimp only; rw [hpush]; omega
      · dsimp only; rw [hcore_head, hdiff', hn_eq]; omega
      · dsimp only; exact Nat.le_trans hchwm (Nat.le_max_left _ _)
      · dsimp only; rw [hcore_head, hdiff']; exact Nat.max_le.mpr ⟨htle, by omega⟩
      · dsimp only; exact Nat.le_max_right _ _

private theorem extStep_popSlice_refines {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscExtRing k α) (m : ExtListModel (1 <<< k) α) (count : Nat)
    (hinv : ExtRingRefines r m) :
    ExtRingRefines (stepSpscExt r (.base (.popSlice count))) (stepExtList m (.base (.popSlice count))) := by
  rcases hinv with ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc, hcons, hchwm,
    htle, hphwm, hlenLe⟩
  have h2k_lt : 2 ^ k < UInt64.size := two_pow_lt_u64_size hk.2
  have hlen : (r.core.tail - r.core.head).toNat = m.core.queue.length := hcore.1
  have hqle : m.core.queue.length ≤ 2 ^ k := hcore.2.1
  unfold ExtRingRefines
  simp only [stepSpscExt, stepExtPopSlice, stepExtList]
  have hcore' := step_preserves_refines hk r.core m.core (.popSlice count) hcore
  have hequiv := (spsc_two_segment_push_pop_equiv hk r.core (by omega) [] count).2
  have hcore_tail : (stepSpsc r.core (.popSlice count)).tail = r.core.tail := by
    rw [← hequiv]; rfl
  let n := min count (r.core.tail - r.core.head).toNat
  have hn_le_len : n ≤ (r.core.tail - r.core.head).toNat := Nat.min_le_right _ _
  have hcore_head : (stepSpsc r.core (.popSlice count)).head = r.core.head + n.toUInt64 := by
    rw [← hequiv]; rfl
  have hdiff' : (r.core.tail - (stepSpsc r.core (.popSlice count)).head).toNat =
      (r.core.tail - r.core.head).toNat - n := by
    rw [hcore_head, u64_sub_inc_nat_toNat (by omega)]
  have hp_head' : ((stepSpsc r.core (.popSlice count)).head - r.prodCachedHead).toNat =
      (r.core.head - r.prodCachedHead).toNat + n := by
    rw [hcore_head, u64_sub_add_nat_toNat (by omega)]
  cases count with
  | zero =>
    have hstep_zero : stepList m.core (.popSlice 0) = m.core := by simp [stepList]
    simp only [↓reduceIte]
    refine ⟨by rw [hstep_zero]; exact hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush,
      by simp [hpop], hdisc, hcons, hchwm, htle, hphwm, hlenLe⟩
  | succ c =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hrf : (r.consCachedTail - r.core.head).toNat < c + 1
    · simp only [hrf, ↓reduceIte]
      refine ⟨hcore', ?_, ?_, ?_, hpeek, hthwm, hpush, ?_, hdisc, ?_, ?_, htle, hphwm, ?_⟩
      · dsimp only; rw [hcore_tail, hp_head', hdiff']; omega
      · dsimp only; rw [hcore_tail]; exact hpLe
      · dsimp only; rw [hcore_tail, u64_sub_self]; simp
      · dsimp only; rw [hpop, hlen]
      · dsimp only; rw [hcore_tail, hdiff']; omega
      · dsimp only; exact Nat.max_le.mpr ⟨hchwm, hlenLe⟩
      · dsimp only; rw [hcore_tail, hdiff']; exact Nat.le_trans (Nat.sub_le _ _) hlenLe
    · simp only [hrf, ↓reduceIte]
      have hn_eq : n = c + 1 := Nat.min_eq_left (by omega)
      have hct_diff' : (r.consCachedTail - (stepSpsc r.core (.popSlice (c + 1))).head).toNat =
          (r.consCachedTail - r.core.head).toNat - (c + 1) := by
        rw [hcore_head, hn_eq, u64_sub_inc_nat_toNat (by omega)]
      refine ⟨hcore', ?_, ?_, ?_, hpeek, hthwm, hpush, ?_, hdisc, ?_, hchwm, htle, hphwm, ?_⟩
      · dsimp only; rw [hcore_tail, hp_head', hdiff']; omega
      · dsimp only; rw [hcore_tail]; exact hpLe
      · dsimp only; rw [hcore_tail, hct_diff', hdiff', hn_eq]; omega
      · dsimp only; rw [hpop, ← hlen]
        have hmin : min (c + 1) (r.core.tail - r.core.head).toNat = c + 1 := hn_eq
        rw [hmin]
      · dsimp only; rw [hcore_tail, hdiff', hn_eq]; omega
      · dsimp only; rw [hcore_tail, hdiff']; omega

private theorem extStep_peek_refines {k : Nat} {α : Type}
    (r : SpscExtRing k α) (m : ExtListModel (1 <<< k) α)
    (hinv : ExtRingRefines r m) :
    ExtRingRefines (stepSpscExt r .peek) (stepExtList m .peek) := by
  rcases hinv with ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc, hcons, hchwm,
    htle, hphwm, hlenLe⟩
  have hlen : (r.core.tail - r.core.head).toNat = m.core.queue.length := hcore.1
  unfold ExtRingRefines
  simp only [stepSpscExt, stepExtPeek, stepExtList]
  have hhead_match : ∀ (hne : r.core.head ≠ r.core.tail),
      r.core.slots ((r.core.head &&& mask64 k).toNat) = m.core.queue.head? := by
    intro hne
    cases hq : m.core.queue with
    | nil =>
      have h0 : r.core.tail - r.core.head = 0 := u64_eq_of_toNat_eq (by rw [hlen, hq]; rfl)
      have hc := u64_add_sub_cancel r.core.head r.core.tail
      rw [h0, u64_add_zero] at hc
      exact absurd hc hne
    | cons x xs =>
      have h0 := hcore.2.2.2 0 (by rw [hq]; simp)
      rw [nat_toUInt64_zero, u64_add_zero] at h0
      simpa [hq] using h0
  by_cases hempty0 : r.consCachedTail = r.core.head
  · simp only [hempty0, ↓reduceIte]
    by_cases hempty : r.core.tail = r.core.head
    · simp only [hempty, ↓reduceIte]
      have hq_empty : m.core.queue = [] := by
        have h0 : (r.core.tail - r.core.head).toNat = 0 := by rw [hempty, u64_sub_self]; rfl
        exact List.eq_nil_of_length_eq_zero (by omega)
      have h0 : (r.core.head - r.core.head).toNat = 0 := by rw [u64_sub_self]; rfl
      have hpSum' : (r.core.head - r.prodCachedHead).toNat + (r.core.head - r.core.head).toNat =
          (r.core.head - r.prodCachedHead).toNat := by rw [h0, Nat.add_zero]
      have hpLe' : (r.core.head - r.prodCachedHead).toNat ≤ 2 ^ k := by
        rw [← hempty]; exact hpLe
      have hcons' : r.pushedTotal = r.poppedTotal + r.discardedTotal + (r.core.head - r.core.head).toNat := by
        rw [hempty] at hcons; exact hcons
      have hlenLe' : (r.core.head - r.core.head).toNat ≤ r.trueHwm := by
        rw [h0]; exact Nat.zero_le _
      refine ⟨hcore, hpSum', hpLe', by rw [u64_sub_self]; simp, ?_, hthwm, hpush, hpop,
        hdisc, hcons', by rw [h0]; exact Nat.max_le.mpr ⟨hchwm, Nat.zero_le _⟩, htle, hphwm, hlenLe'⟩
      rw [hpeek, hq_empty]; rfl
    · simp only [hempty, ↓reduceIte]
      have hne : r.core.head ≠ r.core.tail := fun h => hempty h.symm
      refine ⟨hcore, hpSum, hpLe, by rw [u64_sub_self]; simp, ?_, hthwm, hpush, hpop,
        hdisc, hcons, Nat.max_le.mpr ⟨hchwm, hlenLe⟩, htle, hphwm, hlenLe⟩
      rw [hpeek, hhead_match hne]
  · simp only [hempty0, ↓reduceIte]
    have hpos_ct : 0 < (r.consCachedTail - r.core.head).toNat := by
      cases h : (r.consCachedTail - r.core.head).toNat with
      | zero =>
        have h0 : r.consCachedTail - r.core.head = 0 := u64_eq_of_toNat_eq h
        have hc := u64_add_sub_cancel r.core.head r.consCachedTail
        rw [h0, u64_add_zero] at hc
        exact absurd hc.symm hempty0
      | succ _ => exact Nat.succ_pos _
    have hne : r.core.head ≠ r.core.tail := by
      intro heq
      have hz : (r.core.tail - r.core.head).toNat = 0 := by rw [heq, u64_sub_self]; rfl
      omega
    refine ⟨hcore, hpSum, hpLe, hcSum, ?_, hthwm, hpush, hpop, hdisc,
      hcons, hchwm, htle, hphwm, hlenLe⟩
    rw [hpeek, hhead_match hne]

private theorem extStep_peekSlice_refines {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscExtRing k α) (m : ExtListModel (1 <<< k) α) (count : Nat)
    (hinv : ExtRingRefines r m) :
    ExtRingRefines (stepSpscExt r (.peekSlice count)) (stepExtList m (.peekSlice count)) := by
  rcases hinv with ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc, hcons, hchwm,
    htle, hphwm, hlenLe⟩
  have hlen : (r.core.tail - r.core.head).toNat = m.core.queue.length := hcore.1
  unfold ExtRingRefines
  simp only [stepSpscExt, stepExtPeekSlice, stepExtList]
  cases count with
  | zero =>
    simp only [↓reduceIte, List.take_zero, List.map_nil, List.append_nil]
    exact ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc,
      hcons, hchwm, htle, hphwm, hlenLe⟩
  | succ c =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hrf : (r.consCachedTail - r.core.head).toNat < c + 1
    · simp only [hrf, ↓reduceIte]
      have hps := peekSlice_read_eq_take hk r.core m.core hcore
        (min (c + 1) (r.core.tail - r.core.head).toNat) (by omega)
      have htake_eq : m.core.queue.take (min (c + 1) (r.core.tail - r.core.head).toNat) =
          m.core.queue.take (c + 1) := by
        rw [hlen]
        by_cases hle' : c + 1 ≤ m.core.queue.length
        · rw [Nat.min_eq_left hle']
        · rw [Nat.min_eq_right (by omega), List.take_of_length_le (Nat.le_refl _),
              List.take_of_length_le (by omega)]
      refine ⟨hcore, hpSum, hpLe, by rw [u64_sub_self]; simp, ?_, hthwm, hpush, hpop,
        hdisc, hcons, Nat.max_le.mpr ⟨hchwm, hlenLe⟩, htle, hphwm, hlenLe⟩
      dsimp only at hps ⊢
      rw [hpeek, hps, htake_eq]
    · simp only [hrf, ↓reduceIte]
      have hps := peekSlice_read_eq_take hk r.core m.core hcore (c + 1) (by omega)
      refine ⟨hcore, hpSum, hpLe, hcSum, ?_, hthwm, hpush, hpop, hdisc,
        hcons, hchwm, htle, hphwm, hlenLe⟩
      dsimp only at hps ⊢
      rw [hpeek, hps]

private theorem extStep_discard_refines {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscExtRing k α) (m : ExtListModel (1 <<< k) α) (count : Nat)
    (hinv : ExtRingRefines r m) :
    ExtRingRefines (stepSpscExt r (.discard count)) (stepExtList m (.discard count)) := by
  rcases hinv with ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc, hcons, hchwm,
    htle, hphwm, hlenLe⟩
  have h2k_lt : 2 ^ k < UInt64.size := two_pow_lt_u64_size hk.2
  have hlen : (r.core.tail - r.core.head).toNat = m.core.queue.length := hcore.1
  have hqle : m.core.queue.length ≤ 2 ^ k := hcore.2.1
  unfold ExtRingRefines
  simp only [stepSpscExt, stepExtDiscard, stepExtList]
  have hdrop_core : ∀ (n : Nat) (hn : n ≤ m.core.queue.length),
      @RingRefines k α { r.core with head := r.core.head + n.toUInt64 }
        { m.core with queue := m.core.queue.drop n } := by
    intro n hn
    refine ⟨?_, ?_, hcore.2.2.1, ?_⟩
    · dsimp only
      rw [u64_sub_inc_nat_toNat (by omega), hlen, List.length_drop]
    · dsimp only; rw [List.length_drop]; omega
    · intro i hi
      dsimp only at hi ⊢
      rw [List.length_drop] at hi
      rw [u64_add_nat_add r.core.head n i (by omega)]
      have hs := hcore.2.2.2 (n + i) (by omega)
      simpa [List.getElem_drop] using hs
  cases count with
  | zero =>
    simp only [↓reduceIte, Nat.zero_min, List.drop_zero, Nat.add_zero]
    exact ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc,
      hcons, hchwm, htle, hphwm, hlenLe⟩
  | succ c =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hrf : (r.consCachedTail - r.core.head).toNat < c + 1
    · simp only [hrf, ↓reduceIte]
      let n := min (c + 1) (r.core.tail - r.core.head).toNat
      have hn_le_len : n ≤ (r.core.tail - r.core.head).toNat := Nat.min_le_right _ _
      have hn_eq : min (c + 1) m.core.queue.length = n := by simp only [hlen, n]
      have hdiff' : (r.core.tail - (r.core.head + n.toUInt64)).toNat =
          (r.core.tail - r.core.head).toNat - n := u64_sub_inc_nat_toNat (by omega)
      have hp_head' : ((r.core.head + n.toUInt64) - r.prodCachedHead).toNat =
          (r.core.head - r.prodCachedHead).toNat + n := u64_sub_add_nat_toNat (by omega)
      refine ⟨by rw [hn_eq]; exact hdrop_core n (by omega), ?_, hpLe, ?_, hpeek, hthwm,
        hpush, hpop, ?_, ?_, ?_, htle, hphwm, ?_⟩
      · dsimp only; rw [hp_head', hdiff']; omega
      · dsimp only; rw [u64_sub_self]; simp
      · dsimp only; rw [hn_eq, hdisc]
      · dsimp only; rw [hdiff']; omega
      · dsimp only; exact Nat.max_le.mpr ⟨hchwm, hlenLe⟩
      · dsimp only; rw [hdiff']; exact Nat.le_trans (Nat.sub_le _ _) hlenLe
    · simp only [hrf, ↓reduceIte]
      have hn_eq : min (c + 1) m.core.queue.length = c + 1 := Nat.min_eq_left (by omega)
      have hdiff' : (r.core.tail - (r.core.head + (c + 1).toUInt64)).toNat =
          (r.core.tail - r.core.head).toNat - (c + 1) := u64_sub_inc_nat_toNat (by omega)
      have hct_diff' : (r.consCachedTail - (r.core.head + (c + 1).toUInt64)).toNat =
          (r.consCachedTail - r.core.head).toNat - (c + 1) := u64_sub_inc_nat_toNat (by omega)
      have hp_head' : ((r.core.head + (c + 1).toUInt64) - r.prodCachedHead).toNat =
          (r.core.head - r.prodCachedHead).toNat + (c + 1) := u64_sub_add_nat_toNat (by omega)
      refine ⟨by rw [hn_eq]; exact hdrop_core (c + 1) (by omega), ?_, hpLe, ?_, hpeek, hthwm,
        hpush, hpop, ?_, ?_, hchwm, htle, hphwm, ?_⟩
      · dsimp only; rw [hp_head', hdiff']; omega
      · dsimp only; rw [hct_diff', hdiff']; omega
      · dsimp only; rw [hn_eq, hdisc]
      · dsimp only; rw [hdiff']; omega
      · dsimp only; rw [hdiff']; omega

private theorem extStep_preserves_refines {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (r : SpscExtRing k α) (m : ExtListModel (1 <<< k) α) (op : SpscExtOp α)
    (hinv : ExtRingRefines r m) :
    ExtRingRefines (stepSpscExt r op) (stepExtList m op) := by
  cases op with
  | base bop =>
    cases bop with
    | push v => exact extStep_push_refines hk r m v hinv
    | pop => exact extStep_pop_refines hk r m hinv
    | pushSlice vals => exact extStep_pushSlice_refines hk r m vals hinv
    | popSlice count => exact extStep_popSlice_refines hk r m count hinv
  | peek => exact extStep_peek_refines r m hinv
  | peekSlice count => exact extStep_peekSlice_refines hk r m count hinv
  | discard count => exact extStep_discard_refines hk r m count hinv
  | availableSlots =>
    rcases hinv with ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc, hcons, hchwm,
      htle, hphwm, hlenLe⟩
    have hqle : m.core.queue.length ≤ 2 ^ k := hcore.2.1
    have hlen : (r.core.tail - r.core.head).toNat = m.core.queue.length := hcore.1
    unfold ExtRingRefines
    simp only [stepSpscExt, stepExtList]
    refine ⟨hcore, by rw [u64_sub_self]; simp, by rw [hlen]; exact hqle, hcSum, hpeek, hthwm,
      hpush, hpop, hdisc, hcons, hchwm, htle, Nat.max_le.mpr ⟨hphwm, by rw [hlen]; exact hqle⟩, hlenLe⟩
  | readableLen =>
    rcases hinv with ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc, hcons, hchwm,
      htle, hphwm, hlenLe⟩
    unfold ExtRingRefines
    simp only [stepSpscExt, stepExtList]
    refine ⟨hcore, hpSum, hpLe, by rw [u64_sub_self]; simp, hpeek, hthwm, hpush, hpop,
      hdisc, hcons, Nat.max_le.mpr ⟨hchwm, hlenLe⟩, htle, hphwm, hlenLe⟩
  | resetProdWatermark =>
    rcases hinv with ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc, hcons, hchwm,
      htle, hphwm, hlenLe⟩
    unfold ExtRingRefines
    simp only [stepSpscExt, stepExtList]
    exact ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc, hcons, hchwm, htle,
      Nat.zero_le _, hlenLe⟩
  | resetConsWatermark =>
    rcases hinv with ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc, hcons, hchwm,
      htle, hphwm, hlenLe⟩
    unfold ExtRingRefines
    simp only [stepSpscExt, stepExtList]
    exact ⟨hcore, hpSum, hpLe, hcSum, hpeek, hthwm, hpush, hpop, hdisc, hcons, Nat.zero_le _,
      htle, hphwm, hlenLe⟩

private theorem runSpscExtFrom_refines {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (initIdx : UInt64) (ops : List (SpscExtOp α)) :
    ExtRingRefines (runSpscExtFrom k initIdx ops) (runExtListModel (1 <<< k) ops) := by
  suffices h : ∀ (r : SpscExtRing k α) (m : ExtListModel (1 <<< k) α) (l : List (SpscExtOp α)),
      ExtRingRefines r m → ExtRingRefines (l.foldl stepSpscExt r) (l.foldl stepExtList m) by
    have h0 : ExtRingRefines (initSpscExtRing k initIdx : SpscExtRing k α)
        (initExtListModel (1 <<< k) : ExtListModel (1 <<< k) α) := by
      unfold ExtRingRefines initSpscExtRing initExtListModel
      dsimp only
      refine ⟨⟨by rw [u64_sub_self]; rfl, Nat.zero_le _, rfl, fun _ hi => nomatch hi⟩,
        by rw [u64_sub_self]; simp, by rw [u64_sub_self]; exact Nat.zero_le _,
        by rw [u64_sub_self]; simp, rfl, rfl, rfl, rfl, rfl,
        by rw [u64_sub_self]; rfl, Nat.le_refl _, Nat.zero_le _, Nat.zero_le _,
        by rw [u64_sub_self]; exact Nat.zero_le _⟩
    exact h _ _ ops h0
  intro r m l
  induction l generalizing r m with
  | nil => intro hinv; exact hinv
  | cons op rest ih =>
    intro hinv
    exact ih (stepSpscExt r op) (stepExtList m op) (extStep_preserves_refines hk r m op hinv)

/-- Conservative extension theorem: lifting any v0.1.0 `SpscOp` trace into `SpscExtRing` and
    `ExtListModel` projects identically back to the untouched v0.1.0 `runSpscFrom` and
    `runListModel` specifications. -/
theorem spsc_ext_conservative_projection {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (initIdx : UInt64) (ops : List (SpscOp α)) :
    (runSpscExtFrom k initIdx (ops.map SpscExtOp.base)).core = runSpscFrom k initIdx ops ∧
    (runExtListModel (1 <<< k) (ops.map SpscExtOp.base)).core = runListModel (1 <<< k) ops := by
  have hstep_base : ∀ (r : SpscExtRing k α) (m : ExtListModel (1 <<< k) α) (op : SpscOp α),
      ExtRingRefines r m →
      (stepSpscExt r (.base op)).core = stepSpsc r.core op ∧
      (stepExtList m (.base op)).core = stepList m.core op := by
    intro r m op hinv
    rcases hinv with ⟨hcore, hpSum, hpLe, hcSum, _⟩
    have hcap64 : (cap64 k).toNat = 2 ^ k := cap64_toNat hk
    cases op with
    | push v =>
      refine ⟨?_, rfl⟩
      simp only [stepSpscExt, stepExtPush, stepSpsc]
      by_cases hfull0 : r.core.tail - r.prodCachedHead = cap64 k
      · simp only [hfull0, ↓reduceIte]
        by_cases hfull : r.core.tail - r.core.head = cap64 k
        · simp only [hfull, ↓reduceIte]
          have hnotlt : ¬ (r.core.tail - r.core.head < cap64 k) := by
            change ¬ ((r.core.tail - r.core.head).toNat < (cap64 k).toNat)
            rw [hfull]; exact Nat.lt_irrefl _
          simp [stepPushSpsc, hnotlt]
        · simp [hfull]
      · simp [hfull0]
    | pop =>
      refine ⟨?_, rfl⟩
      simp only [stepSpscExt, stepExtPop, stepSpsc]
      by_cases h0 : r.consCachedTail = r.core.head
      · simp only [h0, ↓reduceIte]
        by_cases h1 : r.core.tail = r.core.head <;> simp [h1]
      · simp [h0]
    | pushSlice vals =>
      refine ⟨?_, rfl⟩
      simp only [stepSpscExt, stepExtPushSlice]
      cases vals with
      | nil => simp [stepSpsc]
      | cons v vs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        split <;> rfl
    | popSlice count =>
      refine ⟨?_, rfl⟩
      simp only [stepSpscExt, stepExtPopSlice]
      cases count with
      | zero => simp [stepSpsc]
      | succ c =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        by_cases hrf : (r.consCachedTail - r.core.head).toNat < c + 1 <;> simp [hrf]
  suffices h : ∀ (r : SpscExtRing k α) (m : ExtListModel (1 <<< k) α) (l : List (SpscOp α)),
      ExtRingRefines r m →
      ((l.map SpscExtOp.base).foldl stepSpscExt r).core = l.foldl stepSpsc r.core ∧
      ((l.map SpscExtOp.base).foldl stepExtList m).core = l.foldl stepList m.core by
    have h0 := runSpscExtFrom_refines hk initIdx ([] : List (SpscExtOp α))
    exact h _ _ ops h0
  intro r m l
  induction l generalizing r m with
  | nil => intro _; exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    intro hinv
    have hsb := hstep_base r m op hinv
    have hinv' := extStep_preserves_refines hk r m (.base op) hinv
    have hrec := ih (stepSpscExt r (.base op)) (stepExtList m (.base op)) hinv'
    simp only [List.map_cons, List.foldl_cons]
    rw [hsb.1, hsb.2] at hrec
    exact hrec

/-- `peek` and `peekSlice` leave the underlying ring (`head`, `tail`, `slots`, `popped`)
    completely unchanged and return the exact FIFO queue prefix across wrap-around. -/
theorem spsc_peek_preserves_ring_and_matches_prefix {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (initIdx : UInt64) (prefixOps : List (SpscExtOp α)) (count : Nat) :
    let r := runSpscExtFrom k initIdx prefixOps
    let m := runExtListModel (1 <<< k) prefixOps
    (stepSpscExt r .peek).core = r.core ∧
    (stepSpscExt r .peek).peeked = r.peeked ++ [m.core.queue.head?] ∧
    (stepSpscExt r (.peekSlice count)).core = r.core ∧
    (stepSpscExt r (.peekSlice count)).peeked = r.peeked ++ (m.core.queue.take count).map some := by
  intro r m
  have hinv := runSpscExtFrom_refines hk initIdx prefixOps
  have hp1 := extStep_preserves_refines hk r m .peek hinv
  have hp2 := extStep_preserves_refines hk r m (.peekSlice count) hinv
  have hpeek_eq : r.peeked = m.peeked := hinv.2.2.2.2.1
  have hcore1 : (stepSpscExt r .peek).core = r.core := by
    simp only [stepSpscExt, stepExtPeek]
    by_cases h0 : r.consCachedTail = r.core.head
    · simp only [h0, ↓reduceIte]
      by_cases h1 : r.core.tail = r.core.head <;> simp [h1]
    · simp [h0]
  have hcore2 : (stepSpscExt r (.peekSlice count)).core = r.core := by
    simp only [stepSpscExt, stepExtPeekSlice]
    cases count with
    | zero => simp
    | succ c =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_cases hrf : (r.consCachedTail - r.core.head).toNat < c + 1 <;> simp [hrf]
  refine ⟨hcore1, ?_, hcore2, ?_⟩
  · rw [hp1.2.2.2.2.1, hpeek_eq]; rfl
  · rw [hp2.2.2.2.2.1, hpeek_eq]; rfl

/-- `discard(count)` advances `head` by `min(count, len)`, drops the exact FIFO prefix from
    the reference queue, updates `discardedTotal`, and preserves `ExtRingRefines`. -/
theorem spsc_discard_refines_drop {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (initIdx : UInt64) (prefixOps : List (SpscExtOp α)) (count : Nat) :
    let r := runSpscExtFrom k initIdx prefixOps
    let m := runExtListModel (1 <<< k) prefixOps
    let r' := stepSpscExt r (.discard count)
    let m' := stepExtList m (.discard count)
    let n := min count (r.core.tail - r.core.head).toNat
    r'.core.head = r.core.head + n.toUInt64 ∧
    r'.core.tail = r.core.tail ∧
    r'.discardedTotal = r.discardedTotal + n ∧
    ExtRingRefines r' m' := by
  intro r m r' m' n
  have hinv := runSpscExtFrom_refines hk initIdx prefixOps
  have hinv' := extStep_preserves_refines hk r m (.discard count) hinv
  rcases hinv with ⟨hcore, _, _, hcSum, _⟩
  have hcSum' : (r.consCachedTail - r.core.head).toNat + (r.core.tail - r.consCachedTail).toNat =
      (r.core.tail - r.core.head).toNat := hcSum
  refine ⟨?_, ?_, ?_, hinv'⟩
  · simp only [r', stepSpscExt, stepExtDiscard]
    cases count with
    | zero => simp [n, nat_toUInt64_zero, u64_add_zero]
    | succ c =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_cases hrf : (r.consCachedTail - r.core.head).toNat < c + 1
      · simp [hrf, n]
      · simp only [hrf, ↓reduceIte]
        have hn_eq : n = c + 1 := Nat.min_eq_left (by omega)
        rw [hn_eq]
  · simp only [r', stepSpscExt, stepExtDiscard]
    cases count with
    | zero => simp
    | succ c =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_cases hrf : (r.consCachedTail - r.core.head).toNat < c + 1 <;> simp [hrf]
  · simp only [r', stepSpscExt, stepExtDiscard]
    cases count with
    | zero => simp [n]
    | succ c =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      by_cases hrf : (r.consCachedTail - r.core.head).toNat < c + 1
      · simp [hrf, n]
      · simp only [hrf, ↓reduceIte]
        have hn_eq : n = c + 1 := Nat.min_eq_left (by omega)
        rw [hn_eq]

/-- Consumer watermark lower bound: for any causal snapshot `tSnap` (`(tSnap - head) ≤ (tail - head)`)
    and across any trace, `0 ≤ consHwm ≤ trueHwm ≤ 2^k`. -/
theorem spsc_consumer_watermark_lower_bound {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (initIdx : UInt64) (ops : List (SpscExtOp α)) (tSnap : UInt64)
    (hcausal : (tSnap - (runSpscExtFrom k initIdx ops).core.head).toNat ≤
      ((runSpscExtFrom k initIdx ops).core.tail - (runSpscExtFrom k initIdx ops).core.head).toNat) :
    let r := runSpscExtFrom k initIdx ops
    r.consHwm ≤ r.trueHwm ∧
    max r.consHwm (tSnap - r.core.head).toNat ≤ r.trueHwm ∧
    r.trueHwm ≤ 2 ^ k := by
  dsimp only
  have hinv := runSpscExtFrom_refines hk initIdx ops
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, hchwm, htle, _, hlenLe⟩
  refine ⟨hchwm, ?_, htle⟩
  omega

/-- Producer refresh-sampled watermark soundness: at every Acquire refresh snapshot `hSnap`
    preceding `head` (`(head - hSnap) + (tail - head) = (tail - hSnap) ≤ 2^k`), the sampled
    occupancy satisfies `trueLen ≤ sampledOcc ≤ 2^k`, and across every trace `prodHwm ≤ 2^k`. -/
theorem spsc_producer_refreshed_watermark_sound {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (initIdx : UInt64) (ops : List (SpscExtOp α)) (hSnap : UInt64)
    (hcausal : ((runSpscExtFrom k initIdx ops).core.head - hSnap).toNat +
      ((runSpscExtFrom k initIdx ops).core.tail - (runSpscExtFrom k initIdx ops).core.head).toNat =
      ((runSpscExtFrom k initIdx ops).core.tail - hSnap).toNat)
    (hcapBound : ((runSpscExtFrom k initIdx ops).core.tail - hSnap).toNat ≤ 2 ^ k) :
    let r := runSpscExtFrom k initIdx ops
    let trueLen := (r.core.tail - r.core.head).toNat
    let sampledOcc := (r.core.tail - hSnap).toNat
    trueLen ≤ sampledOcc ∧
    sampledOcc ≤ 2 ^ k ∧
    max r.prodHwm sampledOcc ≤ 2 ^ k ∧
    r.prodHwm ≤ 2 ^ k := by
  dsimp only
  have hinv := runSpscExtFrom_refines hk initIdx ops
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hphwm, _⟩
  refine ⟨by omega, hcapBound, by omega, hphwm⟩

private theorem stepSpscExt_prodHwm_mono {k : Nat} {α : Type} (r : SpscExtRing k α)
    (op : SpscExtOp α) (hne : op ≠ .resetProdWatermark) :
    r.prodHwm ≤ (stepSpscExt r op).prodHwm := by
  cases op with
  | base bop =>
    cases bop with
    | push v =>
      simp only [stepSpscExt, stepExtPush]
      split
      · split <;> simp [Nat.le_max_left]
      · exact Nat.le_refl _
    | pop =>
      simp only [stepSpscExt, stepExtPop]
      split
      · split <;> exact Nat.le_refl _
      · exact Nat.le_refl _
    | pushSlice vals =>
      simp only [stepSpscExt, stepExtPushSlice]
      split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_max_left _ _
        · exact Nat.le_refl _
    | popSlice count =>
      simp only [stepSpscExt, stepExtPopSlice]
      split
      · exact Nat.le_refl _
      · split <;> exact Nat.le_refl _
  | peek =>
    simp only [stepSpscExt, stepExtPeek]
    split
    · split <;> exact Nat.le_refl _
    · exact Nat.le_refl _
  | peekSlice count =>
    simp only [stepSpscExt, stepExtPeekSlice]
    split
    · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
  | discard count =>
    simp only [stepSpscExt, stepExtDiscard]
    split
    · exact Nat.le_refl _
    · split <;> exact Nat.le_refl _
  | availableSlots => exact Nat.le_max_left _ _
  | readableLen => exact Nat.le_refl _
  | resetProdWatermark => exact absurd rfl hne
  | resetConsWatermark => exact Nat.le_refl _

private theorem stepSpscExt_consHwm_mono {k : Nat} {α : Type} (r : SpscExtRing k α)
    (op : SpscExtOp α) (hne : op ≠ .resetConsWatermark) :
    r.consHwm ≤ (stepSpscExt r op).consHwm := by
  cases op with
  | base bop =>
    cases bop with
    | push v =>
      simp only [stepSpscExt, stepExtPush]
      split
      · split <;> exact Nat.le_refl _
      · exact Nat.le_refl _
    | pop =>
      simp only [stepSpscExt, stepExtPop]
      split
      · split <;> exact Nat.le_max_left _ _
      · exact Nat.le_refl _
    | pushSlice vals =>
      simp only [stepSpscExt, stepExtPushSlice]
      split
      · exact Nat.le_refl _
      · split <;> exact Nat.le_refl _
    | popSlice count =>
      simp only [stepSpscExt, stepExtPopSlice]
      split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_max_left _ _
        · exact Nat.le_refl _
  | peek =>
    simp only [stepSpscExt, stepExtPeek]
    split
    · split <;> exact Nat.le_max_left _ _
    · exact Nat.le_refl _
  | peekSlice count =>
    simp only [stepSpscExt, stepExtPeekSlice]
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
  | discard count =>
    simp only [stepSpscExt, stepExtDiscard]
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
  | availableSlots => exact Nat.le_refl _
  | readableLen => exact Nat.le_max_left _ _
  | resetProdWatermark => exact Nat.le_refl _
  | resetConsWatermark => exact absurd rfl hne

/-- Watermarks are monotonically non-decreasing (`≤ 2^k`) within every reset-free epoch
    and reset cleanly to `0` on `resetProdWatermark` / `resetConsWatermark`. -/
theorem spsc_watermark_epoch_monotone {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (initIdx : UInt64) (prefixOps epochOps : List (SpscExtOp α)) :
    let r0 := runSpscExtFrom k initIdx prefixOps
    let r1 := runSpscExtFrom k initIdx (prefixOps ++ epochOps)
    ((∀ op ∈ epochOps, op ≠ .resetProdWatermark) → r0.prodHwm ≤ r1.prodHwm ∧ r1.prodHwm ≤ 2 ^ k) ∧
    ((∀ op ∈ epochOps, op ≠ .resetConsWatermark) → r0.consHwm ≤ r1.consHwm ∧ r1.consHwm ≤ 2 ^ k) ∧
    (stepSpscExt r0 .resetProdWatermark).prodHwm = 0 ∧
    (stepSpscExt r0 .resetConsWatermark).consHwm = 0 := by
  intro r0 r1
  have hfold : r1 = epochOps.foldl stepSpscExt r0 := by
    simp only [r0, r1, runSpscExtFrom, List.foldl_append]
  have hinv1 := runSpscExtFrom_refines hk initIdx (prefixOps ++ epochOps)
  rcases hinv1 with ⟨_, _, _, _, _, _, _, _, _, _, hchwm1, htle1, hphwm1, _⟩
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro hnoReset
    refine ⟨?_, hphwm1⟩
    rw [hfold]
    have hgen : ∀ (l : List (SpscExtOp α)) (s : SpscExtRing k α),
        (∀ op ∈ l, op ≠ .resetProdWatermark) → s.prodHwm ≤ (l.foldl stepSpscExt s).prodHwm := by
      intro l
      induction l with
      | nil => intro s _; exact Nat.le_refl _
      | cons op rest ih =>
        intro s hno
        have hstep := stepSpscExt_prodHwm_mono s op (hno op (List.mem_cons_self _ _))
        have hrec := ih (stepSpscExt s op) (fun x hx => hno x (List.mem_cons_of_mem _ hx))
        exact Nat.le_trans hstep hrec
    exact hgen epochOps r0 hnoReset
  · intro hnoReset
    refine ⟨?_, Nat.le_trans hchwm1 htle1⟩
    rw [hfold]
    have hgen : ∀ (l : List (SpscExtOp α)) (s : SpscExtRing k α),
        (∀ op ∈ l, op ≠ .resetConsWatermark) → s.consHwm ≤ (l.foldl stepSpscExt s).consHwm := by
      intro l
      induction l with
      | nil => intro s _; exact Nat.le_refl _
      | cons op rest ih =>
        intro s hno
        have hstep := stepSpscExt_consHwm_mono s op (hno op (List.mem_cons_self _ _))
        have hrec := ih (stepSpscExt s op) (fun x hx => hno x (List.mem_cons_of_mem _ hx))
        exact Nat.le_trans hstep hrec
    exact hgen epochOps r0 hnoReset

/-- Exact element conservation across all single, slice, peek, discard, and reset operations
    starting from any arbitrary wrapping `initIdx : UInt64`. -/
theorem spsc_telemetry_conservation {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (initIdx : UInt64) (ops : List (SpscExtOp α)) :
    let r := runSpscExtFrom k initIdx ops
    r.pushedTotal = r.poppedTotal + r.discardedTotal + (r.core.tail - r.core.head).toNat :=
  (runSpscExtFrom_refines hk initIdx ops).2.2.2.2.2.2.2.2.2.1

/-- Joint extended observation refinement: popped elements, peeked elements, true peak depth,
    conservation counters, and producer/consumer watermark bounds all refine `ExtListModel`
    from any wrapping `initIdx`. -/
theorem spsc_ext_observation_refinement_from {k : Nat} {α : Type} (hk : 1 ≤ k ∧ k ≤ 31)
    (initIdx : UInt64) (ops : List (SpscExtOp α)) :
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
    r.prodHwm ≤ 2 ^ k := by
  have hinv := runSpscExtFrom_refines hk initIdx ops
  rcases hinv with ⟨hcore, _, _, _, hpeek, hthwm, hpush, hpop, hdisc, _, hchwm, htle, hphwm, _⟩
  exact ⟨hcore.2.2.1, hpeek, hthwm, hpush, hpop, hdisc, hchwm, htle, hphwm⟩

end VerifiedRingbuf.Spsc
