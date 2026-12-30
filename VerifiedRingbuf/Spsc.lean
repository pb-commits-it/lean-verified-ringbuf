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

end VerifiedRingbuf.Spsc
