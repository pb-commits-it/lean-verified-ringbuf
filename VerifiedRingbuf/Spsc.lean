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

end VerifiedRingbuf.Spsc
