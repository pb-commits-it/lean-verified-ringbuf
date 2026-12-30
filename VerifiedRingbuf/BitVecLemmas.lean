/-
  VerifiedRingbuf.BitVecLemmas
  Shared modular arithmetic lemmas over fixed-width `UInt64` (`BitVec 64`).
-/

namespace VerifiedRingbuf.BitVecLemmas

theorem nat_and_two_pow_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]

theorem u64_add_sub_cancel (a b : UInt64) : a + (b - a) = b := by
  apply UInt64.eq_of_toBitVec_eq
  change a.toBitVec + (b.toBitVec - a.toBitVec) = b.toBitVec
  bv_omega

theorem u64_sub_self (a : UInt64) : a - a = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  change a.toBitVec - a.toBitVec = 0#64
  bv_omega

theorem u64_add_zero (a : UInt64) : a + 0 = a := by
  apply UInt64.eq_of_toBitVec_eq
  change a.toBitVec + 0#64 = a.toBitVec
  bv_omega

theorem u64_sub_add_one_eq (a b : UInt64) : (b + 1) - a = (b - a) + 1 := by
  apply UInt64.eq_of_toBitVec_eq
  change (b.toBitVec + 1#64) - a.toBitVec = (b.toBitVec - a.toBitVec) + 1#64
  bv_omega

theorem u64_sub_inc_head_eq (a b : UInt64) : b - (a + 1) = (b - a) - 1 := by
  apply UInt64.eq_of_toBitVec_eq
  change b.toBitVec - (a.toBitVec + 1#64) = (b.toBitVec - a.toBitVec) - 1#64
  bv_omega

theorem u64_add_one_add_nat (a : UInt64) (i : Nat) (hi : i + 1 < UInt64.size) :
    (a + 1) + i.toUInt64 = a + (i + 1).toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  have hi0 : i < UInt64.size := by omega
  change (a.toBitVec + 1#64) + BitVec.ofNat 64 i = a.toBitVec + BitVec.ofNat 64 (i + 1)
  bv_omega

theorem u64_eq_of_toNat_eq {a b : UInt64} (h : a.toNat = b.toNat) : a = b := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  exact h

theorem u64_sub_add_one_toNat {a b : UInt64} (hlt : (b - a).toNat < UInt64.size - 1) :
    ((b + 1) - a).toNat = (b - a).toNat + 1 := by
  rw [u64_sub_add_one_eq, UInt64.toNat_add]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1]
  have hsize : UInt64.size = 2 ^ 64 := rfl
  exact Nat.mod_eq_of_lt (by omega)

theorem u64_sub_inc_head_toNat {a b : UInt64} (hne : a ≠ b) :
    (b - (a + 1)).toNat = (b - a).toNat - 1 := by
  have hpos : 0 < (b - a).toNat := by
    cases h : (b - a).toNat with
    | zero =>
      have hba : b - a = 0 := u64_eq_of_toNat_eq h
      have hc := u64_add_sub_cancel a b
      rw [hba, u64_add_zero] at hc
      exact False.elim (hne hc)
    | succ _ => exact Nat.succ_pos _
  rw [u64_sub_inc_head_eq, UInt64.toNat_sub_of_le (b - a) 1 (by
    change (1 : UInt64).toNat ≤ (b - a).toNat
    simpa using hpos)]
  rfl

theorem mod_add_ne_of_lt {m a i d : Nat} (hi : i < d) (hd : d < m) :
    (a + d) % m ≠ (a + i) % m := by
  intro heq
  have h1 : (a + i + (d - i)) % m = (a + i) % m := by
    have : a + i + (d - i) = a + d := by omega
    rw [this, heq]
  have h2 : ((a + i) % m + (d - i)) % m = (a + i) % m := by
    rw [Nat.mod_add_mod]
    exact h1
  have hrem_lt : (a + i) % m < m := Nat.mod_lt _ (by omega)
  by_cases hsum : (a + i) % m + (d - i) < m
  · rw [Nat.mod_eq_of_lt hsum] at h2
    omega
  · have hsub : (a + i) % m + (d - i) - m < m := by omega
    have hmod : ((a + i) % m + (d - i)) % m = (a + i) % m + (d - i) - m := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt hsub
    rw [hmod] at h2
    omega

end VerifiedRingbuf.BitVecLemmas
