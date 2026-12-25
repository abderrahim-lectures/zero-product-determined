import Mathlib

/-!
# Bit-sliced truth tables on `F₂^n`

This module provides `Nat`-based truth tables used to verify finite
assertions uniformly over all `2^n` vectors.  Bit `x` of a truth table
represents the truth value at input `x`.
-/

open Nat

/-- Boolean truth value of a decidable proposition (bdec). -/
def bdec (P : Prop) [Decidable P] : Bool := if P then true else false

lemma bdec_true {P : Prop} [Decidable P] : bdec P = true ↔ P := by
  unfold bdec
  by_cases h : P <;> simp [h]

lemma bdec_false {P : Prop} [Decidable P] : bdec P = false ↔ ¬ P := by
  unfold bdec
  by_cases h : P <;> simp [h]

lemma bdecOfTrue {P : Prop} [Decidable P] (h : P) : bdec P = true :=
  bdec_true.mpr h

lemma bdecOfFalse {P : Prop} [Decidable P] (h : ¬ P) : bdec P = false :=
  bdec_false.mpr h

set_option linter.unusedVariables false

namespace ZpdAffineRank
namespace Monomial
namespace S0Bits

/-- All ones on `2^n` bits. -/
def fullMask (n : Nat) : Nat := (1 <<< (1 <<< n)) - 1

/-- Repeated doubling of a periodic pattern. -/
def repeatMask : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | s+1, shift, m => repeatMask s (shift*2) (m ||| (m <<< shift))

/-- Base pattern of the `j`-th coordinate on one period of length `2^{j+1}`. -/
def baseBit (j : Nat) : Nat :=
  let H := 1 <<< j
  ((1 <<< H) - 1) <<< H

/-- Truth table of the `j`-th bit on `{0,...,2^n-1}`. -/
def bitMask (n j : Nat) : Nat :=
  if h : j < n then
    repeatMask (n - j - 1) (1 <<< (j+1)) (baseBit j)
  else 0

/-- A contiguous block of coordinate truth tables. -/
def masksFrom (n : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | j, k+1 => bitMask n j :: masksFrom n (j+1) k

/-- The `n` coordinate truth tables for `F₂^n`. -/
def coordMasks (n : Nat) : List Nat := masksFrom n 0 n

/-- XOR of the truth tables selected by the bits of `u`. -/
def xorIndexed (u : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | j, m::ms =>
      (if u.testBit j then m else 0) ^^^ xorIndexed u (j+1) ms

lemma baseBit_eq (j : Nat) :
    baseBit j = (2^(2^j) - 1) <<< 2^j := by
  unfold baseBit
  have h : (1 <<< j) = 2^j := by simp [Nat.shiftLeft_eq]
  rw [h]
  simp [Nat.shiftLeft_eq]

lemma baseBit_testBit (j x : Nat) (hx : x < 2^(j+1)) :
    (baseBit j).testBit x = bdec (2^j ≤ x) := by
  rw [baseBit_eq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hge : 2^j ≤ x
  · have hge' : x ≥ 2^j := hge
    have hlt : x - 2^j < 2^j := by
      have h2 : 2^(j+1) = 2^j * 2 := by rw [Nat.pow_succ]
      have hx' : x < 2^j + 2^j := by
        rw [h2, Nat.mul_comm] at hx
        simpa [Nat.two_mul] using hx
      exact (Nat.sub_lt_iff_lt_add' hge).mpr hx' 
    rw [bdecOfTrue hge]
    simp only [hge', hlt]
    rfl
  · have hnot : ¬ x ≥ 2^j := hge
    rw [bdecOfFalse hge]
    simp only [hnot]
    change (false && (if x - 2^j < 2^j then true else false)) = false
    rw [Bool.false_and]

lemma testBit_or_shift_two (m P y : Nat) (hm : m < 2^P) (hy : y < 2*P) :
    (m ||| (m <<< P)).testBit y =
      if y < P then m.testBit y else m.testBit (y - P) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hyP : y < P
  · have hnot : ¬ (P ≤ y) := Nat.not_le_of_gt hyP
    rw [if_pos hyP]
    simp only [hnot]
    change (m.testBit y || (false && m.testBit (y - P))) = m.testBit y
    rw [Bool.false_and, Bool.or_false]
  · have hyPge : P ≤ y := Nat.le_of_not_gt hyP
    have hyPge' : y ≥ P := hyPge
    have hmfalse : m.testBit y = false := by
      apply Nat.testBit_eq_false_of_lt
      exact lt_of_lt_of_le hm (Nat.pow_le_pow_right Nat.zero_lt_two hyPge)
    rw [if_neg hyP]
    simp only [hyPge', hmfalse]
    change (false || (true && m.testBit (y - P))) = m.testBit (y - P)
    rw [Bool.false_or, Bool.true_and]

lemma or_shift_bound (m P : Nat) (hm : m < 2^P) :
    (m ||| (m <<< P)) < 2^(2*P) := by
  apply Nat.or_lt_two_pow
  · have hle : P ≤ 2*P := by linarith
    exact lt_of_lt_of_le hm (Nat.pow_le_pow_right Nat.zero_lt_two hle)
  · have hle : m <<< P = m * 2^P := by rw [Nat.shiftLeft_eq]
    rw [hle]
    calc m * 2^P < 2^P * 2^P :=
          Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos P)
      _ = 2^(P + P) := by rw [← Nat.pow_add]
      _ = 2^(2*P) := by ring_nf

lemma repeatMask_spec (s : Nat) (shift p0 : Nat) (m : Nat) (f : Nat → Nat → Bool)
    (hp0 : 0 < p0)
    (hshift : p0 ∣ shift)
    (hm : ∀ x < shift, m.testBit x = f p0 (x % p0))
    (hbound : m < 2^shift) :
    ∀ x < shift * 2^s, (repeatMask s shift m).testBit x = f p0 (x % p0) := by
  induction s generalizing shift m with
  | zero =>
      intro x hx
      simp only [repeatMask, Nat.pow_zero, Nat.mul_one] at hx ⊢
      exact hm x hx
  | succ s ih =>
      intro x hx
      change (repeatMask s (shift*2) (m ||| (m <<< shift))).testBit x =
        f p0 (x % p0)
      have hshift' : p0 ∣ shift*2 := by
        obtain ⟨q, rfl⟩ := hshift
        exact ⟨q*2, by ring⟩
      have hm' : ∀ y < shift*2, (m ||| (m <<< shift)).testBit y = f p0 (y % p0) := by
        intro y hy
        rw [testBit_or_shift_two m shift y hbound (by linarith)]
        by_cases hyS : y < shift
        · rw [if_pos hyS]
          exact hm y hyS
        · have hySge : shift ≤ y := Nat.le_of_not_gt hyS
          have hy' : y < shift + shift := by
            rw [Nat.mul_comm] at hy
            simpa [Nat.two_mul] using hy
          have hysub : y - shift < shift := Nat.sub_lt_left_of_lt_add hySge hy' 
          have hmod : (y - shift) % p0 = y % p0 := by
            have hshiftmod : shift % p0 = 0 := by
              obtain ⟨q, hq⟩ := hshift
              rw [hq, Nat.mul_mod_right]
            have hyeq : y = (y - shift) + shift := (Nat.sub_add_cancel hySge).symm
            calc (y - shift) % p0
                = ((y - shift) % p0 + 0) % p0 := by rw [Nat.add_zero, Nat.mod_mod]
              _ = ((y - shift) % p0 + shift % p0) % p0 := by rw [hshiftmod]
              _ = ((y - shift) + shift) % p0 := by rw [← Nat.add_mod]
              _ = y % p0 := by rw [← hyeq]
          rw [if_neg hyS, hm (y - shift) hysub, hmod]
      have hbound' : (m ||| (m <<< shift)) < 2^(shift*2) := by
        have := or_shift_bound m shift hbound
        simpa [Nat.mul_comm] using this
      have hx' : x < (shift*2) * 2^s := by
        have hpow : (shift*2) * 2^s = shift * 2^(s+1) := by
          rw [Nat.pow_succ]; ring
        rw [hpow]; exact hx
      exact ih (shift*2) (m ||| (m <<< shift)) hshift' hm' hbound' x hx'

lemma mod_two_pow_testBit_eq (x j : Nat) :
    bdec (2^j ≤ x % 2^(j+1)) = x.testBit j := by
  have hr : x % 2^(j+1) < 2^(j+1) := Nat.mod_lt x (Nat.two_pow_pos _)
  have hmod : (x % 2^(j+1)).testBit j = x.testBit j := by
    have h := Nat.testBit_mod_two_pow x (j+1) j
    have hjlt : j < j+1 := Nat.lt_succ_self j
    rw [h]
    simp only [hjlt]
    change (true && x.testBit j) = x.testBit j
    rw [Bool.true_and]
  by_cases h : 2^j ≤ x % 2^(j+1)
  · have hb := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hr
    rw [bdecOfTrue h, ← hmod]
    exact hb.symm
  · have hpow : 2^(j+1) = 2^j * 2 := by rw [Nat.pow_succ]
    have hlt : x % 2^(j+1) < 2^j := by
      rw [hpow] at hr
      linarith [Nat.not_le.mp h]
    have hb := Nat.testBit_lt_two_pow hlt
    rw [bdecOfFalse h, ← hmod]
    exact hb.symm

lemma bitMask_testBit (n j x : Nat) (hx : x < 2^n) (hj : j < n) :
    (bitMask n j).testBit x = x.testBit j := by
  unfold bitMask
  rw [dif_pos hj]
  have hshift : 1 <<< (j+1) = 2^(j+1) := by simp [Nat.shiftLeft_eq]
  rw [hshift]
  have hbase_bound : baseBit j < 2^(2^(j+1)) := by
    rw [baseBit_eq]
    have hsh : (2^(2^j) - 1) <<< 2^j < 2^(2^(j+1)) := by
      rw [Nat.shiftLeft_eq]
      calc (2^(2^j) - 1) * 2^(2^j)
          < 2^(2^j) * 2^(2^j) := by
            apply Nat.mul_lt_mul_of_pos_right
            · exact Nat.sub_lt (Nat.two_pow_pos _) (by norm_num)
            · exact Nat.two_pow_pos _
        _ = 2^(2^j + 2^j) := by rw [← Nat.pow_add]
        _ = 2^(2^(j+1)) := by congr 1; rw [Nat.pow_succ]; ring
    exact hsh
  have hbase : ∀ x < 2^(j+1), (baseBit j).testBit x =
      (fun (p0 : Nat) (y : Nat) => bdec (2^j ≤ y)) (2^(j+1)) (x % 2^(j+1)) := by
    intro y hy
    rw [baseBit_testBit j y hy]
    have hmod : y % 2^(j+1) = y := Nat.mod_eq_of_lt hy
    rw [hmod]
  have hp0 : 0 < 2^(j+1) := Nat.two_pow_pos _
  have hspec := repeatMask_spec (n - j - 1) (2^(j+1)) (2^(j+1)) (baseBit j)
      (fun p0 y => bdec (2^j ≤ y)) hp0 (dvd_refl _) hbase hbase_bound x ?_
  · rw [hspec]
    rw [← mod_two_pow_testBit_eq x j]
  · have hle : j+1 ≤ n := Nat.succ_le_of_lt hj
    have hpowle : 2^(j+1) * 2^(n - j - 1) = 2^n := by
      rw [← Nat.pow_add]
      congr 1
      rw [Nat.sub_sub]
      exact Nat.add_sub_of_le hle
    rw [hpowle]
    exact hx

end S0Bits
end Monomial
end ZpdAffineRank

namespace ZpdAffineRank
namespace Monomial
namespace S0Bits

/-- XOR of the bits of the first `k` bits of `u` met with those of `x`. -/
def xorBitsRange (u x : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | j, k+1 => xor (u.testBit j && x.testBit j) (xorBitsRange u x (j+1) k)

/-- XOR of the first `k` bits of `a`. -/
def xorBits (a : Nat) : Nat → Bool
  | 0 => false
  | k+1 => xor (a.testBit 0) (xorBits (a >>> 1) k)

lemma testBit_xorIndexed_masksFrom (u x n j k : Nat)
    (hx : x < 2^n) (hk : j + k ≤ n) :
    (xorIndexed u j (masksFrom n j k)).testBit x = xorBitsRange u x j k := by
  induction k generalizing j with
  | zero => simp [xorIndexed, masksFrom, xorBitsRange]
  | succ k ih =>
      simp only [masksFrom, xorIndexed, xorBitsRange]
      rw [Nat.testBit_xor]
      have hj : j < n := by linarith
      rw [ih (j+1) (by linarith)]
      by_cases hu : u.testBit j
      · have hcond : (if u.testBit j then bitMask n j else 0) = bitMask n j := by
          simp [hu]
        rw [hcond, bitMask_testBit n j x hx hj, hu]
        simp only [Bool.true_and]
      · have hu' : u.testBit j = false := Bool.eq_false_iff.mpr hu
        have hcond : (if u.testBit j then bitMask n j else 0) = 0 := by
          simp [hu']
        rw [hcond, Nat.zero_testBit]
        simp [hu']

lemma and_shiftRight_comm (u x j : Nat) :
    ((u >>> j) &&& (x >>> j)) >>> 1 = (u >>> (j+1)) &&& (x >>> (j+1)) := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [Nat.testBit_shiftRight, Nat.testBit_and]
  have h : j + (1 + t) = j + 1 + t := by ring
  rw [h]

lemma xorBitsRange_shift (u x j k : Nat) :
    xorBitsRange u x j k = xorBits ((u >>> j) &&& (x >>> j)) k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
      simp only [xorBitsRange, xorBits]
      rw [ih (j+1)]
      have hbit : ((u >>> j) &&& (x >>> j)).testBit 0 =
          (u.testBit j && x.testBit j) := by
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
        simp only [Nat.add_zero]
      rw [hbit, and_shiftRight_comm]

lemma xorBitsRange_eq_xorBits (u x n : Nat) :
    xorBitsRange u x 0 n = xorBits (u &&& x) n := by
  have h := xorBitsRange_shift u x 0 n
  simpa using h

end S0Bits
end Monomial
end ZpdAffineRank
