import Research.Zpd.AffineRankMonomialF2
import Research.Zpd.AffineRankMonomialFreeEquiv
import Research.Zpd.AffineRankMonomialS2Data

/-!
# Certificate soundness for the F₂, `s = 2` stratum

This file connects the finite `CertData` spanning certificate (over `Bool` and
bit masks) to the actual `F₂` subspace `KSpace F2`, its rank-two matrices, the
column plane `colPlane`, and the bad-plane set `BVec`.

The principal output is `span_rank_two_col_good_eq_top`: for every two-plane
`V ≤ F₂^5`, the rank-two matrices in `KSpace F2` whose column plane does not
belong to `BVec V` span `KSpace F2`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

namespace ZpdAffineRank.MonomialS2

open ZpdAffineRank.Monomial
open ZpdAffineRank.MonomialChar2

/-! ## Basic natural-number bit arithmetic -/

lemma bit_eq_zero_iff {b : Bool} {n : Nat} :
    Nat.bit b n = 0 ↔ b = false ∧ n = 0 := by
  cases b
  · constructor
    · intro h
      change 2 * n = 0 at h
      have hn : n = 0 := by
        rcases Nat.mul_eq_zero.mp h with h2 | hn
        · exact absurd h2 (by norm_num)
        · exact hn
      exact ⟨rfl, hn⟩
    · rintro ⟨_, hn⟩
      change 2 * n = 0
      rw [hn]
  · constructor
    · intro h
      change 2 * n + 1 = 0 at h
      exact absurd h (Nat.succ_ne_zero _)
    · rintro ⟨hf, _⟩
      cases hf

lemma bit_add_bit_eq_bit_or (b c : Bool) (n m : Nat)
    (h : (b && c) = false) :
    Nat.bit b n + Nat.bit c m = Nat.bit (b || c) (n + m) := by
  cases b <;> cases c
  · change 2 * n + 2 * m = Nat.bit false (n + m)
    rw [Nat.bit_false]
    ring
  · change 2 * n + (2 * m + 1) = Nat.bit true (n + m)
    rw [Nat.bit_true]
    ring
  · change (2 * n + 1) + 2 * m = Nat.bit true (n + m)
    rw [Nat.bit_true]
    ring
  · change true = false at h
    cases h

/-- Adding two natural numbers with disjoint binary supports is their bitwise
OR. -/
lemma add_eq_lor_of_land_eq_zero : ∀ n m : Nat, n &&& m = 0 → n + m = n ||| m := by
  intro n
  induction n using Nat.binaryRec with
  | zero =>
      intro m h
      rw [Nat.zero_and] at h
      rw [Nat.zero_add, Nat.zero_or]
  | bit b n ih =>
      intro m hm
      let m' := m.div2
      let c := m.bodd
      have hm_eq : Nat.bit c m' = m := Nat.bit_bodd_div2 m
      rw [← hm_eq] at hm ⊢
      rw [Nat.land_bit] at hm
      have hsplit := (bit_eq_zero_iff).mp hm
      have hbc : (b && c) = false := hsplit.1
      have hnm : (n &&& m') = 0 := hsplit.2
      have hih := ih m' hnm
      rw [Nat.lor_bit]
      calc
        Nat.bit b n + Nat.bit c m' = Nat.bit (b || c) (n + m') :=
          bit_add_bit_eq_bit_or b c n m' hbc
        _ = Nat.bit (b || c) (n ||| m') := by rw [hih]

lemma two_pow_land_two_pow_eq_zero {a b : Nat} (hab : a ≠ b) :
    (2 ^ a) &&& (2 ^ b) = 0 := by
  apply Nat.zero_of_testBit_eq_false
  intro k
  rw [Nat.testBit_land]
  by_cases hka : k = a
  · subst k
    rw [Nat.testBit_two_pow_self, Nat.testBit_two_pow_of_ne hab.symm]
    rfl
  · by_cases hkb : k = b
    · subst k
      rw [Nat.testBit_two_pow_of_ne hab, Nat.testBit_two_pow_self]
      rfl
    · rw [Nat.testBit_two_pow_of_ne (fun h => hka h.symm),
        Nat.testBit_two_pow_of_ne (fun h => hkb h.symm)]
      rfl

lemma testBit_pow_add {p q k : Nat} (hpq : p ≠ q) :
    (2 ^ p + 2 ^ q).testBit k = true ↔ k = p ∨ k = q := by
  have hland : (2 ^ p) &&& (2 ^ q) = 0 := two_pow_land_two_pow_eq_zero hpq
  rw [add_eq_lor_of_land_eq_zero _ _ hland, Nat.testBit_lor]
  by_cases hkp : k = p
  · subst k
    rw [Nat.testBit_two_pow_self]
    constructor
    · intro _; exact Or.inl rfl
    · intro _; rfl
  · by_cases hkq : k = q
    · subst k
      rw [Nat.testBit_two_pow_of_ne hpq, Nat.testBit_two_pow_self]
      constructor
      · intro _; exact Or.inr rfl
      · intro _; rfl
    · rw [Nat.testBit_two_pow_of_ne (fun h => hkp h.symm),
        Nat.testBit_two_pow_of_ne (fun h => hkq h.symm)]
      constructor
      · intro h; cases h
      · rintro (h | h)
        · exact absurd h hkp
        · exact absurd h hkq

/-! ## Conversion between Boolean bits and `F₂` -/

/-- The element of `F₂` encoded by a Boolean bit. -/
def bitF2 (b : Bool) : F2 := if b then 1 else 0

lemma f2_zero_ne_one : (0 : F2) ≠ 1 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_one] at hv
  norm_num at hv

lemma bitF2_inj {b c : Bool} (h : bitF2 b = bitF2 c) : b = c := by
  cases b <;> cases c
  · rfl
  · exact absurd h f2_zero_ne_one
  · exact absurd h.symm f2_zero_ne_one
  · rfl

lemma bitF2_bne (a b : Bool) : bitF2 (a != b) = bitF2 a + bitF2 b := by
  cases a <;> cases b <;> rfl

lemma bitF2_or (a b : Bool) : bitF2 (a || b) = bitF2 a + bitF2 b + bitF2 (a && b) := by
  cases a <;> cases b <;> rfl

lemma bitF2_eq_zero_iff (b : Bool) : bitF2 b = 0 ↔ b = false := by
  cases b
  · constructor
    · intro _; rfl
    · intro _; rfl
  · constructor
    · intro h
      exact absurd h.symm f2_zero_ne_one
    · intro h; cases h

/-- The five-bit vector over `F₂` encoded by a natural number. -/
def vecOfNat (n : Nat) : V5 :=
  fun i : Fin 5 => bitF2 (n.testBit i.val)

lemma vecOfNat_zero : vecOfNat 0 = 0 := by
  funext i
  simp only [vecOfNat, Nat.zero_testBit, bitF2, Bool.false_eq_true, ite_false,
    Pi.zero_apply]

lemma vecOfNat_xor (a b : Nat) : vecOfNat (a ^^^ b) = vecOfNat a + vecOfNat b := by
  funext i
  simp only [vecOfNat, Nat.testBit_xor, Pi.add_apply]
  exact bitF2_bne _ _

lemma vecOfNat_inj {a b : Nat} (ha : a < 32) (hb : b < 32)
    (h : vecOfNat a = vecOfNat b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 5
  · have hk' := congrFun h ⟨k, hk⟩
    simp only [vecOfNat] at hk'
    exact bitF2_inj hk'
  · have h32 : (32 : Nat) = 2 ^ 5 := by norm_num
    have hle : 5 ≤ k := Nat.le_of_not_gt hk
    have hpa : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hle
    have ha' : a < 2 ^ k := lt_of_lt_of_le (by simpa only [h32] using ha) hpa
    have hb' : b < 2 ^ k := lt_of_lt_of_le (by simpa only [h32] using hb) hpa
    rw [Nat.testBit_eq_false_of_lt ha', Nat.testBit_eq_false_of_lt hb']

lemma vecOfNat_ne_zero_of_lt {a : Nat} (ha : a < 32) (hne : a ≠ 0) :
    vecOfNat a ≠ 0 := by
  intro h
  have h0 : vecOfNat a = vecOfNat 0 := by
    rw [h, vecOfNat_zero]
  exact hne (vecOfNat_inj ha (by norm_num) h0)

lemma vecOfNat_ne_of_lt {a b : Nat} (ha : a < 32) (hb : b < 32)
    (hne : a ≠ b) : vecOfNat a ≠ vecOfNat b := by
  intro h
  exact hne (vecOfNat_inj ha hb h)


lemma f2_eq_zero_or_one (c : F2) : c = 0 ∨ c = 1 := by
  have hvlt : c.val < 2 := ZMod.val_lt c
  have hvle : c.val ≤ 1 := Nat.lt_succ_iff.mp (by simpa only [Nat.reduceSucc] using hvlt)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hvle with h0 | h1
  · exact Or.inl ((ZMod.val_eq_zero c).mp h0)
  · exact Or.inr ((ZMod.val_eq_one (by norm_num) c).mp h1)

/-- Linear independence over `F₂` of two distinct nonzero five-bit vectors. -/
lemma linearIndependent_vecOfNat {a b : Nat} (ha : a < 32) (hb : b < 32)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    LinearIndependent F2 (fun i : Fin 2 => if i.val = 0 then vecOfNat a else vecOfNat b) := by
  rw [linearIndependent_fin2]
  constructor
  · -- (`f 1 ≠ 0`)
    change vecOfNat b ≠ 0
    exact vecOfNat_ne_zero_of_lt hb hb0
  · intro c hc
    -- need `a • f 1 ≠ f 0`
    change c • vecOfNat b = vecOfNat a at hc
    rcases f2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul] at hc
      exact (vecOfNat_ne_zero_of_lt ha ha0) hc.symm
    · rw [one_smul] at hc
      exact vecOfNat_ne_of_lt hb ha hab.symm hc

/-! ## Matrices encoded by row-major bit masks -/

/-- The `5 × 5` matrix over `F₂` with row-major 25-bit mask `x`. -/
def f2MatOfMask (x : Nat) : Mat5 F2 :=
  fun i j : Fin 5 => bitF2 (x.testBit (5 * i.val + j.val))

/-- The outer-product matrix over `F₂` attached to the two Boolean column
vectors `u₁,u₂` and two Boolean row vectors `v₁,v₂`. -/
def uvMatF2 (u1 u2 v1 v2 : Nat) : Mat5 F2 :=
  fun i j : Fin 5 =>
    bitF2 ((u1.testBit i.val && v1.testBit j.val) !=
           (u2.testBit i.val && v2.testBit j.val))

lemma eq_of_not_bne {a b : Bool} (h : (!(a != b)) = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · rfl

lemma testBit_row_extract (x i j : Nat) (hj : j < 5) :
    ((x >>> (5 * i)) &&& 31).testBit j = x.testBit (5 * i + j) := by
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have h31 : (31 : Nat).testBit j = true := by
    have hsub : (31 : Nat) = 2 ^ 5 - 1 := rfl
    rw [hsub, Nat.testBit_two_pow_sub_one]
    simp only [hj]
    rfl
  rw [h31, Bool.and_true]

lemma rowOK_sound_f2 {x u1 u2 v1 v2 i : Nat} (hi : i < 5)
    (hrow : rowOK x u1 u2 v1 v2 i = true) :
    ∀ j : Fin 5, f2MatOfMask x ⟨i, hi⟩ j = uvMatF2 u1 u2 v1 v2 ⟨i, hi⟩ j := by
  intro j
  unfold rowOK at hrow
  have heq : ((x >>> (5 * i)) &&& 31) =
      ((if u1.testBit i then v1 else 0) ^^^ (if u2.testBit i then v2 else 0)) := by
    cases h : (((x >>> (5 * i)) &&& 31) ==
      ((if u1.testBit i then v1 else 0) ^^^ (if u2.testBit i then v2 else 0)))
    · rw [h] at hrow; contradiction
    · exact eq_of_beq h
  have htest := congrArg (fun n : Nat => n.testBit j.val) heq
  rw [testBit_row_extract x i j.val j.isLt] at htest
  unfold f2MatOfMask uvMatF2
  rw [htest, Nat.testBit_xor]
  have hb1 : (if u1.testBit i then v1 else 0).testBit j.val =
      (u1.testBit i && v1.testBit j.val) := by
    cases h1 : u1.testBit i
    · simp only [h1, ite_false, Bool.false_and]
      exact Nat.zero_testBit j.val
    · simp only [h1, ite_true]
      rw [Bool.true_and]
  have hb2 : (if u2.testBit i then v2 else 0).testBit j.val =
      (u2.testBit i && v2.testBit j.val) := by
    cases h2 : u2.testBit i
    · simp only [h2, ite_false, Bool.false_and]
      exact Nat.zero_testBit j.val
    · simp only [h2, ite_true]
      rw [Bool.true_and]
  rw [hb1, hb2]

lemma matrixEntryOK_sound {x u1 u2 v1 v2 : Nat}
    (h : matrixEntryOK x u1 u2 v1 v2 = true) :
    f2MatOfMask x = uvMatF2 u1 u2 v1 v2 := by
  unfold matrixEntryOK at h
  repeat rw [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  funext i j
  fin_cases i
  · exact rowOK_sound_f2 (by norm_num) h0 j
  · exact rowOK_sound_f2 (by norm_num) h1 j
  · exact rowOK_sound_f2 (by norm_num) h2 j
  · exact rowOK_sound_f2 (by norm_num) h3 j
  · exact rowOK_sound_f2 (by norm_num) h4 j

lemma ksOK_sound (x : Nat) (h : ksOK x = true) :
    f2MatOfMask x ∈ KSpace F2 := by
  rw [mem_KS_iff_char_two]
  unfold ksOK at h
  repeat rw [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  have hb0 : x.testBit 0 = false := by
    cases hb : x.testBit 0
    · rfl
    · rw [hb] at h0; contradiction
  have hb1 : x.testBit 1 = x.testBit 5 := eq_of_not_bne h1
  have hb2 : x.testBit 2 = (x.testBit 6 != x.testBit 10) := eq_of_not_bne h2
  have hb3 : x.testBit 3 = (x.testBit 7 != (x.testBit 11 != x.testBit 15)) :=
    eq_of_not_bne h3
  have hb4 : x.testBit 4 =
      (x.testBit 8 != (x.testBit 12 != (x.testBit 16 != x.testBit 20))) :=
    eq_of_not_bne h4
  have hf2 : bitF2 (x.testBit 2) =
      bitF2 (x.testBit 6) + bitF2 (x.testBit 10) := by
    rw [hb2, bitF2_bne]
  have hf3 : bitF2 (x.testBit 3) =
      bitF2 (x.testBit 7) + (bitF2 (x.testBit 11) + bitF2 (x.testBit 15)) := by
    rw [hb3, bitF2_bne, bitF2_bne]
  have hf4 : bitF2 (x.testBit 4) =
      bitF2 (x.testBit 8) + (bitF2 (x.testBit 12) +
        (bitF2 (x.testBit 16) + bitF2 (x.testBit 20))) := by
    rw [hb4, bitF2_bne, bitF2_bne, bitF2_bne]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold f2MatOfMask
    change bitF2 (x.testBit (5 * 0 + 0)) = 0
    rw [hb0]
    rfl
  · unfold f2MatOfMask
    change bitF2 (x.testBit (5 * 1 + 0)) = bitF2 (x.testBit (5 * 0 + 1))
    norm_num
    rw [hb1]
  · unfold f2MatOfMask
    change bitF2 (x.testBit (5 * 2 + 0)) =
      bitF2 (x.testBit (5 * 0 + 2)) + bitF2 (x.testBit (5 * 1 + 1))
    norm_num
    rw [hf2]
    have hcancel : bitF2 (x.testBit 6) + bitF2 (x.testBit 6) = 0 :=
      CharTwo.add_self_eq_zero _
    symm
    calc
      bitF2 (x.testBit 6) + bitF2 (x.testBit 10) + bitF2 (x.testBit 6)
          = bitF2 (x.testBit 6) + bitF2 (x.testBit 6) + bitF2 (x.testBit 10) := by
              abel
      _ = 0 + bitF2 (x.testBit 10) := by rw [hcancel]
      _ = bitF2 (x.testBit 10) := by rw [zero_add]
  · unfold f2MatOfMask
    change bitF2 (x.testBit (5 * 3 + 0)) =
      bitF2 (x.testBit (5 * 0 + 3)) + bitF2 (x.testBit (5 * 1 + 2)) +
        bitF2 (x.testBit (5 * 2 + 1))
    norm_num
    rw [hf3]
    have hc7 : bitF2 (x.testBit 7) + bitF2 (x.testBit 7) = 0 :=
      CharTwo.add_self_eq_zero _
    have hc11 : bitF2 (x.testBit 11) + bitF2 (x.testBit 11) = 0 :=
      CharTwo.add_self_eq_zero _
    symm
    calc
      bitF2 (x.testBit 7) + (bitF2 (x.testBit 11) + bitF2 (x.testBit 15)) +
          bitF2 (x.testBit 7) + bitF2 (x.testBit 11)
          = (bitF2 (x.testBit 7) + bitF2 (x.testBit 7)) +
              (bitF2 (x.testBit 11) + bitF2 (x.testBit 11)) +
              bitF2 (x.testBit 15) := by abel
      _ = 0 + 0 + bitF2 (x.testBit 15) := by rw [hc7, hc11]
      _ = bitF2 (x.testBit 15) := by rw [zero_add, zero_add]
  · unfold f2MatOfMask
    change bitF2 (x.testBit (5 * 4 + 0)) =
      bitF2 (x.testBit (5 * 0 + 4)) + bitF2 (x.testBit (5 * 1 + 3)) +
        bitF2 (x.testBit (5 * 2 + 2)) + bitF2 (x.testBit (5 * 3 + 1))
    norm_num
    rw [hf4]
    have hc8 : bitF2 (x.testBit 8) + bitF2 (x.testBit 8) = 0 :=
      CharTwo.add_self_eq_zero _
    have hc12 : bitF2 (x.testBit 12) + bitF2 (x.testBit 12) = 0 :=
      CharTwo.add_self_eq_zero _
    have hc16 : bitF2 (x.testBit 16) + bitF2 (x.testBit 16) = 0 :=
      CharTwo.add_self_eq_zero _
    symm
    calc
      bitF2 (x.testBit 8) + (bitF2 (x.testBit 12) +
            (bitF2 (x.testBit 16) + bitF2 (x.testBit 20))) +
          bitF2 (x.testBit 8) + bitF2 (x.testBit 12) + bitF2 (x.testBit 16)
          = (bitF2 (x.testBit 8) + bitF2 (x.testBit 8)) +
              (bitF2 (x.testBit 12) + bitF2 (x.testBit 12)) +
              (bitF2 (x.testBit 16) + bitF2 (x.testBit 16)) +
              bitF2 (x.testBit 20) := by abel
      _ = 0 + 0 + 0 + bitF2 (x.testBit 20) := by rw [hc8, hc12, hc16]
      _ = bitF2 (x.testBit 20) := by rw [zero_add, zero_add, zero_add]

lemma bitF2_mul (a b : Bool) : bitF2 a * bitF2 b = bitF2 (a && b) := by
  cases a <;> cases b <;> rfl

lemma dot_vecOfNat (a b : Nat) :
    dot (vecOfNat a) (vecOfNat b) = bitF2 (dotB a b) := by
  unfold dot dotB
  rw [Fin.sum_univ_five]
  simp only [vecOfNat, bitF2_mul]
  rw [bitF2_bne, bitF2_bne, bitF2_bne, bitF2_bne]
  abel

lemma dot_add_left (x y z : V5) :
    dot (x + y) z = dot x z + dot y z := by
  unfold dot
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_smul_left (c : F2) (x y : V5) :
    dot (c • x) y = c * dot x y := by
  unfold dot
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dot_linear_comb (c d : F2) (x y z : V5) :
    dot (c • x + d • y) z = c * dot x z + d * dot y z := by
  rw [dot_add_left, dot_smul_left, dot_smul_left]

/-! ## The rank-two matrix associated to a certificate tuple -/

/-- The `5 × 2` matrix with columns `vecOfNat a` and `vecOfNat b`. -/
def mat52Cols (a b : Nat) : Mat52 F2 :=
  fun (i : Fin 5) (k : Fin 2) => if k.val = 0 then vecOfNat a i else vecOfNat b i

lemma mat52Cols_col (a b : Nat) :
    (mat52Cols a b).col =
      fun k : Fin 2 => if k.val = 0 then vecOfNat a else vecOfNat b := by
  funext k i
  simp only [Matrix.col, Matrix.transpose_apply, mat52Cols, ite_apply]

lemma mat52Cols_rank_eq_two {a b : Nat} (ha : a < 32) (hb : b < 32)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    (mat52Cols a b).rank = 2 := by
  have hli : LinearIndependent F2 (mat52Cols a b).col := by
    rw [mat52Cols_col]
    exact linearIndependent_vecOfNat ha hb ha0 hb0 hab
  rw [← Matrix.finrank_span_range_col, finrank_span_eq_card hli]
  simp only [Fintype.card_fin]

lemma uvMatF2_eq_mul_transpose (u1 u2 v1 v2 : Nat) :
    uvMatF2 u1 u2 v1 v2 = mat52Cols u1 u2 * (mat52Cols v1 v2)ᵀ := by
  funext i j
  simp only [uvMatF2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    mat52Cols, vecOfNat, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
    ite_true, ite_false]
  rw [bitF2_mul, bitF2_mul, ← bitF2_bne]

lemma uvMatF2_rank_eq_two {u1 u2 v1 v2 : Nat}
    (hu1 : u1 < 32) (hu2 : u2 < 32) (hu10 : u1 ≠ 0) (hu20 : u2 ≠ 0)
    (hu12 : u1 ≠ u2)
    (hv1 : v1 < 32) (hv2 : v2 < 32) (hv10 : v1 ≠ 0) (hv20 : v2 ≠ 0)
    (hv12 : v1 ≠ v2) :
    (uvMatF2 u1 u2 v1 v2).rank = 2 := by
  let U := mat52Cols u1 u2
  let V := mat52Cols v1 v2
  have hU : U.rank = 2 := mat52Cols_rank_eq_two hu1 hu2 hu10 hu20 hu12
  have hV : V.rank = 2 := mat52Cols_rank_eq_two hv1 hv2 hv10 hv20 hv12
  have hVT : (Vᵀ).rank = 2 := by
    rw [Matrix.rank_transpose, hV]
  have hsurj : Function.Surjective (Vᵀ.mulVec) := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card]
    simpa only [Fintype.card_fin] using hVT
  rw [uvMatF2_eq_mul_transpose]
  change (U * Vᵀ).rank = 2
  rw [← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_mul,
    LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  rw [Matrix.finrank_range_mulVecLin]
  exact hU

lemma uvMatF2_colPlane_eq {u1 u2 v1 v2 : Nat}
    (hu1 : u1 < 32) (hu2 : u2 < 32) (hu10 : u1 ≠ 0) (hu20 : u2 ≠ 0)
    (hu12 : u1 ≠ u2)
    (hv1 : v1 < 32) (hv2 : v2 < 32) (hv10 : v1 ≠ 0) (hv20 : v2 ≠ 0)
    (hv12 : v1 ≠ v2)
    (C : KSpace F2) (hC : C.1 = uvMatF2 u1 u2 v1 v2) :
    colPlane C = Submodule.span F2 ({vecOfNat u1, vecOfNat u2} : Set V5) := by
  let U := mat52Cols u1 u2
  let V := mat52Cols v1 v2
  have hU : U.rank = 2 := mat52Cols_rank_eq_two hu1 hu2 hu10 hu20 hu12
  have hV : V.rank = 2 := mat52Cols_rank_eq_two hv1 hv2 hv10 hv20 hv12
  have hVT : (Vᵀ).rank = 2 := by
    rw [Matrix.rank_transpose, hV]
  have hsurj : Function.Surjective (Vᵀ.mulVec) := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card]
    simpa only [Fintype.card_fin] using hVT
  have hrangeC : LinearMap.range C.1.mulVecLin = LinearMap.range U.mulVecLin := by
    rw [hC, uvMatF2_eq_mul_transpose]
    change LinearMap.range (U * Vᵀ).mulVecLin = LinearMap.range U.mulVecLin
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr hsurj, Submodule.map_top]
  have hcol : colPlane C = LinearMap.range C.1.mulVecLin := by
    have hcolvec : (fun j : Fin 5 => fun i : Fin 5 => C.1 i j) = C.1.col := by
      funext j i
      simp only [Matrix.col, Matrix.transpose_apply]
    unfold colPlane
    rw [hcolvec, ← Matrix.range_mulVecLin C.1]
  have hrangeU : LinearMap.range U.mulVecLin =
      Submodule.span F2 ({vecOfNat u1, vecOfNat u2} : Set V5) := by
    rw [Matrix.range_mulVecLin]
    congr 1
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · simp only [Matrix.col, Matrix.transpose_apply, U, mat52Cols,
          Fin.val_zero, ite_true]
        exact Set.mem_insert _ _
      · simp only [Matrix.col, Matrix.transpose_apply, U, mat52Cols,
          Fin.val_one, Nat.one_ne_zero, ite_false]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hz
      rcases hz with hz | hz
      · refine ⟨0, ?_⟩
        simp only [Matrix.col, Matrix.transpose_apply, U, mat52Cols,
          Fin.val_zero, ite_true]
        exact hz.symm
      · refine ⟨1, ?_⟩
        simp only [Matrix.col, Matrix.transpose_apply, U, mat52Cols,
          Fin.val_one, Nat.one_ne_zero, ite_false]
        exact hz.symm
  rw [hcol, hrangeC, hrangeU]

lemma range_vecOfNat_pair (a b : Nat) :
    Set.range (fun k : Fin 2 => if k.val = 0 then vecOfNat a else vecOfNat b) =
      ({vecOfNat a, vecOfNat b} : Set V5) := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · simp only [Fin.val_zero, ite_true]
      exact Set.mem_insert _ _
    · simp only [Fin.val_one, Nat.one_ne_zero, ite_false]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · intro hz
    rcases hz with hz | hz
    · refine ⟨0, ?_⟩
      simp only [Fin.val_zero, ite_true]
      exact hz.symm
    · rw [Set.mem_singleton_iff] at hz
      subst z
      refine ⟨1, ?_⟩
      simp only [Fin.val_one, Nat.one_ne_zero, ite_false]

lemma isPlane2_span_vecOfNat {a b : Nat} (ha : a < 32) (hb : b < 32)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    IsPlane2 (Submodule.span F2 ({vecOfNat a, vecOfNat b} : Set V5)) := by
  unfold IsPlane2
  have hli := linearIndependent_vecOfNat (a := a) (b := b) ha hb ha0 hb0 hab
  rw [← range_vecOfNat_pair a b]
  rw [finrank_span_eq_card hli]
  simp only [Fintype.card_fin]

lemma span_u_not_mem_BVec {a b u1 u2 : Nat}
    (ha : a < 32) (hb : b < 32) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (hu1 : u1 < 32) (hu2 : u2 < 32) (hu10 : u1 ≠ 0) (hu20 : u2 ≠ 0)
    (hu12 : u1 ≠ u2)
    (hdet : detB a b u1 u2 = true) :
    Submodule.span F2 ({vecOfNat u1, vecOfNat u2} : Set V5) ∉
      BVec (Submodule.span F2 ({vecOfNat a, vecOfNat b} : Set V5)) := by
  intro hmem
  unfold BVec at hmem
  rcases hmem with ⟨_, v, hvV, hvne, hLle⟩
  rw [Submodule.mem_span_pair] at hvV
  rcases hvV with ⟨c, d, hcd⟩
  let L := Submodule.span F2 ({vecOfNat u1, vecOfNat u2} : Set V5)
  have hu1mem : vecOfNat u1 ∈ L := by
    apply Submodule.subset_span
    exact Set.mem_insert _ _
  have hu2mem : vecOfNat u2 ∈ L := by
    apply Submodule.subset_span
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hperp1 : dot v (vecOfNat u1) = 0 := hLle hu1mem
  have hperp2 : dot v (vecOfNat u2) = 0 := hLle hu2mem
  have hd1 : dot v (vecOfNat u1) = c * dot (vecOfNat a) (vecOfNat u1) +
      d * dot (vecOfNat b) (vecOfNat u1) := by
    rw [← hcd]
    exact dot_linear_comb c d (vecOfNat a) (vecOfNat b) (vecOfNat u1)
  have hd2 : dot v (vecOfNat u2) = c * dot (vecOfNat a) (vecOfNat u2) +
      d * dot (vecOfNat b) (vecOfNat u2) := by
    rw [← hcd]
    exact dot_linear_comb c d (vecOfNat a) (vecOfNat b) (vecOfNat u2)
  rcases f2_eq_zero_or_one c with rfl | rfl <;>
  rcases f2_eq_zero_or_one d with rfl | rfl
  · -- c = d = 0 contradicts v ≠ 0
    rw [zero_smul, zero_smul, add_zero] at hcd
    exact hvne hcd.symm
  · -- c = 0, d = 1, so v = vecOfNat b
    rw [zero_smul, one_smul, zero_add] at hcd
    rw [zero_mul, one_mul, zero_add] at hd1 hd2
    have hb1f : bitF2 (dotB b u1) = 0 := by
      rw [← dot_vecOfNat]
      simpa only [hcd] using hperp1
    have hb2f : bitF2 (dotB b u2) = 0 := by
      rw [← dot_vecOfNat]
      simpa only [hcd] using hperp2
    have hB1 : dotB b u1 = false := (bitF2_eq_zero_iff _).mp hb1f
    have hB2 : dotB b u2 = false := (bitF2_eq_zero_iff _).mp hb2f
    have hfalse : detB a b u1 u2 = false := by
      unfold detB
      rw [hB1, hB2]
      simp only [Bool.and_false]
      rfl
    rw [hfalse] at hdet
    exact Bool.noConfusion hdet
  · -- c = 1, d = 0, so v = vecOfNat a
    rw [one_smul, zero_smul, add_zero] at hcd
    rw [one_mul, zero_mul, add_zero] at hd1 hd2
    have ha1f : bitF2 (dotB a u1) = 0 := by
      rw [← dot_vecOfNat]
      simpa only [hcd] using hperp1
    have ha2f : bitF2 (dotB a u2) = 0 := by
      rw [← dot_vecOfNat]
      simpa only [hcd] using hperp2
    have hA1 : dotB a u1 = false := (bitF2_eq_zero_iff _).mp ha1f
    have hA2 : dotB a u2 = false := (bitF2_eq_zero_iff _).mp ha2f
    have hfalse : detB a b u1 u2 = false := by
      unfold detB
      rw [hA1, hA2]
      simp only [Bool.false_and]
      rfl
    rw [hfalse] at hdet
    exact Bool.noConfusion hdet
  · -- c = d = 1, so v = vecOfNat a + vecOfNat b
    rw [one_smul, one_smul] at hcd
    rw [one_mul, one_mul] at hd1 hd2
    have hsum1 : dot (vecOfNat a) (vecOfNat u1) +
        dot (vecOfNat b) (vecOfNat u1) = 0 := by
      rw [hd1] at hperp1
      exact hperp1
    have hsum2 : dot (vecOfNat a) (vecOfNat u2) +
        dot (vecOfNat b) (vecOfNat u2) = 0 := by
      rw [hd2] at hperp2
      exact hperp2
    have hbit1 : bitF2 (dotB a u1) + bitF2 (dotB b u1) = 0 := by
      rw [← dot_vecOfNat, ← dot_vecOfNat]
      exact hsum1
    have hbit2 : bitF2 (dotB a u2) + bitF2 (dotB b u2) = 0 := by
      rw [← dot_vecOfNat, ← dot_vecOfNat]
      exact hsum2
    have hEq1 : dotB a u1 = dotB b u1 :=
      bitF2_inj (eq_of_add_eq_zero_char2 hbit1)
    have hEq2 : dotB a u2 = dotB b u2 :=
      bitF2_inj (eq_of_add_eq_zero_char2 hbit2)
    have hfalse : detB a b u1 u2 = false := by
      unfold detB
      rw [← hEq2, ← hEq1, Bool.and_comm]
      cases dotB a u1 <;> cases dotB a u2 <;> rfl
    rw [hfalse] at hdet
    exact Bool.noConfusion hdet

/-! ## Soundness of the `CertData` finite checks -/

lemma bool_lt_sound {a b : Nat} (h : (a < b : Bool) = true) : a < b := by
  cases hd : Nat.decLt a b with
  | isTrue hp => exact hp
  | isFalse _ =>
      rw [hd] at h
      cases h

lemma bool_le_sound {a b : Nat} (h : (a ≤ b : Bool) = true) : a ≤ b := by
  cases hd : Nat.decLe a b with
  | isTrue hp => exact hp
  | isFalse _ =>
      rw [hd] at h
      cases h

lemma tupleStructOK_sound {t : CertTuple} (h : tupleStructOK t = true) :
    t.1 < (1 <<< 25) ∧
    t.2.1 < 32 ∧ t.2.2.1 < 32 ∧ t.2.2.2.1 < 32 ∧ t.2.2.2.2 < 32 ∧
    t.2.1 ≠ 0 ∧ t.2.2.1 ≠ 0 ∧ t.2.1 ≠ t.2.2.1 ∧
    t.2.2.2.1 ≠ 0 ∧ t.2.2.2.2 ≠ 0 ∧ t.2.2.2.1 ≠ t.2.2.2.2 ∧
    ksOK t.1 = true ∧ matrixEntryOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true := by
  unfold tupleStructOK at h
  repeat rw [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx, hu1⟩, hu2⟩, hv1⟩, hv2⟩,
    hu10⟩, hu20⟩, hu12⟩, hv10⟩, hv20⟩, hv12⟩, hks⟩, hentry⟩
  refine ⟨bool_lt_sound hx, bool_lt_sound hu1, bool_lt_sound hu2,
    bool_lt_sound hv1, bool_lt_sound hv2,
    bne_iff_ne.mp hu10, bne_iff_ne.mp hu20, bne_iff_ne.mp hu12,
    bne_iff_ne.mp hv10, bne_iff_ne.mp hv20, bne_iff_ne.mp hv12,
    hks, hentry⟩

lemma decompStructOK_sound {k : Nat} {d : List CertTuple}
    (h : decompStructOK k d = true) :
    xorTuples d = targetMask k ∧ ∀ t ∈ d, tupleStructOK t = true := by
  unfold decompStructOK at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hxor, hall⟩
  exact ⟨beq_iff_eq.mp hxor, List.all_eq_true.mp hall⟩

lemma decompsStructOK_sound : ∀ (k : Nat) (ds : List (List CertTuple)),
    decompsStructOK k ds = true →
    ∀ {j : Nat}, k ≤ j → j < 20 →
      ∃ d ∈ ds, xorTuples d = targetMask j ∧
        ∀ t ∈ d, tupleStructOK t = true := by
  intro k ds
  induction ds generalizing k with
  | nil =>
      intro h j hkj hjlt
      unfold decompsStructOK at h
      have hk : k = 20 := beq_iff_eq.mp h
      subst k
      exact absurd hjlt (not_lt_of_ge hkj)
  | cons d ds ih =>
      intro h j hkj hjlt
      unfold decompsStructOK at h
      rw [Bool.and_eq_true] at h
      rcases h with ⟨hhead, htail⟩
      have hhead' := decompStructOK_sound hhead
      by_cases hjk : j = k
      · subst j
        exact ⟨d, List.mem_cons.mpr (Or.inl rfl), hhead'.1, hhead'.2⟩
      · have hklt : k < j := lt_of_le_of_ne hkj (Ne.symm hjk)
        have hsucc : k + 1 ≤ j := Nat.succ_le_of_lt hklt
        rcases ih (k + 1) htail hsucc hjlt with ⟨e, he, hxor, htup⟩
        exact ⟨e, List.mem_cons_of_mem d he, hxor, htup⟩

lemma decsColOK_sound {a b : Nat} :
    ∀ {ds : List (List CertTuple)}, decsColOK a b ds = true →
      ∀ d ∈ ds, ∀ t ∈ d, detB a b t.2.1 t.2.2.1 = true := by
  intro ds
  induction ds with
  | nil =>
      intro h d hd
      exact absurd hd (List.not_mem_nil)
  | cons d ds ih =>
      intro h d' hd' t ht
      unfold decsColOK at h
      rw [Bool.and_eq_true] at h
      rcases h with ⟨hdec, htail⟩
      unfold decompColOK at hdec
      rcases List.mem_cons.mp hd' with rfl | hmem
      · unfold tupleColOK at hdec
        exact List.all_eq_true.mp hdec t ht
      · exact ih htail d' hmem t ht

lemma entryOK_sound {e : CertEntry} (h : entryOK e = true) :
    e.2.1 ≠ e.2.2.1 ∧ e.2.1 ≠ 0 ∧ e.2.2.1 ≠ 0 ∧
    decompsStructOK 0 e.2.2.2 = true ∧
    decsColOK e.2.1 e.2.2.1 e.2.2.2 = true := by
  unfold entryOK at h
  repeat rw [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨_, hab⟩, ha0⟩, hb0⟩, hdecomp⟩, hcol⟩
  exact ⟨bne_iff_ne.mp hab, bne_iff_ne.mp ha0, bne_iff_ne.mp hb0,
    hdecomp, hcol⟩

lemma certs_entryOK {e : CertEntry} (he : e ∈ certs) : entryOK e = true := by
  have hfull := fullCheck_true
  unfold fullCheck at hfull
  rw [Bool.and_eq_true] at hfull
  exact List.all_eq_true.mp hfull.1 e he

/-- Every certificate entry stores a basis pair in `{0,...,31}`. -/
def certBasesSmall : Bool :=
  certs.all (fun e => e.2.1 < 32 && e.2.2.1 < 32)

theorem certBasesSmall_true : certBasesSmall = true := rfl

lemma cert_bases_lt {e : CertEntry} (he : e ∈ certs) :
    e.2.1 < 32 ∧ e.2.2.1 < 32 := by
  have hsmall := certBasesSmall_true
  unfold certBasesSmall at hsmall
  have h := List.all_eq_true.mp hsmall e he
  rw [Bool.and_eq_true] at h
  exact ⟨bool_lt_sound h.1, bool_lt_sound h.2⟩

/-- A concrete check that every ordered pair of nonzero distinct vectors in
`F₂^5` lies in the plane of some certificate entry. -/
def inCertPlane (e : CertEntry) (x : Nat) : Bool :=
  (x == e.2.1) || (x == e.2.2.1) || (x == (e.2.1 ^^^ e.2.2.1))

def pairCoveredByCerts (a b : Nat) : Bool :=
  if a == 0 || b == 0 || a == b || a >= 32 || b >= 32 then true
  else certs.any (fun e => inCertPlane e a && inCertPlane e b)

def allPairsCoveredByCerts : Bool :=
  (List.range 32).all fun a => (List.range 32).all fun b =>
    pairCoveredByCerts a b

theorem allPairsCoveredByCerts_true : allPairsCoveredByCerts = true := rfl

lemma exists_cert_covering_pair {a b : Nat} (ha : a < 32) (hb : b < 32)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    ∃ e ∈ certs, inCertPlane e a = true ∧ inCertPlane e b = true := by
  have h := allPairsCoveredByCerts_true
  unfold allPairsCoveredByCerts at h
  have haMem : a ∈ List.range 32 := List.mem_range.mpr ha
  have hbMem : b ∈ List.range 32 := List.mem_range.mpr hb
  have h1 := List.all_eq_true.mp h a haMem
  have h2 := List.all_eq_true.mp h1 b hbMem
  unfold pairCoveredByCerts at h2
  have hcond : (a == 0 || b == 0 || a == b || (a >= 32 : Bool) ||
      (b >= 32 : Bool)) ≠ true := by
    intro hc
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hc
    rcases hc with (((⟨h⟩ | ⟨h⟩) | ⟨h⟩) | ⟨h⟩) | ⟨h⟩
    · exact ha0 (beq_iff_eq.mp h)
    · exact hb0 (beq_iff_eq.mp h)
    · exact hab (beq_iff_eq.mp h)
    · exact (not_lt_of_ge (bool_le_sound h)) ha
    · exact (not_lt_of_ge (bool_le_sound h)) hb
  rw [if_neg hcond] at h2
  rcases List.any_eq_true.mp h2 with ⟨e, he, hpred⟩
  rw [Bool.and_eq_true] at hpred
  exact ⟨e, he, hpred.1, hpred.2⟩

lemma inCertPlane_mem {e : CertEntry} {x : Nat} (h : inCertPlane e x = true) :
    vecOfNat x ∈
      Submodule.span F2 ({vecOfNat e.2.1, vecOfNat e.2.2.1} : Set V5) := by
  unfold inCertPlane at h
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · have hx : x = e.2.1 := beq_iff_eq.mp h
    rw [hx]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · have hx : x = e.2.2.1 := beq_iff_eq.mp h
    rw [hx]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · have hx : x = (e.2.1 ^^^ e.2.2.1) := beq_iff_eq.mp h
    rw [hx, vecOfNat_xor]
    exact (Submodule.span F2 _).add_mem
      (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

lemma cert_plane_span_eq {a b : Nat} {e : CertEntry} (he : e ∈ certs)
    (ha : a < 32) (hb : b < 32) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (haCov : inCertPlane e a = true) (hbCov : inCertPlane e b = true) :
    Submodule.span F2 ({vecOfNat a, vecOfNat b} : Set V5) =
      Submodule.span F2 ({vecOfNat e.2.1, vecOfNat e.2.2.1} : Set V5) := by
  have heok := entryOK_sound (certs_entryOK he)
  have heb := cert_bases_lt he
  have hle : Submodule.span F2 ({vecOfNat a, vecOfNat b} : Set V5) ≤
      Submodule.span F2 ({vecOfNat e.2.1, vecOfNat e.2.2.1} : Set V5) := by
    apply Submodule.span_le.mpr
    rintro z hz
    rcases hz with rfl | rfl
    · exact inCertPlane_mem haCov
    · exact inCertPlane_mem hbCov
  have hdim1 := isPlane2_span_vecOfNat (a := a) (b := b) ha hb ha0 hb0 hab
  have hdim2 := isPlane2_span_vecOfNat (a := e.2.1) (b := e.2.2.1)
    heb.1 heb.2 heok.2.1 heok.2.2.1 heok.1
  unfold IsPlane2 at hdim1 hdim2
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim1, hdim2])

/-! ## The basis vector of `KSpace F2` encoded by `targetMask` -/

lemma testBit_two_pow_eq_true {p k : Nat} :
    (2 ^ p).testBit k = true ↔ k = p := by
  by_cases hkp : k = p
  · subst k
    rw [Nat.testBit_two_pow_self]
    constructor
    · intro _; rfl
    · intro _; rfl
  · rw [Nat.testBit_two_pow_of_ne (fun h => hkp h.symm)]
    constructor
    · intro h; cases h
    · intro h; exact absurd h hkp

lemma finProdFinEquiv_val_local (i : Fin 5) (j : Fin 4) :
    (finProdFinEquiv (i, j)).val = 4 * i.val + j.val := by
  change j.val + 4 * i.val = 4 * i.val + j.val
  exact Nat.add_comm _ _

lemma freeIdxEquiv_val (k : Fin 20) :
    (freeIdxEquiv k).1.val = k.val / 4 ∧ (freeIdxEquiv k).2.val = k.val % 4 := by
  have hprod : finProdFinEquiv (freeIdxEquiv k) = k := by
    simp only [freeIdxEquiv]
    exact Equiv.apply_symm_apply (finProdFinEquiv (m := 5) (n := 4)) k
  have hv := congrArg Fin.val hprod
  rw [finProdFinEquiv_val_local] at hv
  have hj := (freeIdxEquiv k).2.isLt
  have hklt := k.isLt
  have hk : k.val = 4 * (freeIdxEquiv k).1.val + (freeIdxEquiv k).2.val := hv.symm
  have hdiv : k.val / 4 = (freeIdxEquiv k).1.val := by
    apply Nat.div_eq_of_lt_le
    · show (freeIdxEquiv k).1.val * 4 ≤ k.val
      rw [hk, Nat.mul_comm (freeIdxEquiv k).1.val 4]
      exact Nat.le_add_right _ _
    · rw [hk]
      have hlt : 4 * (freeIdxEquiv k).1.val + (freeIdxEquiv k).2.val <
          4 * (freeIdxEquiv k).1.val + 4 := Nat.add_lt_add_left hj _
      have heq : ((freeIdxEquiv k).1.val + 1) * 4 =
          4 * (freeIdxEquiv k).1.val + 4 := by ring
      rw [heq]
      exact hlt
  have hmod : k.val % 4 = (freeIdxEquiv k).2.val := by
    rw [hk, show 4 * (freeIdxEquiv k).1.val + (freeIdxEquiv k).2.val =
        (freeIdxEquiv k).2.val + (freeIdxEquiv k).1.val * 4 by ring]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  exact ⟨hdiv.symm, hmod.symm⟩

lemma bitF2_testBit_eq_ite {n k : Nat} (P : Prop) [Decidable P]
    (h : n.testBit k = true ↔ P) :
    bitF2 (n.testBit k) = if P then (1 : F2) else 0 := by
  by_cases hp : P
  · have ht : n.testBit k = true := h.mpr hp
    rw [ht]
    simp only [bitF2, hp, ite_true]
  · have ht : n.testBit k = false := by
      cases hb : n.testBit k
      · rfl
      · exact absurd (h.mp hb) hp
    rw [ht]
    simp only [bitF2, Bool.false_eq_true, hp, ite_false]

lemma targetMask_formula (k : Fin 20) :
    targetMask k.val =
      2 ^ (5 * (k.val / 4) + (k.val % 4 + 1)) +
        (if (k.val / 4) + (k.val % 4 + 1) < 5 then
          2 ^ (5 * ((k.val / 4) + (k.val % 4 + 1))) else 0) := by
  unfold targetMask
  dsimp only
  rw [Nat.one_shiftLeft]
  by_cases h : k.val / 4 + (k.val % 4 + 1) < 5 <;>
    simp only [h, ite_true, ite_false, Nat.one_shiftLeft]


lemma arith_mul5_add_iff {i j r c : Nat} (hj : j < 5) (hr : r < 5) (hc : c < 5) :
    5 * r + c = 5 * i + j ↔ r = i ∧ c = j := by
  constructor
  · intro h
    have hmod := congrArg (fun n : Nat => n % 5) h
    have hl : (5 * r + c) % 5 = c := by
      rw [show 5 * r + c = c + r * 5 by ring, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hc]
    have hr' : (5 * i + j) % 5 = j := by
      rw [show 5 * i + j = j + i * 5 by ring, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hj]
    have hcj : c = j := by
      rw [hl, hr'] at hmod
      exact hmod
    subst c
    have hcancel : 5 * r = 5 * i := by
      apply Nat.add_right_cancel (m := j)
      exact h
    have hri : r = i := Nat.mul_left_cancel (by norm_num) hcancel
    exact ⟨hri, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma arith_mul5_add_ne_mul5 {i j r c : Nat} (hcpos : 0 < c) (hc : c < 5) :
    5 * r + c ≠ 5 * (i + j) := by
  intro h
  have hmod := congrArg (fun n : Nat => n % 5) h
  have hl : (5 * r + c) % 5 = c := by
    rw [show 5 * r + c = c + r * 5 by ring, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hc]
  have hr' : (5 * (i + j)) % 5 = 0 := by
    rw [show 5 * (i + j) = (i + j) * 5 by ring, Nat.mul_mod_left]
  rw [hl, hr'] at hmod
  exact (Nat.ne_of_gt hcpos) hmod

lemma arith_mul5_ne_mul5_add {i j r : Nat} (hj : j < 5) (hjpos : 0 < j) :
    5 * r ≠ 5 * i + j := by
  intro h
  have hmod := congrArg (fun n : Nat => n % 5) h
  have hl : (5 * r) % 5 = 0 := by
    rw [show 5 * r = r * 5 by ring, Nat.mul_mod_left]
  have hr' : (5 * i + j) % 5 = j := by
    rw [show 5 * i + j = j + i * 5 by ring, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hj]
  rw [hl, hr'] at hmod
  exact (Nat.ne_of_gt hjpos) hmod.symm

lemma arith_mul5_eq_mul5 {i j r : Nat} :
    5 * r = 5 * (i + j) ↔ r = i + j := by
  constructor
  · intro h
    exact Nat.mul_left_cancel (by norm_num) h
  · intro h
    rw [h]

lemma f2MatOfMask_targetMask (k : Fin 20) :
    f2MatOfMask (targetMask k.val) =
      freeBasis F2 (freeIdxEquiv k).1 (freeIdxEquiv k).2 := by
  set i0 := (freeIdxEquiv k).1
  set j0 := (freeIdxEquiv k).2
  have hvals := freeIdxEquiv_val k
  have hi0 : i0.val = k.val / 4 := hvals.1
  have hj0 : j0.val = k.val % 4 := hvals.2
  have hjlt := j0.isLt
  have hi0lt := i0.isLt
  have hklt := k.isLt
  ext r c
  rw [freeBasis_apply, targetMask_formula, ← hi0, ← hj0]
  simp only [Nat.add_assoc]
  clear hi0 hj0
  unfold f2MatOfMask
  have hjpluslt : j0.val + 1 < 5 := Nat.succ_lt_succ hjlt
  have hjpluspos : 0 < j0.val + 1 := Nat.succ_pos _
  by_cases hcol : c.val = 0
  · -- first column
    have hc : c = 0 := Fin.ext hcol
    subst c
    simp only [Fin.val_zero, Nat.add_zero]
    by_cases hsum : i0.val + (j0.val + 1) < 5
    · have hnm : 5 * i0.val + (j0.val + 1) ≠ 5 * (i0.val + (j0.val + 1)) := by
        rw [Nat.mul_add]
        apply Nat.ne_of_lt
        apply Nat.add_lt_add_left
        simpa only [Nat.one_mul] using
          (Nat.mul_lt_mul_of_pos_right (by norm_num : (1 : Nat) < 5) (Nat.succ_pos _))
      have htest : (2 ^ (5 * i0.val + (j0.val + 1)) +
          2 ^ (5 * (i0.val + (j0.val + 1)))).testBit (5 * r.val) = true ↔
          (⟨i0.val + (j0.val + 1), hsum⟩ : Fin 5) = r := by
        rw [testBit_pow_add hnm]
        constructor
        · rintro (heq | heq)
          · exact absurd heq (arith_mul5_ne_mul5_add hjpluslt hjpluspos)
          · have hrv : r.val = i0.val + (j0.val + 1) :=
              (arith_mul5_eq_mul5).mp heq
            apply Fin.ext
            exact hrv.symm
        · intro hr
          right
          apply (arith_mul5_eq_mul5).mpr
          have hr' := congrArg Fin.val hr
          exact hr'.symm
      rw [if_pos hsum, dif_pos hsum]
      have hbit := bitF2_testBit_eq_ite
        (n := 2 ^ (5 * i0.val + (j0.val + 1)) +
            2 ^ (5 * (i0.val + (j0.val + 1))))
        (k := 5 * r.val)
        ((⟨i0.val + (j0.val + 1), hsum⟩ : Fin 5) = r) htest
      rw [hbit]
      have hfirst : ¬ (i0 = r ∧ colOf4 j0 = (0 : Fin 5)) := by
        rintro ⟨_, hc0⟩; exact (colOf4_ne_zero j0) hc0
      rw [if_neg hfirst, zero_add]
      simp only [and_true]
    · have htest : (2 ^ (5 * i0.val + (j0.val + 1)) + 0).testBit (5 * r.val) = true ↔
          False := by
        rw [add_zero]
        constructor
        · intro h
          have heq := (testBit_two_pow_eq_true).mp h
          exact (arith_mul5_ne_mul5_add (i := i0.val) (j := j0.val + 1)
            (r := r.val) hjpluslt hjpluspos) heq
        · intro h; exact h.elim
      have hbit := bitF2_testBit_eq_ite
        (n := 2 ^ (5 * i0.val + (j0.val + 1)) + 0)
        (k := 5 * r.val) False htest
      rw [if_neg hsum, dif_neg hsum]
      rw [hbit]
      simp only [ite_false]
      have hfirst : ¬ (i0 = r ∧ colOf4 j0 = (0 : Fin 5)) := by
        rintro ⟨_, hc0⟩; exact (colOf4_ne_zero j0) hc0
      rw [if_neg hfirst, zero_add]
  · -- a free column
    have hcne : (0 : Fin 5) ≠ c := by
      intro hc0; apply hcol; rw [← hc0]; rfl
    have hcpos : 0 < c.val := Nat.pos_of_ne_zero hcol
    have hclt : c.val < 5 := c.isLt
    by_cases hsum : i0.val + (j0.val + 1) < 5
    · have hnm : 5 * i0.val + (j0.val + 1) ≠ 5 * (i0.val + (j0.val + 1)) := by
        rw [Nat.mul_add]
        apply Nat.ne_of_lt
        apply Nat.add_lt_add_left
        simpa only [Nat.one_mul] using
          (Nat.mul_lt_mul_of_pos_right (by norm_num : (1 : Nat) < 5) (Nat.succ_pos _))
      have htest : (2 ^ (5 * i0.val + (j0.val + 1)) +
          2 ^ (5 * (i0.val + (j0.val + 1)))).testBit (5 * r.val + c.val) = true ↔
          (i0 = r ∧ colOf4 j0 = c) := by
        rw [testBit_pow_add hnm]
        constructor
        · rintro (heq | heq)
          · have hpair := (arith_mul5_add_iff hjpluslt r.isLt hclt).mp heq
            constructor
            · apply Fin.ext
              exact hpair.1.symm
            · apply Fin.ext
              simp only [colOf4_val]
              exact hpair.2.symm
          · exact absurd heq (arith_mul5_add_ne_mul5 hcpos hclt)
        · rintro ⟨hr, hc⟩
          left
          apply (arith_mul5_add_iff hjpluslt r.isLt hclt).mpr
          constructor
          · have hr' := congrArg Fin.val hr
            exact hr'.symm
          · have hc' := congrArg Fin.val hc
            simp only [colOf4_val] at hc'
            exact hc'.symm
      rw [if_pos hsum, dif_pos hsum]
      have hbit := bitF2_testBit_eq_ite
        (n := 2 ^ (5 * i0.val + (j0.val + 1)) +
            2 ^ (5 * (i0.val + (j0.val + 1))))
        (k := 5 * r.val + c.val) (i0 = r ∧ colOf4 j0 = c) htest
      rw [hbit]
      have hsecond0 : (if (⟨i0.val + (j0.val + 1), hsum⟩ : Fin 5) = r ∧
          (0 : Fin 5) = c then (1 : F2) else 0) = 0 := by
        rw [if_neg]; intro hh; exact hcne hh.2
      rw [hsecond0, add_zero]
    · have htest : (2 ^ (5 * i0.val + (j0.val + 1)) + 0).testBit
          (5 * r.val + c.val) = true ↔ (i0 = r ∧ colOf4 j0 = c) := by
        rw [add_zero]
        constructor
        · intro h
          have heq := (testBit_two_pow_eq_true).mp h
          have hpair := (arith_mul5_add_iff hjpluslt r.isLt hclt).mp heq
          constructor
          · apply Fin.ext
            exact hpair.1.symm
          · apply Fin.ext
            simp only [colOf4_val]
            exact hpair.2.symm
        · rintro ⟨hr, hc⟩
          apply testBit_two_pow_eq_true.mpr
          apply (arith_mul5_add_iff hjpluslt r.isLt hclt).mpr
          constructor
          · have hr' := congrArg Fin.val hr
            exact hr'.symm
          · have hc' := congrArg Fin.val hc
            simp only [colOf4_val] at hc'
            exact hc'.symm
      have hbit := bitF2_testBit_eq_ite
        (n := 2 ^ (5 * i0.val + (j0.val + 1)) + 0)
        (k := 5 * r.val + c.val) (i0 = r ∧ colOf4 j0 = c) htest
      rw [if_neg hsum, dif_neg hsum]
      rw [hbit]
      rw [add_zero]

lemma freeCoordEquiv_symm_single (k : Fin 20) :
    (freeCoordEquiv F2).symm (Pi.single k (1 : F2)) =
      ⟨freeBasis F2 (freeIdxEquiv k).1 (freeIdxEquiv k).2,
        freeBasis_mem_KSpace (K := F2) (freeIdxEquiv k).1 (freeIdxEquiv k).2⟩ := by
  apply Subtype.ext
  change freeMat F2 (fun i j =>
      (Pi.single k (1 : F2) : Fin 20 → F2) (finProdFinEquiv (i, j))) =
    freeBasis F2 (freeIdxEquiv k).1 (freeIdxEquiv k).2
  have hfun : (fun (i : Fin 5) (j : Fin 4) =>
      (Pi.single k (1 : F2) : Fin 20 → F2) (finProdFinEquiv (i, j))) =
      freeEntries (freeBasis F2 (freeIdxEquiv k).1 (freeIdxEquiv k).2) := by
    funext i j
    rw [Pi.single_apply, freeEntries, freeBasis_apply_free]
    have hiff : (finProdFinEquiv (i, j) = k) ↔
        (freeIdxEquiv k).1 = i ∧ (freeIdxEquiv k).2 = j := by
      constructor
      · intro h
        have h' : freeIdxEquiv k = (i, j) := by
          unfold freeIdxEquiv
          rw [Equiv.symm_apply_eq]
          exact h.symm
        rw [h']
        exact ⟨rfl, rfl⟩
      · rintro ⟨hi, hj⟩
        have hprod : (i, j) = freeIdxEquiv k := Prod.ext hi.symm hj.symm
        rw [hprod]
        simp only [freeIdxEquiv]
        exact Equiv.apply_symm_apply (finProdFinEquiv (m := 5) (n := 4)) k
    by_cases hcond : (finProdFinEquiv (i, j) = k)
    · have hcond' := hiff.mp hcond
      rw [if_pos hcond, if_pos hcond']
    · have hcond' : ¬ ((freeIdxEquiv k).1 = i ∧ (freeIdxEquiv k).2 = j) :=
        fun hh => hcond (hiff.mpr hh)
      rw [if_neg hcond, if_neg hcond']
  rw [hfun]
  exact freeMat_freeEntries (K := F2)
    (C := freeBasis F2 (freeIdxEquiv k).1 (freeIdxEquiv k).2)
    (freeBasis_mem_KSpace (K := F2) (freeIdxEquiv k).1 (freeIdxEquiv k).2)

/-! ## Sums of bitmask matrices -/

lemma f2MatOfMask_zero : f2MatOfMask 0 = 0 := by
  funext i j
  simp only [f2MatOfMask, Matrix.zero_apply, Nat.zero_testBit]
  rfl

lemma f2MatOfMask_xor (a b : Nat) :
    f2MatOfMask (a ^^^ b) = f2MatOfMask a + f2MatOfMask b := by
  funext i j
  simp only [f2MatOfMask, Matrix.add_apply, Nat.testBit_xor]
  exact bitF2_bne _ _

lemma foldl_xorTuples_aux : ∀ (d : List CertTuple) (acc : Nat),
    List.foldl (fun (a : Nat) (t : CertTuple) => a ^^^ t.1) acc d =
      acc ^^^ xorTuples d := by
  intro d
  induction d with
  | nil =>
      intro acc
      simp only [List.foldl_nil, xorTuples, Nat.xor_zero]
  | cons t ts ih =>
      intro acc
      have hcons : xorTuples (t :: ts) = t.1 ^^^ xorTuples ts := by
        unfold xorTuples
        rw [List.foldl_cons, Nat.zero_xor]
        exact ih t.1
      rw [List.foldl_cons, ih (acc ^^^ t.1), hcons, ← Nat.xor_assoc]

lemma f2MatOfMask_xorTuples (d : List CertTuple) :
    f2MatOfMask (xorTuples d) =
      (d.map (fun t : CertTuple => f2MatOfMask t.1)).sum := by
  induction d with
  | nil =>
      simp only [xorTuples, List.foldl_nil, f2MatOfMask_zero,
        List.map_nil, List.sum_nil]
  | cons t ts ih =>
      have hcons : xorTuples (t :: ts) = t.1 ^^^ xorTuples ts := by
        unfold xorTuples
        rw [List.foldl_cons, Nat.zero_xor]
        exact foldl_xorTuples_aux ts t.1
      rw [hcons, f2MatOfMask_xor, ih]
      simp only [List.map_cons, List.sum_cons]

/-- The element of `KSpace F2` attached to a row-major 25-bit mask. -/
def maskKS (x : Nat) (hx : ksOK x = true) : KSpace F2 :=
  ⟨f2MatOfMask x, ksOK_sound x hx⟩

/-- The `k`-th standard basis vector of `KSpace F2` under the free-coordinate
equivalence. -/
noncomputable def targetKS (k : Fin 20) : KSpace F2 :=
  (freeCoordEquiv F2).symm (Pi.single k (1 : F2))

lemma freeCoordEquiv_targetKS (k : Fin 20) :
    freeCoordEquiv F2 (targetKS k) = Pi.single k (1 : F2) := by
  unfold targetKS
  exact (freeCoordEquiv F2).apply_symm_apply _ 

lemma targetKS_val (k : Fin 20) :
    (targetKS k).1 = f2MatOfMask (targetMask k.val) := by
  have h1 := freeCoordEquiv_symm_single k
  unfold targetKS
  rw [h1]
  exact (f2MatOfMask_targetMask k).symm

lemma list_sum_coe {α : Type*} (d : List α) (f : α → KSpace F2) :
    ((d.map f).sum).1 = (d.map (fun t => (f t).1)).sum := by
  induction d with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      change (f t).1 + ((List.map f ts).sum).1 =
        (f t).1 + (List.map (fun t => (f t).1) ts).sum
      rw [ih]

/-! ## The spanning set certified by `CertData` -/

/-- The rank-two matrices in `KSpace F2` whose column plane is not bad for the
two-plane spanned by `vecOfNat a` and `vecOfNat b`. -/
def ColGood (a b : Nat) : Set (KSpace F2) :=
  {C | C.1.rank = 2 ∧
    colPlane C ∉ BVec (Submodule.span F2 ({vecOfNat a, vecOfNat b} : Set V5))}

lemma tupleMatrix_mem_colGood {a b : Nat} {t : CertTuple}
    (ha : a < 32) (hb : b < 32) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (ht : tupleStructOK t = true) (hdet : detB a b t.2.1 t.2.2.1 = true) :
    maskKS t.1 (tupleStructOK_sound ht).2.2.2.2.2.2.2.2.2.2.2.1 ∈ ColGood a b := by
  rcases tupleStructOK_sound ht with
    ⟨hx, hu1, hu2, hv1, hv2, hu10, hu20, hu12, hv10, hv20, hv12, hks, hentry⟩
  constructor
  · have hmat : f2MatOfMask t.1 = uvMatF2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 :=
      matrixEntryOK_sound hentry
    change (f2MatOfMask t.1).rank = 2
    rw [hmat]
    exact uvMatF2_rank_eq_two hu1 hu2 hu10 hu20 hu12 hv1 hv2 hv10 hv20 hv12
  · have hmat : f2MatOfMask t.1 = uvMatF2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 :=
      matrixEntryOK_sound hentry
    have hcol := uvMatF2_colPlane_eq hu1 hu2 hu10 hu20 hu12 hv1 hv2 hv10 hv20 hv12
      (maskKS t.1 (tupleStructOK_sound ht).2.2.2.2.2.2.2.2.2.2.2.1) hmat
    rw [hcol]
    exact span_u_not_mem_BVec ha hb ha0 hb0 hab hu1 hu2 hu10 hu20 hu12 hdet

lemma sumMask_mem_span_colGood {a b : Nat}
    (ha : a < 32) (hb : b < 32) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (d : List CertTuple)
    (hall : ∀ t ∈ d, tupleStructOK t = true)
    (hdet : ∀ t ∈ d, detB a b t.2.1 t.2.2.1 = true) :
    ∃ L : KSpace F2,
      L ∈ Submodule.span F2 (ColGood a b) ∧
      L.1 = (d.map (fun t : CertTuple => f2MatOfMask t.1)).sum := by
  induction d with
  | nil =>
      refine ⟨0, (Submodule.span F2 (ColGood a b)).zero_mem, ?_⟩
      simp only [List.map_nil, List.sum_nil]
      rfl
  | cons t ts ih =>
      have ht : tupleStructOK t = true := hall t (List.mem_cons.mpr (Or.inl rfl))
      have hdt : detB a b t.2.1 t.2.2.1 = true :=
        hdet t (List.mem_cons.mpr (Or.inl rfl))
      have hts : ∀ u ∈ ts, tupleStructOK u = true := by
        intro u hu; exact hall u (List.mem_cons_of_mem t hu)
      have hdts : ∀ u ∈ ts, detB a b u.2.1 u.2.2.1 = true := by
        intro u hu; exact hdet u (List.mem_cons_of_mem t hu)
      rcases ih hts hdts with ⟨L, hLW, hLval⟩
      refine ⟨maskKS t.1 (tupleStructOK_sound ht).2.2.2.2.2.2.2.2.2.2.2.1 + L, ?_, ?_⟩
      · apply (Submodule.span F2 (ColGood a b)).add_mem ?_ hLW
        apply Submodule.subset_span
        exact tupleMatrix_mem_colGood ha hb ha0 hb0 hab ht hdt
      · simp only [Submodule.coe_add, hLval, List.map_cons, List.sum_cons]
        change f2MatOfMask t.1 +
            (List.map (fun u : CertTuple => f2MatOfMask u.1) ts).sum =
          f2MatOfMask t.1 +
            (List.map (fun u : CertTuple => f2MatOfMask u.1) ts).sum
        rfl

lemma targetKS_mem_span_colGood {a b : Nat}
    (ha : a < 32) (hb : b < 32) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    {ds : List (List CertTuple)}
    (hdecomp : decompsStructOK 0 ds = true)
    (hcol : decsColOK a b ds = true) (k : Fin 20) :
    targetKS k ∈ Submodule.span F2 (ColGood a b) := by
  rcases decompsStructOK_sound 0 ds hdecomp (j := k.val)
      (Nat.zero_le _) k.isLt with ⟨d, hdd, hxor, htup⟩
  have hdet : ∀ t ∈ d, detB a b t.2.1 t.2.2.1 = true :=
    decsColOK_sound hcol d hdd
  rcases sumMask_mem_span_colGood ha hb ha0 hb0 hab d htup hdet with ⟨L, hLW, hLval⟩
  have hmat : (targetKS k).1 = (d.map (fun t : CertTuple => f2MatOfMask t.1)).sum := by
    rw [targetKS_val k, ← hxor, f2MatOfMask_xorTuples]
  have hEq : targetKS k = L := by
    apply Subtype.ext
    rw [hmat, hLval]
  rw [hEq]
  exact hLW

lemma span_eq_top_of_targetKS_mem (W : Submodule F2 (KSpace F2))
    (hW : ∀ k : Fin 20, targetKS k ∈ W) : W = ⊤ := by
  let e := freeCoordEquiv F2
  let U := W.map e.toLinearMap
  have hU : U = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    have hv : v = ∑ k : Fin 20, v k • Pi.single k (1 : F2) := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl, mul_one]
      · intro k _ hkj
        rw [if_neg (Ne.symm hkj), mul_zero]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    rw [hv]
    apply U.sum_mem
    intro k _
    apply U.smul_mem
    apply Submodule.mem_map.mpr
    refine ⟨targetKS k, hW k, ?_⟩
    change (freeCoordEquiv F2) (targetKS k) = Pi.single k (1 : F2)
    rw [freeCoordEquiv_targetKS]
  rw [Submodule.eq_top_iff']
  intro C
  have hmem : e C ∈ U := by
    rw [hU]
    trivial
  rcases Submodule.mem_map.mp hmem with ⟨C', hC'W, hC'eq⟩
  have hCC' : C' = C := e.injective hC'eq
  rw [← hCC']
  exact hC'W

theorem span_colGood_cert_basis (e : CertEntry) (he : e ∈ certs) :
    Submodule.span F2 (ColGood e.2.1 e.2.2.1) = ⊤ := by
  have heok := entryOK_sound (certs_entryOK he)
  have heb := cert_bases_lt he
  apply span_eq_top_of_targetKS_mem
  intro k
  exact targetKS_mem_span_colGood heb.1 heb.2 heok.2.1 heok.2.2.1 heok.1
    heok.2.2.2.1 heok.2.2.2.2 k

theorem span_colGood_eq_top {a b : Nat} (ha : a < 32) (hb : b < 32)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
    Submodule.span F2 (ColGood a b) = ⊤ := by
  rcases exists_cert_covering_pair ha hb ha0 hb0 hab with ⟨e, he, haCov, hbCov⟩
  have hspanEq := cert_plane_span_eq he ha hb ha0 hb0 hab haCov hbCov
  have hset : ColGood a b = ColGood e.2.1 e.2.2.1 := by
    ext C
    simp only [ColGood, Set.mem_setOf_eq]
    rw [hspanEq]
  rw [hset]
  exact span_colGood_cert_basis e he

/-- The `D_2^{(2)}(V_A,V_B)` spanning statement used in Proposition
`prop:monomial-s2`. -/
theorem span_D2Set_eq_top {a b : Nat} (ha : a < 32) (hb : b < 32)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (VB : Submodule F2 V5) :
    Submodule.span F2
      {C : KSpace F2 | C ∈ D2Set
        (Submodule.span F2 ({vecOfNat a, vecOfNat b} : Set V5)) VB} = ⊤ := by
  have htop := span_colGood_eq_top ha hb ha0 hb0 hab
  apply top_unique
  rw [← htop]
  apply Submodule.span_mono
  intro C hC
  rcases hC with ⟨hrank, hnot⟩
  change C.1.rank = 2 ∧
    (colPlane C ∉ BVec (Submodule.span F2 ({vecOfNat a, vecOfNat b} : Set V5)) ∨
      rowPlane C ∉ BVec VB)
  exact ⟨hrank, Or.inl hnot⟩

lemma vecOfNat_surj_lt (v : V5) : ∃ n : Nat, n < 32 ∧ vecOfNat n = v := by
  let f : Fin 32 → V5 := fun n => vecOfNat n.val
  have hinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    exact vecOfNat_inj a.isLt b.isLt hab
  have hcard : Fintype.card (Fin 32) = Fintype.card V5 := by
    rw [Fintype.card_fin]
    change 32 = Fintype.card (Fin 5 → F2)
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  rcases hbij.2 v with ⟨n, hn⟩
  exact ⟨n.val, n.isLt, hn⟩

lemma linearEquiv_symm_fin2 {M : Type*} [AddCommGroup M] [Module F2 M]
    (e : M ≃ₗ[F2] (Fin 2 → F2)) (v : Fin 2 → F2) :
    e.symm v = v 0 • e.symm (Pi.single 0 (1 : F2)) +
      v 1 • e.symm (Pi.single 1 (1 : F2)) := by
  have hv : v = ∑ k : Fin 2, v k • Pi.single k (1 : F2) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, mul_one]
    · intro k _ hkj
      rw [if_neg (Ne.symm hkj), mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  conv_lhs => rw [hv]
  rw [Fin.sum_univ_two, map_add, map_smul, map_smul]

lemma plane_has_vecOfNat_basis {V : Submodule F2 V5} (hV : IsPlane2 V) :
    ∃ a b : Nat, ∃ ha : a < 32, ∃ hb : b < 32,
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      V = Submodule.span F2 ({vecOfNat a, vecOfNat b} : Set V5) := by
  have hfin : Module.finrank F2 V = 2 := hV
  let e : V ≃ₗ[F2] (Fin 2 → F2) :=
    LinearEquiv.ofFinrankEq V (Fin 2 → F2) (by
      rw [hfin, Module.finrank_fin_fun])
  let l0 : V := e.symm (Pi.single 0 (1 : F2))
  let l1 : V := e.symm (Pi.single 1 (1 : F2))
  have he0 : e l0 = Pi.single 0 (1 : F2) := by
    unfold l0
    exact e.apply_symm_apply _
  have he1 : e l1 = Pi.single 1 (1 : F2) := by
    unfold l1
    exact e.apply_symm_apply _
  have hl0nz : (l0 : V5) ≠ 0 := by
    intro h0
    have hz : l0 = 0 := Subtype.ext h0
    have h := congrArg e hz
    rw [he0, map_zero] at h
    have hs := congrFun h 0
    simp only [Pi.single_apply, Pi.zero_apply, Fin.val_zero, if_pos rfl] at hs
    exact one_ne_zero hs
  have hl1nz : (l1 : V5) ≠ 0 := by
    intro h0
    have hz : l1 = 0 := Subtype.ext h0
    have h := congrArg e hz
    rw [he1, map_zero] at h
    have hs := congrFun h 1
    simp only [Pi.single_apply, Pi.zero_apply, if_pos rfl] at hs
    exact one_ne_zero hs
  have hl01 : (l0 : V5) ≠ (l1 : V5) := by
    intro h0
    have heq : l0 = l1 := Subtype.ext h0
    have h := congrArg e heq
    rw [he0, he1] at h
    have hs := congrFun h 1
    simp only [Pi.single_apply, Fin.val_one, Nat.one_ne_zero,
      if_false, if_pos rfl] at hs
    exact one_ne_zero hs.symm
  rcases vecOfNat_surj_lt (l0 : V5) with ⟨a, ha, haeq⟩
  rcases vecOfNat_surj_lt (l1 : V5) with ⟨b, hb, hbeq⟩
  have ha0 : a ≠ 0 := by
    intro hzero
    apply hl0nz
    rw [← haeq, hzero, vecOfNat_zero]
  have hb0 : b ≠ 0 := by
    intro hzero
    apply hl1nz
    rw [← hbeq, hzero, vecOfNat_zero]
  have hab : a ≠ b := by
    intro heq
    apply hl01
    rw [← haeq, ← hbeq, heq]
  refine ⟨a, b, ha, hb, ha0, hb0, hab, ?_⟩
  apply le_antisymm
  · intro z hz
    rw [Submodule.mem_span_pair]
    have hdecomp := linearEquiv_symm_fin2 e (e ⟨z, hz⟩)
    have hval := congrArg Subtype.val hdecomp
    have hzval : z = (e ⟨z, hz⟩ 0) • (l0 : V5) +
        (e ⟨z, hz⟩ 1) • (l1 : V5) := by
      have h2 := congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)
      rw [hval] at h2
      simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h2.symm
    rw [hzval]
    refine ⟨e ⟨z, hz⟩ 0, e ⟨z, hz⟩ 1, ?_⟩
    rw [haeq, hbeq]
  · apply Submodule.span_le.mpr
    intro z hz
    rcases hz with rfl | rfl
    · rw [haeq]
      exact l0.2
    · rw [hbeq]
      exact l1.2

theorem span_colGood_of_isPlane2 {V : Submodule F2 V5} (hV : IsPlane2 V) :
    Submodule.span F2
      {C : KSpace F2 | C.1.rank = 2 ∧ colPlane C ∉ BVec V} = ⊤ := by
  rcases plane_has_vecOfNat_basis hV with
    ⟨a, b, ha, hb, ha0, hb0, hab, hVeq⟩
  have htop := span_colGood_eq_top ha hb ha0 hb0 hab
  have hset : {C : KSpace F2 | C.1.rank = 2 ∧ colPlane C ∉ BVec V} =
      ColGood a b := by
    ext C
    simp only [ColGood, Set.mem_setOf_eq]
    rw [hVeq]
  rw [hset]
  exact htop

end ZpdAffineRank.MonomialS2
