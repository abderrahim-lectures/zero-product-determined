import Research.Zpd.AffineRankMonomialS2ScalarCheck
import Research.Zpd.AffineRankMonomialS2Cert

/-!
# Bridge from the finite `2 × 2` Boolean checks to linear-functional lemmas

This file turns the reflection checks of `ScalarCheck` into concrete
surjectivity statements for maps on `M₂(F₂)`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace ZpdAffineRank.MonomialDeg

open ZpdAffineRank.Monomial
open ZpdAffineRank.MonomialS2
open ZpdAffineRank.ScalarDeg

-- use actual F2 from Monomial

/-- Four-bit encoding of a `2 × 2` matrix over `F₂`. -/
def decodeMat2 (n : Nat) : Mat2 F2 :=
  fun i j => bitF2 (n.testBit (2 * i.val + j.val))

/-- Boolean values of the four entries of a linear functional on `M₂(F₂)`. -/
def boolVal (c : F2) : Bool := if c = 1 then true else false

/-- Four-bit mask of a linear functional on `M₂(F₂)`. -/
def maskOf (f : Mat2 F2 →ₗ[F2] F2) : Nat :=
  Nat.bit (boolVal (f (Matrix.single 0 0 (1 : F2))))
    (Nat.bit (boolVal (f (Matrix.single 0 1 (1 : F2))))
      (Nat.bit (boolVal (f (Matrix.single 1 0 (1 : F2))))
        (Nat.bit (boolVal (f (Matrix.single 1 1 (1 : F2)))) 0)))

lemma bitF2_boolVal (c : F2) : bitF2 (boolVal c) = c := by
  rcases f2_eq_zero_or_one c with rfl | rfl
  · rfl
  · rfl

lemma testBit_maskOf_zero (f : Mat2 F2 →ₗ[F2] F2) :
    (maskOf f).testBit 0 = boolVal (f (Matrix.single 0 0 (1 : F2))) := by
  unfold maskOf
  rw [Nat.testBit_bit_zero]

lemma testBit_maskOf_one (f : Mat2 F2 →ₗ[F2] F2) :
    (maskOf f).testBit 1 = boolVal (f (Matrix.single 0 1 (1 : F2))) := by
  unfold maskOf
  rw [Nat.testBit_bit_succ, Nat.testBit_bit_zero]

lemma testBit_maskOf_two (f : Mat2 F2 →ₗ[F2] F2) :
    (maskOf f).testBit 2 = boolVal (f (Matrix.single 1 0 (1 : F2))) := by
  unfold maskOf
  rw [Nat.testBit_bit_succ, Nat.testBit_bit_succ, Nat.testBit_bit_zero]

lemma testBit_maskOf_three (f : Mat2 F2 →ₗ[F2] F2) :
    (maskOf f).testBit 3 = boolVal (f (Matrix.single 1 1 (1 : F2))) := by
  unfold maskOf
  rw [Nat.testBit_bit_succ, Nat.testBit_bit_succ, Nat.testBit_bit_succ,
    Nat.testBit_bit_zero]

lemma decodeMat2_eq_sum (n : Nat) :
    decodeMat2 n =
      bitF2 (n.testBit 0) • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : F2) +
      bitF2 (n.testBit 1) • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : F2) +
      bitF2 (n.testBit 2) • Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : F2) +
      bitF2 (n.testBit 3) • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : F2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [decodeMat2, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul] <;>
    norm_num

lemma testBit_encoded4_zero (b0 b1 b2 b3 : Bool) :
    (((if b0 then 1 else 0) + (if b1 then 2 else 0) +
        (if b2 then 4 else 0) + (if b3 then 8 else 0)).testBit 0) = b0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

lemma testBit_encoded4_one (b0 b1 b2 b3 : Bool) :
    (((if b0 then 1 else 0) + (if b1 then 2 else 0) +
        (if b2 then 4 else 0) + (if b3 then 8 else 0)).testBit 1) = b1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

lemma testBit_encoded4_two (b0 b1 b2 b3 : Bool) :
    (((if b0 then 1 else 0) + (if b1 then 2 else 0) +
        (if b2 then 4 else 0) + (if b3 then 8 else 0)).testBit 2) = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

lemma testBit_encoded4_three (b0 b1 b2 b3 : Bool) :
    (((if b0 then 1 else 0) + (if b1 then 2 else 0) +
        (if b2 then 4 else 0) + (if b3 then 8 else 0)).testBit 3) = b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

lemma bitF2_dot4_mask (f : Mat2 F2 →ₗ[F2] F2) (n : Nat) :
    bitF2 (dot4 (maskOf f) n) =
      bitF2 (n.testBit 0) * f (Matrix.single 0 0 (1 : F2)) +
      bitF2 (n.testBit 1) * f (Matrix.single 0 1 (1 : F2)) +
      bitF2 (n.testBit 2) * f (Matrix.single 1 0 (1 : F2)) +
      bitF2 (n.testBit 3) * f (Matrix.single 1 1 (1 : F2)) := by
  simp only [dot4, testBit_maskOf_zero, testBit_maskOf_one,
    testBit_maskOf_two, testBit_maskOf_three, bitF2_bne,
    ← bitF2_mul, bitF2_boolVal]
  ring

/-- Evaluation of a linear functional at a coded matrix equals the Boolean
dot product with its mask. -/
lemma eval_decodeMat2 (f : Mat2 F2 →ₗ[F2] F2) (n : Nat) :
    f (decodeMat2 n) = bitF2 (dot4 (maskOf f) n) := by
  rw [decodeMat2_eq_sum]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [bitF2_dot4_mask]

/-- Coding is compatible with `2 × 2` matrix multiplication. -/
lemma decodeMat2_mul2 (x y : Nat) :
    decodeMat2 (mul2 x y) = decodeMat2 x * decodeMat2 y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [decodeMat2, mul2, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.zero_add, Nat.mul_one,
      Nat.add_zero]
  · rw [testBit_encoded4_zero, bitF2_bne, ← bitF2_mul, ← bitF2_mul]
  · rw [testBit_encoded4_one, bitF2_bne, ← bitF2_mul, ← bitF2_mul]
  · rw [testBit_encoded4_two, bitF2_bne, ← bitF2_mul, ← bitF2_mul]
  · rw [testBit_encoded4_three, bitF2_bne, ← bitF2_mul, ← bitF2_mul]

lemma dot4_zero (n : Nat) : dot4 0 n = false := by
  unfold dot4
  rfl

/-- Four-bit code of a matrix over `F₂`. -/
def codeOfMat (M : Mat2 F2) : Nat :=
  Nat.bit (boolVal (M 0 0))
    (Nat.bit (boolVal (M 0 1))
      (Nat.bit (boolVal (M 1 0))
        (Nat.bit (boolVal (M 1 1)) 0)))

lemma decodeMat2_codeOfMat (M : Mat2 F2) : decodeMat2 (codeOfMat M) = M := by
  ext i j
  fin_cases i <;> fin_cases j
  · change bitF2 ((codeOfMat M).testBit 0) = M 0 0
    unfold codeOfMat
    rw [Nat.testBit_bit_zero, bitF2_boolVal]
  · change bitF2 ((codeOfMat M).testBit 1) = M 0 1
    unfold codeOfMat
    rw [Nat.testBit_bit_succ, Nat.testBit_bit_zero, bitF2_boolVal]
  · change bitF2 ((codeOfMat M).testBit 2) = M 1 0
    unfold codeOfMat
    rw [Nat.testBit_bit_succ, Nat.testBit_bit_succ, Nat.testBit_bit_zero,
      bitF2_boolVal]
  · change bitF2 ((codeOfMat M).testBit 3) = M 1 1
    unfold codeOfMat
    rw [Nat.testBit_bit_succ, Nat.testBit_bit_succ, Nat.testBit_bit_succ,
      Nat.testBit_bit_zero, bitF2_boolVal]

lemma maskOf_ne_zero {f : Mat2 F2 →ₗ[F2] F2} (hf : f ≠ 0) : maskOf f ≠ 0 := by
  intro h0
  apply hf
  apply LinearMap.ext
  intro M
  have h := eval_decodeMat2 f (codeOfMat M)
  rw [decodeMat2_codeOfMat, h0, dot4_zero] at h
  rw [h]
  rfl

lemma nat_bit4_lt16 (b0 b1 b2 b3 : Bool) :
    Nat.bit b0 (Nat.bit b1 (Nat.bit b2 (Nat.bit b3 0))) < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> norm_num [Nat.bit]

lemma maskOf_lt16 (f : Mat2 F2 →ₗ[F2] F2) : maskOf f < 16 := by
  unfold maskOf
  exact nat_bit4_lt16 _ _ _ _

def glList : List Nat := [6, 7, 9, 11, 13, 14]
def r1List : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
def bit16List : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

lemma anyGL_eq (f : Nat → Nat → Bool) :
    anyGL f = glList.any (fun x => glList.any (fun y => f x y)) := by
  simp only [anyGL, glList, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]

lemma allR1_eq (f : Nat → Bool) : allR1 f = r1List.all f := by
  simp only [allR1, r1List, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

lemma all16_eq (f : Nat → Bool) : all16 f = bit16List.all f := by
  simp only [all16, bit16List, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

lemma anyGL_sound {f : Nat → Nat → Bool} (h : anyGL f = true) :
    ∃ x y : Nat, f x y = true := by
  rw [anyGL_eq, List.any_eq_true] at h
  rcases h with ⟨x, _, hx⟩
  rw [List.any_eq_true] at hx
  rcases hx with ⟨y, _, hy⟩
  exact ⟨x, y, hy⟩

lemma mem_r1_of_ne_zero_lt {n : Nat} (hn0 : n ≠ 0) (hlt : n < 16) : n ∈ r1List := by
  interval_cases n
  · exact absurd rfl hn0
  all_goals
    simp only [r1List, List.mem_cons, List.not_mem_nil, or_false]
    norm_num

lemma bit16List_eq_range : bit16List = List.range 16 := rfl

lemma mem_bit16_of_lt {n : Nat} (h : n < 16) : n ∈ bit16List := by
  rw [bit16List_eq_range]
  exact List.mem_range.mpr h

lemma okA_of_check {L M D1 D2 : Nat}
    (hL : L ∈ r1List) (hM : M ∈ r1List)
    (hD1 : D1 ∈ bit16List) (hD2 : D2 ∈ bit16List) :
    okA L M D1 D2 = true := by
  have h := checkA_true
  unfold checkA at h
  rw [allR1_eq, List.all_eq_true] at h
  have h1 := h L hL
  rw [allR1_eq, List.all_eq_true] at h1
  have h2 := h1 M hM
  rw [all16_eq, List.all_eq_true] at h2
  have h3 := h2 D1 hD1
  rw [all16_eq, List.all_eq_true] at h3
  exact h3 D2 hD2

lemma okB_of_check {L M D1 D2 : Nat}
    (hL : L ∈ r1List) (hM : M ∈ r1List) (hD2 : D2 ∈ r1List)
    (hD1 : D1 ∈ bit16List) :
    okB L M D1 D2 = true := by
  have h := checkB_true
  unfold checkB at h
  rw [allR1_eq, List.all_eq_true] at h
  have h1 := h L hL
  rw [allR1_eq, List.all_eq_true] at h1
  have h2 := h1 M hM
  rw [allR1_eq, List.all_eq_true] at h2
  have h3 := h2 D2 hD2
  rw [all16_eq, List.all_eq_true] at h3
  exact h3 D1 hD1

lemma okC_of_check {L D1 D2 : Nat}
    (hL : L ∈ r1List) (hD2 : D2 ∈ r1List)
    (hD1 : D1 ∈ bit16List) :
    okC L D1 D2 = true := by
  have h := checkC_true
  unfold checkC at h
  rw [allR1_eq, List.all_eq_true] at h
  have h1 := h L hL
  rw [allR1_eq, List.all_eq_true] at h1
  have h2 := h1 D2 hD2
  rw [all16_eq, List.all_eq_true] at h2
  exact h2 D1 hD1

lemma bitF2_add_eq_one_of_bne {a b : Bool} (h : (a != b) = true) :
    bitF2 a + bitF2 b = 1 := by
  rw [← bitF2_bne a b, h]
  rfl

lemma bitF2_add_eq_zero_of_beq {a b : Bool} (h : (a != b) = false) :
    bitF2 a + bitF2 b = 0 := by
  rw [← bitF2_bne a b, h]
  rfl

lemma bitF2_not_eq_one {a : Bool} (h : (!a) = true) : bitF2 a = 0 := by
  cases a
  · rfl
  · exact Bool.noConfusion h

lemma bitF2_not_eq_zero {a : Bool} (h : (!a) = false) : bitF2 a = 1 := by
  cases a
  · exact Bool.noConfusion h
  · rfl

lemma exists_apply_eq_one {f : Mat2 F2 →ₗ[F2] F2} (hf : f ≠ 0) :
    ∃ M : Mat2 F2, f M = 1 := by
  by_contra h
  apply hf
  apply LinearMap.ext
  intro M
  have hne : f M ≠ 1 := fun h1 => h ⟨M, h1⟩
  rcases f2_eq_zero_or_one (f M) with h0 | h1
  · exact h0
  · exact absurd h1 hne

lemma bitF2_add_eq_one_iff_bne (a b : Bool) :
    bitF2 a + bitF2 b = 1 → (a != b) = true := by
  intro h
  have ht : bitF2 true = 1 := rfl
  have hf : bitF2 false = 0 := rfl
  cases a <;> cases b <;> simp only [ht, hf] at h
  · exact absurd h f2_zero_ne_one
  · rfl
  · rfl
  · have h0 : (1 : F2) + 1 = 0 := rfl
    rw [h0] at h
    exact absurd h f2_zero_ne_one

lemma bne_eq_of_bitF2_add_eq_zero (a b : Bool) :
    bitF2 a + bitF2 b = 0 → (a != b) = false := by
  intro h
  have ht : bitF2 true = 1 := rfl
  have hf : bitF2 false = 0 := rfl
  cases a <;> cases b <;> simp only [ht, hf] at h
  · rfl
  · have h1 : (0 : F2) + 1 = 1 := rfl
    rw [h1] at h
    exact absurd h.symm f2_zero_ne_one
  · have h1 : (1 : F2) + 0 = 1 := rfl
    rw [h1] at h
    exact absurd h.symm f2_zero_ne_one
  · rfl

lemma bitF2_xor3_eq {a b c : Bool} :
    bitF2 ((a != b) != c) = bitF2 a + bitF2 b + bitF2 c := by
  rw [bitF2_bne, bitF2_bne]

/-- Surjectivity lemma when the two coordinate images are distinct lines. -/
theorem scalar_A_surj (ℓ m d1 d2 : Mat2 F2 →ₗ[F2] F2)
    (hℓ : ℓ ≠ 0) (hm : m ≠ 0) (a b : F2) :
    ∃ X Y : Mat2 F2,
      ℓ Y + d1 (X * Y) = a ∧ m X + d2 (X * Y) = b := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl
  · refine ⟨0, 0, ?_, ?_⟩ <;>
      simp only [map_zero, Matrix.zero_mul, add_zero]
  · rcases exists_apply_eq_one hm with ⟨X, hX⟩
    refine ⟨X, 0, ?_, ?_⟩
    · simp only [map_zero, Matrix.mul_zero, add_zero, hX]
    · simp only [map_zero, Matrix.mul_zero, add_zero, hX]
  · rcases exists_apply_eq_one hℓ with ⟨Y, hY⟩
    refine ⟨0, Y, ?_, ?_⟩
    · simp only [map_zero, Matrix.zero_mul, add_zero, hY]
    · simp only [map_zero, Matrix.zero_mul, add_zero]
  · let L := maskOf ℓ
    let M := maskOf m
    let D1 := maskOf d1
    let D2 := maskOf d2
    have hL : L ∈ r1List := mem_r1_of_ne_zero_lt (maskOf_ne_zero hℓ) (maskOf_lt16 ℓ)
    have hM : M ∈ r1List := mem_r1_of_ne_zero_lt (maskOf_ne_zero hm) (maskOf_lt16 m)
    have hD1 : D1 ∈ bit16List := mem_bit16_of_lt (maskOf_lt16 d1)
    have hD2 : D2 ∈ bit16List := mem_bit16_of_lt (maskOf_lt16 d2)
    have hok := okA_of_check hL hM hD1 hD2
    unfold okA at hok
    rcases anyGL_sound hok with ⟨x, y, hxy⟩
    rw [Bool.and_eq_true] at hxy
    rcases hxy with ⟨hx, hy⟩
    refine ⟨decodeMat2 x, decodeMat2 y, ?_, ?_⟩
    · rw [eval_decodeMat2 ℓ y, ← decodeMat2_mul2 x y, eval_decodeMat2 d1 (mul2 x y)]
      exact bitF2_add_eq_one_of_bne hx
    · rw [eval_decodeMat2 m x, ← decodeMat2_mul2 x y, eval_decodeMat2 d2 (mul2 x y)]
      exact bitF2_add_eq_one_of_bne hy

lemma bool_eq_false_of_not_true {a : Bool} (h : (!a) = true) : a = false := by
  cases a
  · rfl
  · exact Bool.noConfusion h

lemma bool_eq_true_of_not_false {a : Bool} (h : (!a) = false) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

/-- Surjectivity lemma when only one coordinate linear map is nonzero. -/
theorem scalar_C_surj (ℓ d1 d2 : Mat2 F2 →ₗ[F2] F2)
    (hℓ : ℓ ≠ 0) (hd2 : d2 ≠ 0) (a b : F2) :
    ∃ X Y : Mat2 F2,
      ℓ Y + d1 (X * Y) = a ∧ d2 (X * Y) = b := by
  rcases f2_eq_zero_or_one b with rfl | rfl <;>
    rcases f2_eq_zero_or_one a with rfl | rfl
  · refine ⟨0, 0, ?_, ?_⟩ <;>
      simp only [map_zero, Matrix.zero_mul, add_zero]
  · rcases exists_apply_eq_one hℓ with ⟨Y, hY⟩
    refine ⟨0, Y, ?_, ?_⟩
    · simp only [map_zero, Matrix.zero_mul, add_zero, hY]
    · simp only [map_zero, Matrix.zero_mul]
  · let L := maskOf ℓ
    let D1 := maskOf d1
    let D2 := maskOf d2
    have hL : L ∈ r1List := mem_r1_of_ne_zero_lt (maskOf_ne_zero hℓ) (maskOf_lt16 ℓ)
    have hD2 : D2 ∈ r1List := mem_r1_of_ne_zero_lt (maskOf_ne_zero hd2) (maskOf_lt16 d2)
    have hD1 : D1 ∈ bit16List := mem_bit16_of_lt (maskOf_lt16 d1)
    have hok := okC_of_check hL hD2 hD1
    unfold okC at hok
    rw [Bool.and_eq_true] at hok
    rcases hok with ⟨h0, _⟩
    rcases anyGL_sound h0 with ⟨x, y, hxy⟩
    rw [Bool.and_eq_true] at hxy
    rcases hxy with ⟨hD2t, hnot⟩
    have hbneFalse : (dot4 L y != dot4 D1 (mul2 x y)) = false :=
      bool_eq_false_of_not_true hnot
    have hsum0 : bitF2 (dot4 L y) + bitF2 (dot4 D1 (mul2 x y)) = 0 :=
      bitF2_add_eq_zero_of_beq hbneFalse
    refine ⟨decodeMat2 x, decodeMat2 y, ?_, ?_⟩
    · rw [eval_decodeMat2 ℓ y, ← decodeMat2_mul2 x y, eval_decodeMat2 d1 (mul2 x y)]
      exact hsum0
    · rw [← decodeMat2_mul2 x y, eval_decodeMat2 d2 (mul2 x y), hD2t]
      rfl
  · let L := maskOf ℓ
    let D1 := maskOf d1
    let D2 := maskOf d2
    have hL : L ∈ r1List := mem_r1_of_ne_zero_lt (maskOf_ne_zero hℓ) (maskOf_lt16 ℓ)
    have hD2 : D2 ∈ r1List := mem_r1_of_ne_zero_lt (maskOf_ne_zero hd2) (maskOf_lt16 d2)
    have hD1 : D1 ∈ bit16List := mem_bit16_of_lt (maskOf_lt16 d1)
    have hok := okC_of_check hL hD2 hD1
    unfold okC at hok
    rw [Bool.and_eq_true] at hok
    rcases hok with ⟨_, h1⟩
    rcases anyGL_sound h1 with ⟨x, y, hxy⟩
    rw [Bool.and_eq_true] at hxy
    rcases hxy with ⟨hD2t, hsumBne⟩
    have hsum1 : bitF2 (dot4 L y) + bitF2 (dot4 D1 (mul2 x y)) = 1 :=
      bitF2_add_eq_one_of_bne hsumBne
    refine ⟨decodeMat2 x, decodeMat2 y, ?_, ?_⟩
    · rw [eval_decodeMat2 ℓ y, ← decodeMat2_mul2 x y, eval_decodeMat2 d1 (mul2 x y)]
      exact hsum1
    · rw [← decodeMat2_mul2 x y, eval_decodeMat2 d2 (mul2 x y), hD2t]
      rfl

/-- Surjectivity lemma when both coordinate maps land in the same line and the
bottom-right block supplies the second coordinate. -/
theorem scalar_B_surj (ℓ m d1 d2 : Mat2 F2 →ₗ[F2] F2)
    (hℓ : ℓ ≠ 0) (hm : m ≠ 0) (hd2 : d2 ≠ 0) (a b : F2) :
    ∃ X Y : Mat2 F2,
      ℓ Y + m X + d1 (X * Y) = a ∧ d2 (X * Y) = b := by
  rcases f2_eq_zero_or_one b with rfl | rfl <;>
    rcases f2_eq_zero_or_one a with rfl | rfl
  · refine ⟨0, 0, ?_, ?_⟩ <;>
      simp only [map_zero, Matrix.zero_mul, add_zero]
  · rcases exists_apply_eq_one hℓ with ⟨Y, hY⟩
    refine ⟨0, Y, ?_, ?_⟩
    · simp only [map_zero, Matrix.zero_mul, add_zero, hY]
    · simp only [map_zero, Matrix.zero_mul]
  · let L := maskOf ℓ
    let M := maskOf m
    let D1 := maskOf d1
    let D2 := maskOf d2
    have hL : L ∈ r1List := mem_r1_of_ne_zero_lt (maskOf_ne_zero hℓ) (maskOf_lt16 ℓ)
    have hM : M ∈ r1List := mem_r1_of_ne_zero_lt (maskOf_ne_zero hm) (maskOf_lt16 m)
    have hD2 : D2 ∈ r1List := mem_r1_of_ne_zero_lt (maskOf_ne_zero hd2) (maskOf_lt16 d2)
    have hD1 : D1 ∈ bit16List := mem_bit16_of_lt (maskOf_lt16 d1)
    have hok := okB_of_check hL hM hD2 hD1
    unfold okB at hok
    rw [Bool.and_eq_true] at hok
    rcases hok with ⟨h0, _⟩
    rcases anyGL_sound h0 with ⟨x, y, hxy⟩
    rw [Bool.and_eq_true] at hxy
    rcases hxy with ⟨hD2t, hnot⟩
    have hqFalse : ((dot4 L y != dot4 M x) != dot4 D1 (mul2 x y)) = false :=
      bool_eq_false_of_not_true hnot
    have hbitq : bitF2 ((dot4 L y != dot4 M x) != dot4 D1 (mul2 x y)) = 0 := by
      rw [hqFalse]
      rfl
    rw [bitF2_xor3_eq] at hbitq
    refine ⟨decodeMat2 x, decodeMat2 y, ?_, ?_⟩
    · rw [eval_decodeMat2 ℓ y, eval_decodeMat2 m x,
        ← decodeMat2_mul2 x y, eval_decodeMat2 d1 (mul2 x y)]
      exact hbitq
    · rw [← decodeMat2_mul2 x y, eval_decodeMat2 d2 (mul2 x y), hD2t]
      rfl
  · let L := maskOf ℓ
    let M := maskOf m
    let D1 := maskOf d1
    let D2 := maskOf d2
    have hL : L ∈ r1List := mem_r1_of_ne_zero_lt (maskOf_ne_zero hℓ) (maskOf_lt16 ℓ)
    have hM : M ∈ r1List := mem_r1_of_ne_zero_lt (maskOf_ne_zero hm) (maskOf_lt16 m)
    have hD2 : D2 ∈ r1List := mem_r1_of_ne_zero_lt (maskOf_ne_zero hd2) (maskOf_lt16 d2)
    have hD1 : D1 ∈ bit16List := mem_bit16_of_lt (maskOf_lt16 d1)
    have hok := okB_of_check hL hM hD2 hD1
    unfold okB at hok
    rw [Bool.and_eq_true] at hok
    rcases hok with ⟨_, h1⟩
    rcases anyGL_sound h1 with ⟨x, y, hxy⟩
    rw [Bool.and_eq_true] at hxy
    rcases hxy with ⟨hD2t, hqTrue⟩
    have hbitq : bitF2 ((dot4 L y != dot4 M x) != dot4 D1 (mul2 x y)) = 1 := by
      rw [hqTrue]
      rfl
    rw [bitF2_xor3_eq] at hbitq
    refine ⟨decodeMat2 x, decodeMat2 y, ?_, ?_⟩
    · rw [eval_decodeMat2 ℓ y, eval_decodeMat2 m x,
        ← decodeMat2_mul2 x y, eval_decodeMat2 d1 (mul2 x y)]
      exact hbitq
    · rw [← decodeMat2_mul2 x y, eval_decodeMat2 d2 (mul2 x y), hD2t]
      rfl

end ZpdAffineRank.MonomialDeg
