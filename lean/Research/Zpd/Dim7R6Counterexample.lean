import Research.Zpd.Dim7NonnilR6Dims
import Research.Zpd.Dim7ModelSeparationR
import Research.Zpd.Dim7NonnilTools

/-!
# Counterexample to the unconditional `r = 6` Peirce branch

For an arbitrary nonzero idempotent `e` with `dim C = 6`, the conclusion
`IsIso A R6` need not hold.  The algebra `R3a` with idempotent `e = bvec 1`
(the second semisimple idempotent `e₂`) has `S = K e₂`, `X = Y = 0` and
`dim C = 6`, but `R3a` is not isomorphic to `R6` (their `A³` dimensions are
`5` and `1`).
-/

open Zpd.Dim7
open ZpdDim7ModelSep

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ZpdNonnilCounterexample

variable {K : Type*} [Field K]

lemma R3a_e2_mul_left (x : V7 K) :
    (R3a (K := K)).mul (bvec 1) x = x 1 • bvec 1 := by
  rw [ZpdNonnil.mul_eq_sum_bvec_right, Fin.sum_univ_seven]
  simp only [mul_R3a_10, mul_R3a_11, mul_R3a_12, mul_R3a_13, mul_R3a_14,
    mul_R3a_15, mul_R3a_16, smul_zero, zero_add, add_zero]

lemma R3a_e2_mul_right (x : V7 K) :
    (R3a (K := K)).mul x (bvec 1) = x 1 • bvec 1 := by
  rw [ZpdNonnil.mul_eq_sum_bvec_left, Fin.sum_univ_seven]
  simp only [mul_R3a_01, mul_R3a_11, mul_R3a_21, mul_R3a_31, mul_R3a_41,
    mul_R3a_51, mul_R3a_61, smul_zero, zero_add, add_zero]

lemma R3a_e2_C_eq :
    ZpdNonnil.toVSub (R3a (K := K))
        (ZpdPeirce.C (K := K)
          (show ZpdNonnil.AlgCarrier (R3a (K := K)) from bvec 1)) =
      coordSub (K := K) ({0, 2, 3, 4, 5, 6} : Finset (Fin 7)) := by
  let A := R3a (K := K)
  let e : ZpdNonnil.AlgCarrier A := bvec 1
  have he : e * e = e := by
    change A.mul (bvec 1) (bvec 1) = bvec 1
    exact mul_R3a_11
  apply le_antisymm
  · intro x hx
    rw [ZpdNonnil.mem_toVSub] at hx
    rw [mem_coordSub_iff]
    rw [ZpdPeirce.mem_C_iff he (ZpdNonnil.ofV A x)] at hx
    have hmul : A.mul x (bvec 1) = 0 := by
      have h := congrArg (ZpdNonnil.toV A) hx.2
      rw [ZpdNonnil.toV_mul, ZpdNonnil.toV_ofV, ZpdNonnil.toV_zero] at h
      change A.mul x (bvec 1) = 0 at h
      exact h
    have hx1 : x 1 = 0 := by
      have h := congrFun hmul 1
      rw [R3a_e2_mul_right] at h
      simpa only [Pi.smul_apply, smul_eq_mul, bvec, Pi.single_eq_same,
        mul_one, Pi.zero_apply] using h
    intro i hi
    have hi1 : i = 1 := by
      fin_cases i <;> simp_all
    rw [hi1]
    exact hx1
  · rw [coordSub_le_iff_bvec]
    intro i hi
    rw [ZpdNonnil.mem_toVSub]
    rw [ZpdPeirce.mem_C_iff he (ZpdNonnil.ofV A (bvec i))]
    have hmem : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
      fin_cases i <;> simp_all
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨mul_R3a_10, mul_R3a_01⟩
    · exact ⟨mul_R3a_12, mul_R3a_21⟩
    · exact ⟨mul_R3a_13, mul_R3a_31⟩
    · exact ⟨mul_R3a_14, mul_R3a_41⟩
    · exact ⟨mul_R3a_15, mul_R3a_51⟩
    · exact ⟨mul_R3a_16, mul_R3a_61⟩

lemma R3a_e2_C_finrank :
    Module.finrank K
      (ZpdPeirce.C (K := K)
        (show ZpdNonnil.AlgCarrier (R3a (K := K)) from bvec 1)) = 6 := by
  let A := R3a (K := K)
  let e : ZpdNonnil.AlgCarrier A := bvec 1
  rw [← ZpdNonnil.finrank_toVSub A (ZpdPeirce.C (K := K) e)]
  have h : ZpdNonnil.toVSub A (ZpdPeirce.C (K := K) e) =
      coordSub (K := K) ({0, 2, 3, 4, 5, 6} : Finset (Fin 7)) :=
    R3a_e2_C_eq (K := K)
  rw [h, finrank_coordSub]
  norm_num

lemma R3a_e2_is_counterexample :
    ∃ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A),
      e * e = e ∧ e ≠ 0 ∧ InDecompClass A ∧
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6 ∧
      ¬ IsIso A (R6 (K := K)) := by
  let A := R3a (K := K)
  let e : ZpdNonnil.AlgCarrier A := bvec 1
  refine ⟨A, e, ?_, ?_, InDecompClass_R3a, ?_, ?_⟩
  · change A.mul (bvec 1) (bvec 1) = bvec 1
    exact mul_R3a_11
  · intro h
    have h' : (bvec (K := K) 1 : V7 K) = 0 := congrArg (ZpdNonnil.toV A) h
    exact bvec_ne_zero 1 h'
  · exact R3a_e2_C_finrank
  · exact not_isIso_R3a_R6

theorem not_isIso_R6_of_finrank_C_six_counterexample :
    ¬ (∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A),
      e * e = e → e ≠ 0 → InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
      IsIso A (R6 (K := K))) := by
  intro h
  obtain ⟨A, e, he, hne, hA, hr, hnot⟩ := R3a_e2_is_counterexample (K := K)
  exact hnot (h A e he hne hA hr)

end ZpdNonnilCounterexample
