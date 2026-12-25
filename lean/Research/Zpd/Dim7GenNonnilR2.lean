import Research.Zpd.Dim7GenNonnilR2Dims
import Research.Zpd.Dim7GenNonnilTools


/-!
# The `r = 2` case of `thm:nonnilpotent`: the class `R_2`

A nonzero idempotent `e` in `A` with `dim C = 2` forces `A ≅ R_2`.
-/

open LinearMap
open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

theorem isIso_R2_of_finrank_C_two (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 2) :
    IsIso A (R2 (K := K)) := by
  obtain ⟨hb2, hc2, ha1, hXl_eq, hCl_eq, hYr_eq, hCr_eq, hC2_bot, hYX_bot⟩ :=
    R2_peirce_structure A e he hne hA hr
  let S := ZpdPeirce.S (K := K) e
  let X := ZpdPeirce.X (K := K) e
  let Y := ZpdPeirce.Y (K := K) e
  let C := ZpdPeirce.C (K := K) e
  have hb2X : Module.finrank K X = 2 := hb2
  have hc2Y : Module.finrank K Y = 2 := hc2
  have hrC : Module.finrank K C = 2 := hr
  -- Bases of the Peirce components
  let bX : Module.Basis (Fin 2) K X := Module.finBasisOfFinrankEq K X hb2X
  let bY : Module.Basis (Fin 2) K Y := Module.finBasisOfFinrankEq K Y hc2Y
  let bC : Module.Basis (Fin 2) K C := Module.finBasisOfFinrankEq K C hrC
  let wc : Fin 7 → AlgCarrier A :=
    ![e, (bX 0 : AlgCarrier A), (bX 1 : AlgCarrier A),
      (bY 0 : AlgCarrier A), (bY 1 : AlgCarrier A),
      (bC 0 : AlgCarrier A), (bC 1 : AlgCarrier A)]
  let w : Fin 7 → V7 K := fun i => toV A (wc i)
  -- definitional values of the seven vectors
  have hwc0 : wc 0 = e := rfl
  have hwc1 : wc 1 = (bX 0 : AlgCarrier A) := rfl
  have hwc2 : wc 2 = (bX 1 : AlgCarrier A) := rfl
  have hwc3 : wc 3 = (bY 0 : AlgCarrier A) := rfl
  have hwc4 : wc 4 = (bY 1 : AlgCarrier A) := rfl
  have hwc5 : wc 5 = (bC 0 : AlgCarrier A) := rfl
  have hwc6 : wc 6 = (bC 1 : AlgCarrier A) := rfl
  -- component membership
  have hwc0S : wc 0 ∈ S := by
    rw [hwc0]
    exact (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  have hwc1X : wc 1 ∈ X := by
    rw [hwc1]; exact (bX 0).2
  have hwc2X : wc 2 ∈ X := by
    rw [hwc2]; exact (bX 1).2
  have hwc3Y : wc 3 ∈ Y := by
    rw [hwc3]; exact (bY 0).2
  have hwc4Y : wc 4 ∈ Y := by
    rw [hwc4]; exact (bY 1).2
  have hwc5C : wc 5 ∈ C := by
    rw [hwc5]; exact (bC 0).2
  have hwc6C : wc 6 ∈ C := by
    rw [hwc6]; exact (bC 1).2
  have hweS : e ∈ S := (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  -- values of the Peirce projections on `wc i`
  have hpS0v : ZpdPeirce.pS (K := K) e (wc 0) = e := by
    rw [hwc0]; exact ZpdPeirce.pS_of_mem_S he hweS
  have hpS1v : ZpdPeirce.pS (K := K) e (wc 1) = 0 := by
    rw [hwc1]; exact ZpdPeirce.pS_eq_zero_of_mem_X he (bX 0).2
  have hpS2v : ZpdPeirce.pS (K := K) e (wc 2) = 0 := by
    rw [hwc2]; exact ZpdPeirce.pS_eq_zero_of_mem_X he (bX 1).2
  have hpS3v : ZpdPeirce.pS (K := K) e (wc 3) = 0 := by
    rw [hwc3]; exact ZpdPeirce.pS_eq_zero_of_mem_Y he (bY 0).2
  have hpS4v : ZpdPeirce.pS (K := K) e (wc 4) = 0 := by
    rw [hwc4]; exact ZpdPeirce.pS_eq_zero_of_mem_Y he (bY 1).2
  have hpS5v : ZpdPeirce.pS (K := K) e (wc 5) = 0 := by
    rw [hwc5]; exact ZpdPeirce.pS_eq_zero_of_mem_C he (bC 0).2
  have hpS6v : ZpdPeirce.pS (K := K) e (wc 6) = 0 := by
    rw [hwc6]; exact ZpdPeirce.pS_eq_zero_of_mem_C he (bC 1).2
  have hpX0v : ZpdPeirce.pX (K := K) e (wc 0) = 0 := by
    rw [hwc0]; exact ZpdPeirce.pX_eq_zero_of_mem_S he hweS
  have hpX1v : ZpdPeirce.pX (K := K) e (wc 1) = (bX 0 : AlgCarrier A) := by
    rw [hwc1]; exact ZpdPeirce.pX_of_mem_X he (bX 0).2
  have hpX2v : ZpdPeirce.pX (K := K) e (wc 2) = (bX 1 : AlgCarrier A) := by
    rw [hwc2]; exact ZpdPeirce.pX_of_mem_X he (bX 1).2
  have hpX3v : ZpdPeirce.pX (K := K) e (wc 3) = 0 := by
    rw [hwc3]; exact ZpdPeirce.pX_eq_zero_of_mem_Y he (bY 0).2
  have hpX4v : ZpdPeirce.pX (K := K) e (wc 4) = 0 := by
    rw [hwc4]; exact ZpdPeirce.pX_eq_zero_of_mem_Y he (bY 1).2
  have hpX5v : ZpdPeirce.pX (K := K) e (wc 5) = 0 := by
    rw [hwc5]; exact ZpdPeirce.pX_eq_zero_of_mem_C he (bC 0).2
  have hpX6v : ZpdPeirce.pX (K := K) e (wc 6) = 0 := by
    rw [hwc6]; exact ZpdPeirce.pX_eq_zero_of_mem_C he (bC 1).2
  have hpY0v : ZpdPeirce.pY (K := K) e (wc 0) = 0 := by
    rw [hwc0]; exact ZpdPeirce.pY_eq_zero_of_mem_S he hweS
  have hpY1v : ZpdPeirce.pY (K := K) e (wc 1) = 0 := by
    rw [hwc1]; exact ZpdPeirce.pY_eq_zero_of_mem_X he (bX 0).2
  have hpY2v : ZpdPeirce.pY (K := K) e (wc 2) = 0 := by
    rw [hwc2]; exact ZpdPeirce.pY_eq_zero_of_mem_X he (bX 1).2
  have hpY3v : ZpdPeirce.pY (K := K) e (wc 3) = (bY 0 : AlgCarrier A) := by
    rw [hwc3]; exact ZpdPeirce.pY_of_mem_Y he (bY 0).2
  have hpY4v : ZpdPeirce.pY (K := K) e (wc 4) = (bY 1 : AlgCarrier A) := by
    rw [hwc4]; exact ZpdPeirce.pY_of_mem_Y he (bY 1).2
  have hpY5v : ZpdPeirce.pY (K := K) e (wc 5) = 0 := by
    rw [hwc5]; exact ZpdPeirce.pY_eq_zero_of_mem_C he (bC 0).2
  have hpY6v : ZpdPeirce.pY (K := K) e (wc 6) = 0 := by
    rw [hwc6]; exact ZpdPeirce.pY_eq_zero_of_mem_C he (bC 1).2
  have hpC0v : ZpdPeirce.pC (K := K) e (wc 0) = 0 := by
    rw [hwc0]; exact ZpdPeirce.pC_eq_zero_of_mem_S he hweS
  have hpC1v : ZpdPeirce.pC (K := K) e (wc 1) = 0 := by
    rw [hwc1]; exact ZpdPeirce.pC_eq_zero_of_mem_X he (bX 0).2
  have hpC2v : ZpdPeirce.pC (K := K) e (wc 2) = 0 := by
    rw [hwc2]; exact ZpdPeirce.pC_eq_zero_of_mem_X he (bX 1).2
  have hpC3v : ZpdPeirce.pC (K := K) e (wc 3) = 0 := by
    rw [hwc3]; exact ZpdPeirce.pC_eq_zero_of_mem_Y he (bY 0).2
  have hpC4v : ZpdPeirce.pC (K := K) e (wc 4) = 0 := by
    rw [hwc4]; exact ZpdPeirce.pC_eq_zero_of_mem_Y he (bY 1).2
  have hpC5v : ZpdPeirce.pC (K := K) e (wc 5) = (bC 0 : AlgCarrier A) := by
    rw [hwc5]; exact ZpdPeirce.pC_of_mem_C he (bC 0).2
  have hpC6v : ZpdPeirce.pC (K := K) e (wc 6) = (bC 1 : AlgCarrier A) := by
    rw [hwc6]; exact ZpdPeirce.pC_of_mem_C he (bC 1).2
  -- linear independence of `w`
  have hw_li : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ i : Fin 7, c i • wc i = 0 := by
      apply (carrierEquiv A).injective
      have h : (carrierEquiv A) (∑ i : Fin 7, c i • wc i) =
          ∑ i : Fin 7, c i • w i := by
        simp only [map_sum, map_smul, carrierEquiv_apply, w]
      rw [h, hc, map_zero]
    -- `pS` projection: only coefficient 0 survives
    have hpS := congrArg (ZpdPeirce.pS (K := K) e) hc'
    have hpS' : ∑ i : Fin 7, c i • ZpdPeirce.pS (K := K) e (wc i) = 0 := by
      simpa only [map_sum, map_smul, map_zero] using hpS
    have hpS0 : c 0 • e = 0 := by
      have hsum0 : ∑ i : Fin 7, c i • ZpdPeirce.pS (K := K) e (wc i) = c 0 • e := by
        rw [Finset.sum_eq_single 0]
        · simp only [hpS0v]
        · intro i _ hi
          fin_cases i
          · exact absurd rfl hi
          · simp only [hpS1v, smul_zero, Fin.reduceFinMk]
          · simp only [hpS2v, smul_zero, Fin.reduceFinMk]
          · simp only [hpS3v, smul_zero, Fin.reduceFinMk]
          · simp only [hpS4v, smul_zero, Fin.reduceFinMk]
          · simp only [hpS5v, smul_zero, Fin.reduceFinMk]
          · simp only [hpS6v, smul_zero, Fin.reduceFinMk]
        · intro h0; exact absurd (Finset.mem_univ (0 : Fin 7)) h0
      rw [← hsum0]
      exact hpS'
    have hc0 : c 0 = 0 := by
      rcases smul_eq_zero.mp hpS0 with h0 | he0
      · exact h0
      · exact absurd he0 hne
    -- `pX` projection: coefficients 1 and 2 survive
    have hpX := congrArg (ZpdPeirce.pX (K := K) e) hc'
    have hpX' : ∑ i : Fin 7, c i • ZpdPeirce.pX (K := K) e (wc i) = 0 := by
      simpa only [map_sum, map_smul, map_zero] using hpX
    have hXcombA : c 1 • (bX 0 : AlgCarrier A) + c 2 • (bX 1 : AlgCarrier A) = 0 := by
      have hsumX : ∑ i : Fin 7, c i • ZpdPeirce.pX (K := K) e (wc i) =
          c 1 • (bX 0 : AlgCarrier A) + c 2 • (bX 1 : AlgCarrier A) := by
        have hsub : ({1, 2} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by norm_num : (1 : Fin 7) ≠ 2)]
          simp only [hpX1v, hpX2v]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          have hi1 : i ≠ 1 := by intro h; exact hi (Or.inl h)
          have hi2 : i ≠ 2 := by intro h; exact hi (Or.inr h)
          fin_cases i
          · simp only [hpX0v, smul_zero, Fin.reduceFinMk]
          · exact absurd rfl hi1
          · exact absurd rfl hi2
          · simp only [hpX3v, smul_zero, Fin.reduceFinMk]
          · simp only [hpX4v, smul_zero, Fin.reduceFinMk]
          · simp only [hpX5v, smul_zero, Fin.reduceFinMk]
          · simp only [hpX6v, smul_zero, Fin.reduceFinMk]
      rw [← hsumX]
      exact hpX'
    have hXcomb : (∑ i : Fin 2, (if i = 0 then c 1 else c 2) • bX i) = 0 := by
      apply Subtype.ext
      simp only [Fin.sum_univ_two, if_pos rfl,
        if_neg (by norm_num : (1 : Fin 2) ≠ 0), Submodule.coe_add,
        Submodule.coe_smul, Submodule.coe_zero]
      exact hXcombA
    have hcoeffX := Fintype.linearIndependent_iff.mp bX.linearIndependent
      (fun i : Fin 2 => if i = 0 then c 1 else c 2) hXcomb
    have hc1 : c 1 = 0 := by simpa using hcoeffX 0
    have hc2 : c 2 = 0 := by simpa using hcoeffX 1
    -- `pY` projection: coefficients 3 and 4 survive
    have hpY := congrArg (ZpdPeirce.pY (K := K) e) hc'
    have hpY' : ∑ i : Fin 7, c i • ZpdPeirce.pY (K := K) e (wc i) = 0 := by
      simpa only [map_sum, map_smul, map_zero] using hpY
    have hYcombA : c 3 • (bY 0 : AlgCarrier A) + c 4 • (bY 1 : AlgCarrier A) = 0 := by
      have hsumY : ∑ i : Fin 7, c i • ZpdPeirce.pY (K := K) e (wc i) =
          c 3 • (bY 0 : AlgCarrier A) + c 4 • (bY 1 : AlgCarrier A) := by
        have hsub : ({3, 4} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by norm_num : (3 : Fin 7) ≠ 4)]
          simp only [hpY3v, hpY4v]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          have hi3 : i ≠ 3 := by intro h; exact hi (Or.inl h)
          have hi4 : i ≠ 4 := by intro h; exact hi (Or.inr h)
          fin_cases i
          · simp only [hpY0v, smul_zero, Fin.reduceFinMk]
          · simp only [hpY1v, smul_zero, Fin.reduceFinMk]
          · simp only [hpY2v, smul_zero, Fin.reduceFinMk]
          · exact absurd rfl hi3
          · exact absurd rfl hi4
          · simp only [hpY5v, smul_zero, Fin.reduceFinMk]
          · simp only [hpY6v, smul_zero, Fin.reduceFinMk]
      rw [← hsumY]
      exact hpY'
    have hYcomb : (∑ i : Fin 2, (if i = 0 then c 3 else c 4) • bY i) = 0 := by
      apply Subtype.ext
      simp only [Fin.sum_univ_two, if_pos rfl,
        if_neg (by norm_num : (1 : Fin 2) ≠ 0), Submodule.coe_add,
        Submodule.coe_smul, Submodule.coe_zero]
      exact hYcombA
    have hcoeffY := Fintype.linearIndependent_iff.mp bY.linearIndependent
      (fun i : Fin 2 => if i = 0 then c 3 else c 4) hYcomb
    have hc3 : c 3 = 0 := by simpa using hcoeffY 0
    have hc4 : c 4 = 0 := by simpa using hcoeffY 1
    -- `pC` projection: coefficients 5 and 6 survive
    have hpC := congrArg (ZpdPeirce.pC (K := K) e) hc'
    have hpC' : ∑ i : Fin 7, c i • ZpdPeirce.pC (K := K) e (wc i) = 0 := by
      simpa only [map_sum, map_smul, map_zero] using hpC
    have hCcombA : c 5 • (bC 0 : AlgCarrier A) + c 6 • (bC 1 : AlgCarrier A) = 0 := by
      have hsumC : ∑ i : Fin 7, c i • ZpdPeirce.pC (K := K) e (wc i) =
          c 5 • (bC 0 : AlgCarrier A) + c 6 • (bC 1 : AlgCarrier A) := by
        have hsub : ({5, 6} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by norm_num : (5 : Fin 7) ≠ 6)]
          simp only [hpC5v, hpC6v]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          have hi5 : i ≠ 5 := by intro h; exact hi (Or.inl h)
          have hi6 : i ≠ 6 := by intro h; exact hi (Or.inr h)
          fin_cases i
          · simp only [hpC0v, smul_zero, Fin.reduceFinMk]
          · simp only [hpC1v, smul_zero, Fin.reduceFinMk]
          · simp only [hpC2v, smul_zero, Fin.reduceFinMk]
          · simp only [hpC3v, smul_zero, Fin.reduceFinMk]
          · simp only [hpC4v, smul_zero, Fin.reduceFinMk]
          · exact absurd rfl hi5
          · exact absurd rfl hi6
      rw [← hsumC]
      exact hpC'
    have hCcomb : (∑ i : Fin 2, (if i = 0 then c 5 else c 6) • bC i) = 0 := by
      apply Subtype.ext
      simp only [Fin.sum_univ_two, if_pos rfl,
        if_neg (by norm_num : (1 : Fin 2) ≠ 0), Submodule.coe_add,
        Submodule.coe_smul, Submodule.coe_zero]
      exact hCcombA
    have hcoeffC := Fintype.linearIndependent_iff.mp bC.linearIndependent
      (fun i : Fin 2 => if i = 0 then c 5 else c 6) hCcomb
    have hc5 : c 5 = 0 := by simpa using hcoeffC 0
    have hc6 : c 6 = 0 := by simpa using hcoeffC 1
    intro i
    fin_cases i <;> simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  -- product table
  have hAeq : ∀ i j : Fin 7,
      A.mul (w i) (w j) = ∑ l : Fin 7, ((R2 (K := K)).n i j l : K) • w l := by
    intro i j
    have hXl_eq' : ZpdPeirce.Xl (K := K) e = X := hXl_eq
    have hCl_eq' : ZpdPeirce.Cl (K := K) e = C := hCl_eq
    have hYr_eq' : ZpdPeirce.Yr (K := K) e = Y := hYr_eq
    have hCr_eq' : ZpdPeirce.Cr (K := K) e = C := hCr_eq
    have hXl1 : wc 1 ∈ ZpdPeirce.Xl (K := K) e := by rw [hXl_eq']; exact hwc1X
    have hXl2 : wc 2 ∈ ZpdPeirce.Xl (K := K) e := by rw [hXl_eq']; exact hwc2X
    have hCl5 : wc 5 ∈ ZpdPeirce.Cl (K := K) e := by rw [hCl_eq']; exact hwc5C
    have hCl6 : wc 6 ∈ ZpdPeirce.Cl (K := K) e := by rw [hCl_eq']; exact hwc6C
    have hYr3 : wc 3 ∈ ZpdPeirce.Yr (K := K) e := by rw [hYr_eq']; exact hwc3Y
    have hYr4 : wc 4 ∈ ZpdPeirce.Yr (K := K) e := by rw [hYr_eq']; exact hwc4Y
    have hCr5 : wc 5 ∈ ZpdPeirce.Cr (K := K) e := by rw [hCr_eq']; exact hwc5C
    have hCr6 : wc 6 ∈ ZpdPeirce.Cr (K := K) e := by rw [hCr_eq']; exact hwc6C
    have hXX : ∀ a b : AlgCarrier A, a ∈ X → b ∈ X →
        A.mul (toV A a) (toV A b) = 0 := by
      intro a b ha hb
      rw [← toV_mul]
      exact ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_X he ha hb
    have hYY : ∀ a b : AlgCarrier A, a ∈ Y → b ∈ Y →
        A.mul (toV A a) (toV A b) = 0 := by
      intro a b ha hb
      rw [← toV_mul]
      exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_Y he ha hb
    have hXY : ∀ a b : AlgCarrier A, a ∈ X → b ∈ Y →
        A.mul (toV A a) (toV A b) = 0 := by
      intro a b ha hb
      rw [← toV_mul]
      have hx : a ∈ ZpdPeirce.Xl (K := K) e := by rw [hXl_eq]; exact ha
      exact (mem_Xl_imp A e hx).2.1 b hb
    have hYX : ∀ a b : AlgCarrier A, a ∈ Y → b ∈ X →
        A.mul (toV A a) (toV A b) = 0 := by
      intro a b ha hb
      rw [← toV_mul]
      exact mul_eq_zero_of_mem_YX_bot A e hYX_bot ha hb
    have hXC : ∀ a b : AlgCarrier A, a ∈ X → b ∈ C →
        A.mul (toV A a) (toV A b) = 0 := by
      intro a b ha hb
      rw [← toV_mul]
      have hx : a ∈ ZpdPeirce.Xl (K := K) e := by rw [hXl_eq]; exact ha
      exact (mem_Xl_imp A e hx).2.2 b hb
    have hCY : ∀ a b : AlgCarrier A, a ∈ C → b ∈ Y →
        A.mul (toV A a) (toV A b) = 0 := by
      intro a b ha hb
      rw [← toV_mul]
      have hc : a ∈ ZpdPeirce.Cl (K := K) e := by rw [hCl_eq]; exact ha
      exact (mem_Cl_imp A e hc).2.1 b hb
    have hCC : ∀ a b : AlgCarrier A, a ∈ C → b ∈ C →
        A.mul (toV A a) (toV A b) = 0 := by
      intro a b ha hb
      rw [← toV_mul]
      exact mul_eq_zero_of_mem_C2_bot A e hC2_bot ha hb
    have hYC : ∀ a b : AlgCarrier A, a ∈ Y → b ∈ C →
        A.mul (toV A a) (toV A b) = 0 := by
      intro a b ha hb
      rw [← toV_mul]
      exact ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he ha hb
    have hCS : ∀ a b : AlgCarrier A, a ∈ C → b ∈ S →
        A.mul (toV A a) (toV A b) = 0 := by
      intro a b ha hb
      rw [← toV_mul]
      exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he ha hb
    have hCX : ∀ a b : AlgCarrier A, a ∈ C → b ∈ X →
        A.mul (toV A a) (toV A b) = 0 := by
      intro a b ha hb
      rw [← toV_mul]
      exact ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he ha hb
    -- nonzero products among the basis vectors
    have h00 : A.mul (toV A (wc 0)) (toV A (wc 0)) = toV A (wc 0) := by
      rw [hwc0, ← toV_mul]; exact congrArg (toV A) he
    have h01 : A.mul (toV A (wc 0)) (toV A (wc 1)) = toV A (wc 1) := by
      rw [hwc0, hwc1, ← toV_mul]
      change toV A (e * (bX 0 : AlgCarrier A)) = toV A (bX 0 : AlgCarrier A)
      rw [(ZpdPeirce.mem_X_iff he (bX 0 : AlgCarrier A)).mp (bX 0).2 |>.1]
    have h02 : A.mul (toV A (wc 0)) (toV A (wc 2)) = toV A (wc 2) := by
      rw [hwc0, hwc2, ← toV_mul]
      change toV A (e * (bX 1 : AlgCarrier A)) = toV A (bX 1 : AlgCarrier A)
      rw [(ZpdPeirce.mem_X_iff he (bX 1 : AlgCarrier A)).mp (bX 1).2 |>.1]
    have h30 : A.mul (toV A (wc 3)) (toV A (wc 0)) = toV A (wc 3) := by
      rw [hwc3, hwc0, ← toV_mul]
      change toV A ((bY 0 : AlgCarrier A) * e) = toV A (bY 0 : AlgCarrier A)
      rw [(ZpdPeirce.mem_Y_iff he (bY 0 : AlgCarrier A)).mp (bY 0).2 |>.2]
    have h40 : A.mul (toV A (wc 4)) (toV A (wc 0)) = toV A (wc 4) := by
      rw [hwc4, hwc0, ← toV_mul]
      change toV A ((bY 1 : AlgCarrier A) * e) = toV A (bY 1 : AlgCarrier A)
      rw [(ZpdPeirce.mem_Y_iff he (bY 1 : AlgCarrier A)).mp (bY 1).2 |>.2]
    -- vanishing products (specialized for the seven basis vectors)
    have hZ03 : A.mul (toV A (wc 0)) (toV A (wc 3)) = 0 := by
      rw [← toV_mul]
      exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_Y he hwc0S hwc3Y
    have hZ04 : A.mul (toV A (wc 0)) (toV A (wc 4)) = 0 := by
      rw [← toV_mul]
      exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_Y he hwc0S hwc4Y
    have hZ05 : A.mul (toV A (wc 0)) (toV A (wc 5)) = 0 := by
      rw [← toV_mul]
      exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hwc0S hwc5C
    have hZ06 : A.mul (toV A (wc 0)) (toV A (wc 6)) = 0 := by
      rw [← toV_mul]
      exact ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hwc0S hwc6C
    have hZ10 : A.mul (toV A (wc 1)) (toV A (wc 0)) = 0 := by
      rw [← toV_mul]
      exact ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_S he hwc1X hwc0S
    have hZ11 : A.mul (toV A (wc 1)) (toV A (wc 1)) = 0 :=
      hXX (wc 1) (wc 1) hwc1X hwc1X
    have hZ12 : A.mul (toV A (wc 1)) (toV A (wc 2)) = 0 :=
      hXX (wc 1) (wc 2) hwc1X hwc2X
    have hZ13 : A.mul (toV A (wc 1)) (toV A (wc 3)) = 0 :=
      hXY (wc 1) (wc 3) hwc1X hwc3Y
    have hZ14 : A.mul (toV A (wc 1)) (toV A (wc 4)) = 0 :=
      hXY (wc 1) (wc 4) hwc1X hwc4Y
    have hZ15 : A.mul (toV A (wc 1)) (toV A (wc 5)) = 0 :=
      hXC (wc 1) (wc 5) hwc1X hwc5C
    have hZ16 : A.mul (toV A (wc 1)) (toV A (wc 6)) = 0 :=
      hXC (wc 1) (wc 6) hwc1X hwc6C
    have hZ20 : A.mul (toV A (wc 2)) (toV A (wc 0)) = 0 := by
      rw [← toV_mul]
      exact ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_S he hwc2X hwc0S
    have hZ21 : A.mul (toV A (wc 2)) (toV A (wc 1)) = 0 :=
      hXX (wc 2) (wc 1) hwc2X hwc1X
    have hZ22 : A.mul (toV A (wc 2)) (toV A (wc 2)) = 0 :=
      hXX (wc 2) (wc 2) hwc2X hwc2X
    have hZ23 : A.mul (toV A (wc 2)) (toV A (wc 3)) = 0 :=
      hXY (wc 2) (wc 3) hwc2X hwc3Y
    have hZ24 : A.mul (toV A (wc 2)) (toV A (wc 4)) = 0 :=
      hXY (wc 2) (wc 4) hwc2X hwc4Y
    have hZ25 : A.mul (toV A (wc 2)) (toV A (wc 5)) = 0 :=
      hXC (wc 2) (wc 5) hwc2X hwc5C
    have hZ26 : A.mul (toV A (wc 2)) (toV A (wc 6)) = 0 :=
      hXC (wc 2) (wc 6) hwc2X hwc6C
    have hZ31 : A.mul (toV A (wc 3)) (toV A (wc 1)) = 0 :=
      hYX (wc 3) (wc 1) hwc3Y hwc1X
    have hZ32 : A.mul (toV A (wc 3)) (toV A (wc 2)) = 0 :=
      hYX (wc 3) (wc 2) hwc3Y hwc2X
    have hZ33 : A.mul (toV A (wc 3)) (toV A (wc 3)) = 0 :=
      hYY (wc 3) (wc 3) hwc3Y hwc3Y
    have hZ34 : A.mul (toV A (wc 3)) (toV A (wc 4)) = 0 :=
      hYY (wc 3) (wc 4) hwc3Y hwc4Y
    have hZ35 : A.mul (toV A (wc 3)) (toV A (wc 5)) = 0 :=
      hYC (wc 3) (wc 5) hwc3Y hwc5C
    have hZ36 : A.mul (toV A (wc 3)) (toV A (wc 6)) = 0 :=
      hYC (wc 3) (wc 6) hwc3Y hwc6C
    have hZ41 : A.mul (toV A (wc 4)) (toV A (wc 1)) = 0 :=
      hYX (wc 4) (wc 1) hwc4Y hwc1X
    have hZ42 : A.mul (toV A (wc 4)) (toV A (wc 2)) = 0 :=
      hYX (wc 4) (wc 2) hwc4Y hwc2X
    have hZ43 : A.mul (toV A (wc 4)) (toV A (wc 3)) = 0 :=
      hYY (wc 4) (wc 3) hwc4Y hwc3Y
    have hZ44 : A.mul (toV A (wc 4)) (toV A (wc 4)) = 0 :=
      hYY (wc 4) (wc 4) hwc4Y hwc4Y
    have hZ45 : A.mul (toV A (wc 4)) (toV A (wc 5)) = 0 :=
      hYC (wc 4) (wc 5) hwc4Y hwc5C
    have hZ46 : A.mul (toV A (wc 4)) (toV A (wc 6)) = 0 :=
      hYC (wc 4) (wc 6) hwc4Y hwc6C
    have hZ50 : A.mul (toV A (wc 5)) (toV A (wc 0)) = 0 :=
      hCS (wc 5) (wc 0) hwc5C hwc0S
    have hZ51 : A.mul (toV A (wc 5)) (toV A (wc 1)) = 0 :=
      hCX (wc 5) (wc 1) hwc5C hwc1X
    have hZ52 : A.mul (toV A (wc 5)) (toV A (wc 2)) = 0 :=
      hCX (wc 5) (wc 2) hwc5C hwc2X
    have hZ53 : A.mul (toV A (wc 5)) (toV A (wc 3)) = 0 :=
      hCY (wc 5) (wc 3) hwc5C hwc3Y
    have hZ54 : A.mul (toV A (wc 5)) (toV A (wc 4)) = 0 :=
      hCY (wc 5) (wc 4) hwc5C hwc4Y
    have hZ55 : A.mul (toV A (wc 5)) (toV A (wc 5)) = 0 :=
      hCC (wc 5) (wc 5) hwc5C hwc5C
    have hZ56 : A.mul (toV A (wc 5)) (toV A (wc 6)) = 0 :=
      hCC (wc 5) (wc 6) hwc5C hwc6C
    have hZ60 : A.mul (toV A (wc 6)) (toV A (wc 0)) = 0 :=
      hCS (wc 6) (wc 0) hwc6C hwc0S
    have hZ61 : A.mul (toV A (wc 6)) (toV A (wc 1)) = 0 :=
      hCX (wc 6) (wc 1) hwc6C hwc1X
    have hZ62 : A.mul (toV A (wc 6)) (toV A (wc 2)) = 0 :=
      hCX (wc 6) (wc 2) hwc6C hwc2X
    have hZ63 : A.mul (toV A (wc 6)) (toV A (wc 3)) = 0 :=
      hCY (wc 6) (wc 3) hwc6C hwc3Y
    have hZ64 : A.mul (toV A (wc 6)) (toV A (wc 4)) = 0 :=
      hCY (wc 6) (wc 4) hwc6C hwc4Y
    have hZ65 : A.mul (toV A (wc 6)) (toV A (wc 5)) = 0 :=
      hCC (wc 6) (wc 5) hwc6C hwc5C
    have hZ66 : A.mul (toV A (wc 6)) (toV A (wc 6)) = 0 :=
      hCC (wc 6) (wc 6) hwc6C hwc6C
    fin_cases i <;> fin_cases j <;>
      simp only [w, R2, Alg7Gen.ofAlg7, Zpd.Dim7.R2, Alg7.ofTable, nR2, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, smul_zero, add_zero, zero_add,
        Fin.zero_eta, Fin.mk_one, Fin.succ_zero_eq_one, Fin.reduceSucc, Fin.reduceFinMk,
        h00, h01, h02, h30, h40, hZ03, hZ04, hZ05, hZ06, hZ10, hZ11, hZ12, hZ13, hZ14, hZ15, hZ16, hZ20, hZ21, hZ22, hZ23, hZ24, hZ25, hZ26, hZ31, hZ32, hZ33, hZ34, hZ35, hZ36, hZ41, hZ42, hZ43, hZ44, hZ45, hZ46, hZ50, hZ51, hZ52, hZ53, hZ54, hZ55, hZ56, hZ60, hZ61, hZ62, hZ63, hZ64, hZ65, hZ66]
    all_goals try rfl
  exact isIso_of_basis_table A (R2 (K := K)) w hw_li hAeq


end ZpdGenNonnil
