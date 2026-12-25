import Research.Zpd.Dim7GenNonnilR3Iso


/-!
# The `(2,1,1,3)` case with `a² = 0`: identification with `R3d`
-/

open LinearMap
open FiniteDimensional
open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

theorem isIso_R3d_of_211_normalized (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hA : InDecompClass A)
    (hX : Module.finrank K (ZpdPeirce.X (K := K) e) = 1)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 3)
    (bS : Module.Basis (Fin 2) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e))
    (lam : K) (hlam : lam = 0)
    (hbS0 : (bS 0 : AlgCarrier A) = e)
    (hsq : (bS 1 : AlgCarrier A) * (bS 1 : AlgCarrier A) =
      lam • (bS 1 : AlgCarrier A))
    (hS1X : (bS 1 : AlgCarrier A) * (bX 0 : AlgCarrier A) = 0)
    (hYbS1 : (bY 0 : AlgCarrier A) * (bS 1 : AlgCarrier A) = 0)
    (hYx : (bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) =
      (bC 0 : AlgCarrier A))
    (hCne : (bC 0 : AlgCarrier A) ≠ 0) :
    IsIso A (R3d (K := K)) := by
  let S := ZpdPeirce.S (K := K) e
  let X := ZpdPeirce.X (K := K) e
  let Y := ZpdPeirce.Y (K := K) e
  let C := ZpdPeirce.C (K := K) e
  obtain ⟨hXl, hCl, _hYr, _hCr, _hC2, _hYXdim⟩ :=
    r3_211_peirce_structure A e he hA hr hX
  let B : Module.Basis (Fin 7) K (AlgCarrier A) :=
    r3_211Basis (K := K) e he bS bX bY bC
  let wc : Fin 7 → AlgCarrier A := fun i => B i
  let w : Fin 7 → V7 K := fun i => toV A (wc i)
  have hw_li : LinearIndependent K w := by
    change LinearIndependent K (fun i => carrierEquiv A (B i))
    exact B.linearIndependent.map' (carrierEquiv A).toLinearMap
      (by rw [LinearMap.ker_eq_bot]; exact (carrierEquiv A).injective)
  have hv0 : wc 0 = e := by
    change (r3_211Basis (K := K) e he bS bX bY bC 0 : AlgCarrier A) = e
    rw [r3_211Basis_zero]
    exact hbS0
  have hv1 : wc 1 = (bS 1 : AlgCarrier A) := by
    change (r3_211Basis (K := K) e he bS bX bY bC 1 : AlgCarrier A) =
      (bS 1 : AlgCarrier A)
    rw [r3_211Basis_one]
  have hv2 : wc 2 = (bX 0 : AlgCarrier A) := by
    change (r3_211Basis (K := K) e he bS bX bY bC 2 : AlgCarrier A) =
      (bX 0 : AlgCarrier A)
    rw [r3_211Basis_two]
  have hv3 : wc 3 = (bY 0 : AlgCarrier A) := by
    change (r3_211Basis (K := K) e he bS bX bY bC 3 : AlgCarrier A) =
      (bY 0 : AlgCarrier A)
    rw [r3_211Basis_three]
  have hv4 : wc 4 = (bC 0 : AlgCarrier A) := by
    change (r3_211Basis (K := K) e he bS bX bY bC 4 : AlgCarrier A) =
      (bC 0 : AlgCarrier A)
    rw [r3_211Basis_four]
  have hv5 : wc 5 = (bC 1 : AlgCarrier A) := by
    change (r3_211Basis (K := K) e he bS bX bY bC 5 : AlgCarrier A) =
      (bC 1 : AlgCarrier A)
    rw [r3_211Basis_five]
  have hv6 : wc 6 = (bC 2 : AlgCarrier A) := by
    change (r3_211Basis (K := K) e he bS bX bY bC 6 : AlgCarrier A) =
      (bC 2 : AlgCarrier A)
    rw [r3_211Basis_six]
  have hm0S : wc 0 ∈ S := by
    rw [hv0]; exact (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  have hm1S : wc 1 ∈ S := by rw [hv1]; exact (bS 1).2
  have hm2X : wc 2 ∈ X := by rw [hv2]; exact (bX 0).2
  have hm3Y : wc 3 ∈ Y := by rw [hv3]; exact (bY 0).2
  have hm4C : wc 4 ∈ C := by rw [hv4]; exact (bC 0).2
  have hm5C : wc 5 ∈ C := by rw [hv5]; exact (bC 1).2
  have hm6C : wc 6 ∈ C := by rw [hv6]; exact (bC 2).2
  have hXYzero : ∀ a b : AlgCarrier A, a ∈ X → b ∈ Y → a * b = 0 := by
    intro a b ha hb
    have ha' : a ∈ ZpdPeirce.Xl (K := K) e := by rw [hXl]; exact ha
    exact (mem_Xl_imp A e ha').2.1 b hb
  have hXCzero : ∀ a b : AlgCarrier A, a ∈ X → b ∈ C → a * b = 0 := by
    intro a b ha hb
    have ha' : a ∈ ZpdPeirce.Xl (K := K) e := by rw [hXl]; exact ha
    exact (mem_Xl_imp A e ha').2.2 b hb
  have hCYzero : ∀ a b : AlgCarrier A, a ∈ C → b ∈ Y → a * b = 0 := by
    intro a b ha hb
    have ha' : a ∈ ZpdPeirce.Cl (K := K) e := by rw [hCl]; exact ha
    exact (mem_Cl_imp A e ha').2.1 b hb
  have hCCzero : ∀ a b : AlgCarrier A, a ∈ C → b ∈ C → a * b = 0 := by
    intro a b ha hb
    have ha' : a ∈ ZpdPeirce.Cl (K := K) e := by rw [hCl]; exact ha
    exact (mem_Cl_imp A e ha').2.2 b hb
  -- specific products
  have h00 : A.mul (toV A (wc 0)) (toV A (wc 0)) = toV A (wc 0) := by
    rw [← toV_mul]; exact congrArg (toV A) (by rw [hv0]; exact he)
  have h01 : A.mul (toV A (wc 0)) (toV A (wc 1)) = toV A (wc 1) := by
    rw [← toV_mul]; apply congrArg (toV A)
    rw [hv0]
    exact ((ZpdPeirce.mem_S_iff he (wc 1)).mp hm1S).1
  have h10 : A.mul (toV A (wc 1)) (toV A (wc 0)) = toV A (wc 1) := by
    rw [← toV_mul]; apply congrArg (toV A)
    rw [hv0]
    exact ((ZpdPeirce.mem_S_iff he (wc 1)).mp hm1S).2
  have h11 : A.mul (toV A (wc 1)) (toV A (wc 1)) = 0 := by
    rw [← toV_zero A, ← toV_mul]; apply congrArg (toV A)
    rw [hv1]
    simpa [hlam] using hsq
  have h02 : A.mul (toV A (wc 0)) (toV A (wc 2)) = toV A (wc 2) := by
    rw [← toV_mul]; apply congrArg (toV A)
    rw [hv0]
    exact ((ZpdPeirce.mem_X_iff he (wc 2)).mp hm2X).1
  have h12 : A.mul (toV A (wc 1)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]; apply congrArg (toV A)
    rw [hv1, hv2]
    exact hS1X
  have h30 : A.mul (toV A (wc 3)) (toV A (wc 0)) = toV A (wc 3) := by
    rw [← toV_mul]; apply congrArg (toV A)
    rw [hv0]
    exact ((ZpdPeirce.mem_Y_iff he (wc 3)).mp hm3Y).2
  have h31 : A.mul (toV A (wc 3)) (toV A (wc 1)) = 0 := by
    rw [← toV_zero A, ← toV_mul]; apply congrArg (toV A)
    rw [hv3, hv1]
    exact hYbS1
  have h32 : A.mul (toV A (wc 3)) (toV A (wc 2)) = toV A (wc 4) := by
    rw [← toV_mul]; apply congrArg (toV A)
    rw [hv3, hv2, hv4]
    exact hYx
  have hp_0_3 : A.mul (toV A (wc 0)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_Y he hm0S hm3Y)
  have hp_0_4 : A.mul (toV A (wc 0)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hm0S hm4C)
  have hp_0_5 : A.mul (toV A (wc 0)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hm0S hm5C)
  have hp_0_6 : A.mul (toV A (wc 0)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hm0S hm6C)
  have hp_1_3 : A.mul (toV A (wc 1)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_Y he hm1S hm3Y)
  have hp_1_4 : A.mul (toV A (wc 1)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hm1S hm4C)
  have hp_1_5 : A.mul (toV A (wc 1)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hm1S hm5C)
  have hp_1_6 : A.mul (toV A (wc 1)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_S_of_mem_C he hm1S hm6C)
  have hp_2_0 : A.mul (toV A (wc 2)) (toV A (wc 0)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_S he hm2X hm0S)
  have hp_2_1 : A.mul (toV A (wc 2)) (toV A (wc 1)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_S he hm2X hm1S)
  have hp_2_2 : A.mul (toV A (wc 2)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_X_of_mem_X he hm2X hm2X)
  have hp_2_3 : A.mul (toV A (wc 2)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hXYzero (wc 2) (wc 3) hm2X hm3Y)
  have hp_2_4 : A.mul (toV A (wc 2)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hXCzero (wc 2) (wc 4) hm2X hm4C)
  have hp_2_5 : A.mul (toV A (wc 2)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hXCzero (wc 2) (wc 5) hm2X hm5C)
  have hp_2_6 : A.mul (toV A (wc 2)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hXCzero (wc 2) (wc 6) hm2X hm6C)
  have hp_3_3 : A.mul (toV A (wc 3)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_Y he hm3Y hm3Y)
  have hp_3_4 : A.mul (toV A (wc 3)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hm3Y hm4C)
  have hp_3_5 : A.mul (toV A (wc 3)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hm3Y hm5C)
  have hp_3_6 : A.mul (toV A (wc 3)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_Y_of_mem_C he hm3Y hm6C)
  have hp_4_0 : A.mul (toV A (wc 4)) (toV A (wc 0)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he hm4C hm0S)
  have hp_4_1 : A.mul (toV A (wc 4)) (toV A (wc 1)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he hm4C hm1S)
  have hp_4_2 : A.mul (toV A (wc 4)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he hm4C hm2X)
  have hp_4_3 : A.mul (toV A (wc 4)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCYzero (wc 4) (wc 3) hm4C hm3Y)
  have hp_4_4 : A.mul (toV A (wc 4)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 4) (wc 4) hm4C hm4C)
  have hp_4_5 : A.mul (toV A (wc 4)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 4) (wc 5) hm4C hm5C)
  have hp_4_6 : A.mul (toV A (wc 4)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 4) (wc 6) hm4C hm6C)
  have hp_5_0 : A.mul (toV A (wc 5)) (toV A (wc 0)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he hm5C hm0S)
  have hp_5_1 : A.mul (toV A (wc 5)) (toV A (wc 1)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he hm5C hm1S)
  have hp_5_2 : A.mul (toV A (wc 5)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he hm5C hm2X)
  have hp_5_3 : A.mul (toV A (wc 5)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCYzero (wc 5) (wc 3) hm5C hm3Y)
  have hp_5_4 : A.mul (toV A (wc 5)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 5) (wc 4) hm5C hm4C)
  have hp_5_5 : A.mul (toV A (wc 5)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 5) (wc 5) hm5C hm5C)
  have hp_5_6 : A.mul (toV A (wc 5)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 5) (wc 6) hm5C hm6C)
  have hp_6_0 : A.mul (toV A (wc 6)) (toV A (wc 0)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he hm6C hm0S)
  have hp_6_1 : A.mul (toV A (wc 6)) (toV A (wc 1)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_S he hm6C hm1S)
  have hp_6_2 : A.mul (toV A (wc 6)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (ZpdPeirce.mul_eq_zero_of_mem_C_of_mem_X he hm6C hm2X)
  have hp_6_3 : A.mul (toV A (wc 6)) (toV A (wc 3)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCYzero (wc 6) (wc 3) hm6C hm3Y)
  have hp_6_4 : A.mul (toV A (wc 6)) (toV A (wc 4)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 6) (wc 4) hm6C hm4C)
  have hp_6_5 : A.mul (toV A (wc 6)) (toV A (wc 5)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 6) (wc 5) hm6C hm5C)
  have hp_6_6 : A.mul (toV A (wc 6)) (toV A (wc 6)) = 0 := by
    rw [← toV_zero A, ← toV_mul]
    exact congrArg (toV A) (hCCzero (wc 6) (wc 6) hm6C hm6C)
  have hAeq : ∀ i j : Fin 7,
      A.mul (w i) (w j) =
        ∑ l : Fin 7, ((R3d (K := K)).n i j l : K) • w l := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [R3d, Alg7Gen.ofAlg7, Zpd.Dim7.R3d, Alg7.ofTable, nR3d, w, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, smul_zero, add_zero, zero_add,
        Fin.zero_eta, Fin.mk_one, Fin.succ_zero_eq_one, Fin.reduceSucc, Fin.reduceFinMk,
        h00, h01, h10, h11, h02, h12, h30, h31, h32,
        h00, h01, h02, hp_0_3, hp_0_4, hp_0_5, hp_0_6, h10,
        h11, h12, hp_1_3, hp_1_4, hp_1_5, hp_1_6, hp_2_0, hp_2_1,
        hp_2_2, hp_2_3, hp_2_4, hp_2_5, hp_2_6, h30, h31, h32,
        hp_3_3, hp_3_4, hp_3_5, hp_3_6, hp_4_0, hp_4_1, hp_4_2, hp_4_3,
        hp_4_4, hp_4_5, hp_4_6, hp_5_0, hp_5_1, hp_5_2, hp_5_3, hp_5_4,
        hp_5_5, hp_5_6, hp_6_0, hp_6_1, hp_6_2, hp_6_3, hp_6_4, hp_6_5,
        hp_6_6
        ]
  exact isIso_of_basis_table A (R3d (K := K)) w hw_li hAeq

end ZpdGenNonnil
