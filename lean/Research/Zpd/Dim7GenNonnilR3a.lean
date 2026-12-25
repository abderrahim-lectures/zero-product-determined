import Research.Zpd.Dim7GenNonnilR3d


/-!
# The `(2,1,1,3)` case with `a² = λ a`, `λ ≠ 0`: identification with `R3a`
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

lemma r3a_S_basis_and_products (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e)
    (hS : Module.finrank K (ZpdPeirce.S (K := K) e) = 2)
    (bS : Module.Basis (Fin 2) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (lam : K) (hlam : lam ≠ 0)
    (hbS0 : (bS 0 : AlgCarrier A) = e)
    (hsq : (bS 1 : AlgCarrier A) * (bS 1 : AlgCarrier A) =
      lam • (bS 1 : AlgCarrier A))
    (hS1X : (bS 1 : AlgCarrier A) * (bX 0 : AlgCarrier A) = 0)
    (hYbS1 : (bY 0 : AlgCarrier A) * (bS 1 : AlgCarrier A) = 0) :
    ∃ bSa : Module.Basis (Fin 2) K (ZpdPeirce.S (K := K) e),
      (bSa 0 : AlgCarrier A) = e - (lam⁻¹ : K) • (bS 1 : AlgCarrier A) ∧
      (bSa 1 : AlgCarrier A) = (lam⁻¹ : K) • (bS 1 : AlgCarrier A) ∧
      (bSa 0 : AlgCarrier A) * (bSa 0 : AlgCarrier A) = (bSa 0 : AlgCarrier A) ∧
      (bSa 1 : AlgCarrier A) * (bSa 1 : AlgCarrier A) = (bSa 1 : AlgCarrier A) ∧
      (bSa 0 : AlgCarrier A) * (bSa 1 : AlgCarrier A) = 0 ∧
      (bSa 1 : AlgCarrier A) * (bSa 0 : AlgCarrier A) = 0 ∧
      (bSa 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) = (bX 0 : AlgCarrier A) ∧
      (bSa 1 : AlgCarrier A) * (bX 0 : AlgCarrier A) = 0 ∧
      (bY 0 : AlgCarrier A) * (bSa 0 : AlgCarrier A) = (bY 0 : AlgCarrier A) ∧
      (bY 0 : AlgCarrier A) * (bSa 1 : AlgCarrier A) = 0 := by
  let S := ZpdPeirce.S (K := K) e
  let aS : S := bS 1
  let pS : S := (lam⁻¹ : K) • aS
  let e1S : S := bS 0 - pS
  have hp_ne : pS ≠ 0 := by
    intro hzero
    have h' : (lam⁻¹ : K) • (bS 1 : S) = 0 := hzero
    rcases smul_eq_zero.mp h' with hc | ha
    · exact inv_ne_zero hlam hc
    · exact Module.Basis.ne_zero bS 1 ha
  have hnot : ∀ c : K, c • pS ≠ e1S := by
    intro c hc
    have hb := linearIndependent_fin2.mp bS.linearIndependent
    have hrel : ((c + 1) * lam⁻¹) • (bS 1) = bS 0 := by
      calc
        ((c + 1) * lam⁻¹) • (bS 1)
            = (c + 1) • ((lam⁻¹ : K) • (bS 1)) := by rw [smul_smul]
        _ = (c + 1) • pS := rfl
        _ = c • pS + pS := by rw [add_smul, one_smul]
        _ = e1S + pS := by rw [hc]
        _ = bS 0 := by
            simp only [e1S, sub_add_cancel]
    exact hb.2 _ hrel
  have hlin : LinearIndependent K ![e1S, pS] :=
    linearIndependent_fin2_of_not_smul (K := K) e1S pS hp_ne hnot
  let bSa : Module.Basis (Fin 2) K S :=
    basisOfLinearIndependentOfCardEqFinrank (K := K) (V := S)
      (b := ![e1S, pS]) hlin (by rw [Fintype.card_fin, hS])
  have hbSa0S : bSa 0 = e1S := by
    change (basisOfLinearIndependentOfCardEqFinrank (K := K)
      (b := ![e1S, pS]) hlin _) 0 = e1S
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero]
  have hbSa1S : bSa 1 = pS := by
    change (basisOfLinearIndependentOfCardEqFinrank (K := K)
      (b := ![e1S, pS]) hlin _) 1 = pS
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_one,
      Matrix.cons_val_zero]
  have hbSa0 : (bSa 0 : AlgCarrier A) =
      e - (lam⁻¹ : K) • (bS 1 : AlgCarrier A) := by
    have h := congrArg Subtype.val hbSa0S
    simpa [e1S, pS, hbS0] using h
  have hbSa1 : (bSa 1 : AlgCarrier A) =
      (lam⁻¹ : K) • (bS 1 : AlgCarrier A) := by
    have h := congrArg Subtype.val hbSa1S
    simpa [pS] using h
  let aA : AlgCarrier A := (bS 1 : AlgCarrier A)
  let pA : AlgCarrier A := (lam⁻¹ : K) • aA
  have hpA_eq : pA = (bSa 1 : AlgCarrier A) := by
    rw [hbSa1]
  have he1A_eq : e - pA = (bSa 0 : AlgCarrier A) := by
    rw [hbSa0]
  have haS : aA ∈ S := (bS 1).2
  have heS : e ∈ S := (ZpdPeirce.mem_S_iff he e).mpr ⟨he, he⟩
  have heaR : e * aA = aA := ((ZpdPeirce.mem_S_iff he aA).mp haS).1
  have haeR : aA * e = aA := ((ZpdPeirce.mem_S_iff he aA).mp haS).2
  have hpa_sq : pA * pA = pA := by
    change ((lam⁻¹ : K) • aA) * ((lam⁻¹ : K) • aA) = (lam⁻¹ : K) • aA
    rw [smul_mul_assoc, mul_smul_comm, hsq, smul_smul]
    rw [smul_smul]
    have hcoef : (lam⁻¹ * lam⁻¹) * lam = lam⁻¹ := by field_simp
    rw [hcoef]
  have hep_left : e * pA = pA := by
    change e * ((lam⁻¹ : K) • aA) = (lam⁻¹ : K) • aA
    rw [mul_smul_comm, heaR]
  have hep_right : pA * e = pA := by
    change ((lam⁻¹ : K) • aA) * e = (lam⁻¹ : K) • aA
    rw [smul_mul_assoc, haeR]
  have he1_sq : (e - pA) * (e - pA) = e - pA := by
    rw [sub_mul, mul_sub, mul_sub, he, hep_left, hep_right, hpa_sq]
    simp only [sub_self, sub_zero]
  have he1p : (e - pA) * pA = 0 := by
    rw [sub_mul, hep_left, hpa_sq, sub_self]
  have hpe1 : pA * (e - pA) = 0 := by
    rw [mul_sub, hep_right, hpa_sq, sub_self]
  have hpx : pA * (bX 0 : AlgCarrier A) = 0 := by
    change ((lam⁻¹ : K) • aA) * (bX 0 : AlgCarrier A) = 0
    rw [smul_mul_assoc, hS1X, smul_zero]
  have he1x : (e - pA) * (bX 0 : AlgCarrier A) = (bX 0 : AlgCarrier A) := by
    rw [sub_mul, hpx, sub_zero]
    exact ((ZpdPeirce.mem_X_iff he (bX 0)).mp (bX 0).2).1
  have hyp : (bY 0 : AlgCarrier A) * pA = 0 := by
    change (bY 0 : AlgCarrier A) * ((lam⁻¹ : K) • aA) = 0
    rw [mul_smul_comm, hYbS1, smul_zero]
  have hye1 : (bY 0 : AlgCarrier A) * (e - pA) = (bY 0 : AlgCarrier A) := by
    rw [mul_sub, hyp, sub_zero]
    exact ((ZpdPeirce.mem_Y_iff he (bY 0)).mp (bY 0).2).2
  refine ⟨bSa, hbSa0, hbSa1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbSa0]; exact he1_sq
  · rw [hbSa1]
    change pA * pA = pA
    exact hpa_sq
  · rw [hbSa0, hbSa1]
    change (e - pA) * pA = 0
    exact he1p
  · rw [hbSa0, hbSa1]
    change pA * (e - pA) = 0
    exact hpe1
  · rw [hbSa0]
    change (e - pA) * (bX 0 : AlgCarrier A) = (bX 0 : AlgCarrier A)
    exact he1x
  · rw [hbSa1]; exact hpx
  · rw [hbSa0]
    change (bY 0 : AlgCarrier A) * (e - pA) = (bY 0 : AlgCarrier A)
    exact hye1
  · rw [hbSa1]; exact hyp

theorem isIso_R3a_of_211_normalized (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hA : InDecompClass A)
    (hS : Module.finrank K (ZpdPeirce.S (K := K) e) = 2)
    (hX : Module.finrank K (ZpdPeirce.X (K := K) e) = 1)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 3)
    (bS : Module.Basis (Fin 2) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin 1) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin 1) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin 3) K (ZpdPeirce.C (K := K) e))
    (lam : K) (hlam : lam ≠ 0)
    (hbS0 : (bS 0 : AlgCarrier A) = e)
    (hsq : (bS 1 : AlgCarrier A) * (bS 1 : AlgCarrier A) =
      lam • (bS 1 : AlgCarrier A))
    (hS1X : (bS 1 : AlgCarrier A) * (bX 0 : AlgCarrier A) = 0)
    (hYbS1 : (bY 0 : AlgCarrier A) * (bS 1 : AlgCarrier A) = 0)
    (hYx : (bY 0 : AlgCarrier A) * (bX 0 : AlgCarrier A) =
      (bC 0 : AlgCarrier A))
    (hCne : (bC 0 : AlgCarrier A) ≠ 0) :
    IsIso A (R3a (K := K)) := by
  let S := ZpdPeirce.S (K := K) e
  let X := ZpdPeirce.X (K := K) e
  let Y := ZpdPeirce.Y (K := K) e
  let C := ZpdPeirce.C (K := K) e
  obtain ⟨bSa, hSa0, hSa1, hSa_sq0, hSa_sq1, hSa_01, hSa_10,
    hSa_0x, hSa_1x, hy_0, hy_1⟩ :=
    r3a_S_basis_and_products A e he hS bS bX bY lam hlam hbS0 hsq hS1X hYbS1
  obtain ⟨hXl, hCl, _hYr, _hCr, _hC2, _hYXdim⟩ :=
    r3_211_peirce_structure A e he hA hr hX
  let B : Module.Basis (Fin 7) K (AlgCarrier A) :=
    r3_211Basis (K := K) e he bSa bX bY bC
  let wc : Fin 7 → AlgCarrier A := fun i => B i
  let w : Fin 7 → V7 K := fun i => toV A (wc i)
  have hw_li : LinearIndependent K w := by
    change LinearIndependent K (fun i => carrierEquiv A (B i))
    exact B.linearIndependent.map' (carrierEquiv A).toLinearMap
      (by rw [LinearMap.ker_eq_bot]; exact (carrierEquiv A).injective)
  have hv0 : wc 0 = e - (lam⁻¹ : K) • (bS 1 : AlgCarrier A) := by
    change (r3_211Basis (K := K) e he bSa bX bY bC 0 : AlgCarrier A) = _
    rw [r3_211Basis_zero]
    exact hSa0
  have hv1 : wc 1 = (lam⁻¹ : K) • (bS 1 : AlgCarrier A) := by
    change (r3_211Basis (K := K) e he bSa bX bY bC 1 : AlgCarrier A) = _
    rw [r3_211Basis_one]
    exact hSa1
  have hv2 : wc 2 = (bX 0 : AlgCarrier A) := by
    change (r3_211Basis (K := K) e he bSa bX bY bC 2 : AlgCarrier A) =
      (bX 0 : AlgCarrier A)
    rw [r3_211Basis_two]
  have hv3 : wc 3 = (bY 0 : AlgCarrier A) := by
    change (r3_211Basis (K := K) e he bSa bX bY bC 3 : AlgCarrier A) =
      (bY 0 : AlgCarrier A)
    rw [r3_211Basis_three]
  have hv4 : wc 4 = (bC 0 : AlgCarrier A) := by
    change (r3_211Basis (K := K) e he bSa bX bY bC 4 : AlgCarrier A) =
      (bC 0 : AlgCarrier A)
    rw [r3_211Basis_four]
  have hv5 : wc 5 = (bC 1 : AlgCarrier A) := by
    change (r3_211Basis (K := K) e he bSa bX bY bC 5 : AlgCarrier A) =
      (bC 1 : AlgCarrier A)
    rw [r3_211Basis_five]
  have hv6 : wc 6 = (bC 2 : AlgCarrier A) := by
    change (r3_211Basis (K := K) e he bSa bX bY bC 6 : AlgCarrier A) =
      (bC 2 : AlgCarrier A)
    rw [r3_211Basis_six]
  have hm0S : wc 0 ∈ S := by
    change (r3_211Basis (K := K) e he bSa bX bY bC 0 : AlgCarrier A) ∈ S
    rw [r3_211Basis_zero]
    exact (bSa 0).2
  have hm1S : wc 1 ∈ S := by
    change (r3_211Basis (K := K) e he bSa bX bY bC 1 : AlgCarrier A) ∈ S
    rw [r3_211Basis_one]
    exact (bSa 1).2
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
  have h00 : A.mul (toV A (wc 0)) (toV A (wc 0)) = toV A (wc 0) := by
    rw [← toV_mul]; apply congrArg (toV A)
    rw [hv0, ← hSa0]
    exact hSa_sq0
  have h11 : A.mul (toV A (wc 1)) (toV A (wc 1)) = toV A (wc 1) := by
    rw [← toV_mul]; apply congrArg (toV A)
    rw [hv1, ← hSa1]
    exact hSa_sq1
  have h01 : A.mul (toV A (wc 0)) (toV A (wc 1)) = 0 := by
    rw [← toV_zero A, ← toV_mul]; apply congrArg (toV A)
    rw [hv0, hv1, ← hSa0, ← hSa1]
    exact hSa_01
  have h10 : A.mul (toV A (wc 1)) (toV A (wc 0)) = 0 := by
    rw [← toV_zero A, ← toV_mul]; apply congrArg (toV A)
    rw [hv1, hv0, ← hSa0, ← hSa1]
    exact hSa_10
  have h02 : A.mul (toV A (wc 0)) (toV A (wc 2)) = toV A (wc 2) := by
    rw [← toV_mul]; apply congrArg (toV A)
    rw [hv0, hv2, ← hSa0]
    exact hSa_0x
  have h12 : A.mul (toV A (wc 1)) (toV A (wc 2)) = 0 := by
    rw [← toV_zero A, ← toV_mul]; apply congrArg (toV A)
    rw [hv1, hv2, ← hSa1]
    exact hSa_1x
  have h30 : A.mul (toV A (wc 3)) (toV A (wc 0)) = toV A (wc 3) := by
    rw [← toV_mul]; apply congrArg (toV A)
    rw [hv3, hv0, ← hSa0]
    exact hy_0
  have h31 : A.mul (toV A (wc 3)) (toV A (wc 1)) = 0 := by
    rw [← toV_zero A, ← toV_mul]; apply congrArg (toV A)
    rw [hv3, hv1, ← hSa1]
    exact hy_1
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
        ∑ l : Fin 7, ((R3a (K := K)).n i j l : K) • w l := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [R3a, Alg7Gen.ofAlg7, Zpd.Dim7.R3a, Alg7.ofTable, nR3a, w, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, smul_zero, add_zero, zero_add,
        Fin.zero_eta, Fin.mk_one, Fin.succ_zero_eq_one, Fin.reduceSucc, Fin.reduceFinMk,
        h00, h11, h01, h10, h02, h12, h30, h31, h32,
        h00, h01, h02, hp_0_3, hp_0_4, hp_0_5, hp_0_6, h10,
        h11, h12, hp_1_3, hp_1_4, hp_1_5, hp_1_6, hp_2_0, hp_2_1,
        hp_2_2, hp_2_3, hp_2_4, hp_2_5, hp_2_6, h30, h31, h32,
        hp_3_3, hp_3_4, hp_3_5, hp_3_6, hp_4_0, hp_4_1, hp_4_2, hp_4_3,
        hp_4_4, hp_4_5, hp_4_6, hp_5_0, hp_5_1, hp_5_2, hp_5_3, hp_5_4,
        hp_5_5, hp_5_6, hp_6_0, hp_6_1, hp_6_2, hp_6_3, hp_6_4, hp_6_5,
        hp_6_6
        ]
  exact isIso_of_basis_table A (R3a (K := K)) w hw_li hAeq

/-- In the `(2,1,1,3)` Peirce case the algebra is `R3a` or `R3d`. -/
theorem isIso_R3a_or_R3d_of_211 (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hS : Module.finrank K (ZpdPeirce.S (K := K) e) = 2)
    (hX : Module.finrank K (ZpdPeirce.X (K := K) e) = 1)
    (hY : Module.finrank K (ZpdPeirce.Y (K := K) e) = 1)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 3) :
    IsIso A (R3a (K := K)) ∨ IsIso A (R3d (K := K)) := by
  obtain ⟨bS, bX, bY, bC, lam, hbS0, hsq, hS1X, hYbS1, hYx, hCne⟩ :=
    r3_211_normalized_bases A e he hne hA hS hX hY hr
  by_cases hlam : lam = 0
  · exact Or.inr (isIso_R3d_of_211_normalized A e he hA hX hr
      bS bX bY bC lam hlam hbS0 hsq hS1X hYbS1 hYx hCne)
  · exact Or.inl (isIso_R3a_of_211_normalized A e he hA hS hX hr
      bS bX bY bC lam hlam hbS0 hsq hS1X hYbS1 hYx hCne)

end ZpdGenNonnil
