import Research.Zpd.Dim7GenNonnilR6Dichotomy
import Research.Zpd.Dim7GenNonnilR6CubeZero
import Research.Zpd.Dim7RadicalLift
import Research.Zpd.Dim7GenNonnilAssembly
import Research.Zpd.Dim7GenKernelNF
import Research.Zpd.Dim7NilGen

/-!
# Unconditional generic corrected `r = 6` branch and downstream theorems

This module ports the coordinate uncoupling `Dim7NonnilR6Unconditional` to the
`K`-valued table encoding `Alg7Gen K`.  It combines the generic tensor
dichotomy, generic `CubeZero → mR6` basis theorem, and generic radical-lift
idempotent existence, then feeds the generic assembly to obtain unconditional
generic `thm:nonnilpotent`, `thm:main` and `thm:kernels` for arbitrary based
seven-dimensional algebras.
-/

open Zpd.Dim7
open Zpd.Dim7Gen
open ZpdGenNonnil
open ZpdGenNonnilR6
open ZpdDim7RadicalLift

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZpdGenNonnilR6Corrected

variable {K : Type*} [Field K]

lemma cubeZero_of_C3Zero {A : Alg7Gen K} {e : ZpdGenNonnil.AlgCarrier A}
    (h : ZpdGenNonnilR6.C3Zero A e) : ZpdGenNonnilR6.CubeZero A e := by
  intro x y z
  exact h x x.2 y y.2 z z.2

lemma C3Zero_of_cubeZero {A : Alg7Gen K} {e : ZpdGenNonnil.AlgCarrier A}
    (h : ZpdGenNonnilR6.CubeZero A e) : ZpdGenNonnilR6.C3Zero A e := by
  intro a ha b hb c hc
  exact h ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩

theorem peirceCornerPow_two_eq_bot_iff_cubeZero_gen {A : Alg7Gen K}
    {e : ZpdGenNonnil.AlgCarrier A} (he : e * e = e) :
    peirceCornerPow (K := K) e 2 = ⊥ ↔ ZpdGenNonnilR6.CubeZero (K := K) A e := by
  constructor
  · intro h x y z
    exact triple_mul_eq_zero_of_peirceCornerPow_two_eq_bot h x.2 y.2 z.2
  · intro hcube
    apply le_antisymm
    · rw [peirceCornerPow_two, ZpdPeirce.mulSpan, Submodule.span_le]
      rintro t ⟨u, hu, v, hv, rfl⟩
      have huLC := ZpdGenNonnilR6.C2_le_LC_of_cubeZero A e he hcube hu
      rw [ZpdPeirce.LC, Submodule.mem_inf, ZpdPeirce.annLWithin] at huLC
      exact (Submodule.mem_bot _).mpr (huLC.2 v hv)
    · exact bot_le

/-- Nilpotence of the generic Peirce corner forces `C³ = 0` in the `r = 6` case. -/
theorem r6CubeZeroStatementGen : ∀ (A : Alg7Gen K)
    (e : ZpdGenNonnil.AlgCarrier A) (he : e * e = e),
    e ≠ 0 → ZpdGenNonnil.InDecompClass A →
    Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
    IsNilpotentPeirceCorner (K := K) e he →
    peirceCornerPow (K := K) e 2 = ⊥ := by
  intro A e he hne hA hr hnil
  obtain ⟨hS, hX, hY, hC2dim, hLC, hRC⟩ :=
    ZpdGenNonnil.dimC_eq_six_corner_dims A e he hne hA hr
  have hC2_ne_bot : ZpdPeirce.C2 (K := K) e ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hC2dim
    norm_num at hC2dim
  have hC_ne_bot : ZpdPeirce.C (K := K) e ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hr
    norm_num at hr
  rcases ZpdGenNonnilR6.r6_C3_zero_or_mulSpan_C2_C_eq A e he hne hA hr with hC3 | hC2C
  · exact (peirceCornerPow_two_eq_bot_iff_cubeZero_gen he).mpr
      (cubeZero_of_C3Zero hC3)
  · exfalso
    obtain ⟨m, hm⟩ :=
      exists_peirceCornerPow_eq_bot_of_isNilpotentPeirceCorner hnil
    have hge : ∀ k : ℕ, ZpdPeirce.C2 (K := K) e ≤
        ZpdDim7RadicalLift.peirceCornerPow (K := K) e (k + 2) := by
      intro k
      induction k with
      | zero =>
          rw [zero_add, ZpdDim7RadicalLift.peirceCornerPow_two, hC2C]
      | succ k ih =>
          change ZpdPeirce.C2 (K := K) e ≤
            ZpdPeirce.mulSpan (K := K)
              (ZpdDim7RadicalLift.peirceCornerPow (K := K) e (k + 2))
              (ZpdPeirce.C (K := K) e)
          calc ZpdPeirce.C2 (K := K) e =
                ZpdPeirce.mulSpan (K := K)
                  (ZpdPeirce.C2 (K := K) e) (ZpdPeirce.C (K := K) e) := hC2C.symm
            _ ≤ ZpdPeirce.mulSpan (K := K)
                  (ZpdDim7RadicalLift.peirceCornerPow (K := K) e (k + 2))
                  (ZpdPeirce.C (K := K) e) :=
                ZpdPeirce.mulSpan_mono ih (le_refl (ZpdPeirce.C (K := K) e))
    cases m with
    | zero =>
        change ZpdPeirce.C (K := K) e = ⊥ at hm
        exact hC_ne_bot hm
    | succ k =>
        cases k with
        | zero =>
            change ZpdPeirce.C2 (K := K) e = ⊥ at hm
            exact hC2_ne_bot hm
        | succ k =>
            have hle := hge k
            rw [hm] at hle
            exact hC2_ne_bot (le_antisymm hle bot_le)

/-- Generic `CubeZero → mR6` isomorphism (from the ported quotient-tensor proof). -/
theorem isIso_mR6_of_cubeZero (A : Alg7Gen K)
    (e : ZpdGenNonnil.AlgCarrier A) (he : e * e = e)
    (hne : e ≠ 0) (hA : ZpdGenNonnil.InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hcube : ZpdGenNonnilR6.CubeZero (K := K) A e) :
    ZpdGenNonnil.IsIso A (Zpd.Dim7Gen.mR6 (K := K)) := by
  simpa only [ZpdGenNonnil.R6, Zpd.Dim7Gen.mR6] using
    (ZpdGenNonnilR6.isIso_R6_of_cubeZero A e he hne hA hr hcube)

/-- Generic corrected nilpotent-corner `r = 6` implication. -/
theorem isIso_mR6_of_nilpotentCorner (A : Alg7Gen K)
    (e : ZpdGenNonnil.AlgCarrier A) (he : e * e = e)
    (hne : e ≠ 0) (hA : ZpdGenNonnil.InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hnil : IsNilpotentPeirceCorner (K := K) e he) :
    ZpdGenNonnil.IsIso A (Zpd.Dim7Gen.mR6 (K := K)) := by
  exact isIso_mR6_of_cubeZero A e he hne hA hr
    ((peirceCornerPow_two_eq_bot_iff_cubeZero_gen he).mp
      (r6CubeZeroStatementGen A e he hne hA hr hnil))

/-- Generic radical-lift idempotent with nilpotent Peirce corner. -/
theorem exists_nonzero_idempotent_nilpotent_peirceCorner_gen
    (A : Alg7Gen K) (hnon : ZpdGenNonnil.IsNonNilpotentAlg A) :
    ∃ e : ZpdGenNonnil.AlgCarrier A, e ≠ 0 ∧ ∃ he : e * e = e,
      ∃ m : ℕ, ZpdDim7Idem.powSubG (K := K)
        (peirceCornerSubalgebra (K := K) e he) m = ⊥ := by
  apply ZpdDim7RadicalLift.exists_nonzero_idempotent_nilpotent_peirceCorner_generic
    (K := K) (B := ZpdGenNonnil.AlgCarrier A)
  rintro ⟨m, hm⟩
  apply hnon
  refine ⟨m, ?_⟩
  have h1 : ZpdGenNonnil.algPowGen A m = ⊥ := hm
  rw [ZpdGenNonnil.algPowGen_eq_apow A m] at h1
  exact h1

/-- Generic exact-one non-nilpotent classification from the corrected
nilpotent-corner `r = 6` step and the low-rank port. -/
theorem nonNilpotent_classification_gen
    (A : Alg7Gen K) (hnon : ZpdGenNonnil.IsNonNilpotentAlg A) (hA : ZpdGenNonnil.InDecompClass A) :
    ∃! i : Fin 8, ZpdGenNonnil.IsIso A (ZpdGenNonnil.genModel8 (K := K) i) := by
  obtain ⟨e, hne, he, m, hm⟩ :=
    exists_nonzero_idempotent_nilpotent_peirceCorner_gen A hnon
  have hc := ZpdGenNonnil.dimC_cases A e he hne hA
  have h5 := ZpdGenNonnil.finrank_C_ne_five A e he hne hA
  rcases hc with h2 | h3 | h4 | h5' | h6
  · exact ZpdGenNonnil.existsUnique_genModel8_iso_of_exists
      ⟨0, ZpdGenNonnil.isIso_mR2_of_finrank_C_two A e he hne hA h2⟩
  · rcases ZpdGenNonnil.r3_classification_gen A e he hne hA h3 with h | h | h | h
    · exact ZpdGenNonnil.existsUnique_genModel8_iso_of_exists ⟨1, h⟩
    · exact ZpdGenNonnil.existsUnique_genModel8_iso_of_exists ⟨2, h⟩
    · exact ZpdGenNonnil.existsUnique_genModel8_iso_of_exists ⟨3, h⟩
    · exact ZpdGenNonnil.existsUnique_genModel8_iso_of_exists ⟨4, h⟩
  · rcases ZpdGenNonnil.r4_isIso_trichotomy_gen A e he hne hA h4 with h | h | h
    · exact ZpdGenNonnil.existsUnique_genModel8_iso_of_exists ⟨5, h⟩
    · exact ZpdGenNonnil.existsUnique_genModel8_iso_of_exists ⟨6, h⟩
    · exact ZpdGenNonnil.existsUnique_genModel8_iso_of_exists ⟨1, h⟩
  · exact absurd h5' h5
  · exact ZpdGenNonnil.existsUnique_genModel8_iso_of_exists
      ⟨7, isIso_mR6_of_nilpotentCorner A e he hne hA h6 ⟨m, hm⟩⟩

/-- Generic thirteen-model disjunction, unconditional over every field. -/
theorem isModel13Gen_unconditional (A : Alg7Gen K) (hA : ZpdGenNonnil.InDecompClass A) :
    Zpd.Dim7Gen.IsModel13Gen (K := K) A := by
  by_cases hnil : ZpdGenNonnil.IsNilpotentAlg A
  · rcases ZpdDim7ClassificationGen.thm_nilpotent A hnil hA with
      h | h | h | h | h <;>
      repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · have hnon : ZpdGenNonnil.IsNonNilpotentAlg A := hnil
    rcases nonNilpotent_classification_gen A hnon hA with ⟨i, hi, _⟩
    fin_cases i
    · exact Or.inl (by simpa [ZpdGenNonnil.genModel8] using hi)
    · exact Or.inr (Or.inl (by simpa [ZpdGenNonnil.genModel8] using hi))
    · exact Or.inr (Or.inr (Or.inl (by simpa [ZpdGenNonnil.genModel8] using hi)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [ZpdGenNonnil.genModel8] using hi))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [ZpdGenNonnil.genModel8] using hi)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [ZpdGenNonnil.genModel8] using hi))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [ZpdGenNonnil.genModel8] using hi)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [ZpdGenNonnil.genModel8] using hi))))))))

/-- Unconditional generic `thm:main` implication list and value conclusion. -/
theorem thm_mainGen_unconditional {A : Alg7Gen K} (hA : ZpdGenNonnil.InDecompClass A) :
    ((ZpdGenNonnil.IsIso A (mR2 (K := K)) → mAlgGen A = 41) ∧
      (ZpdGenNonnil.IsIso A (mR3b (K := K)) → mAlgGen A = 41) ∧
      (ZpdGenNonnil.IsIso A (mR3c (K := K)) → mAlgGen A = 41) ∧
      (ZpdGenNonnil.IsIso A (mR3d (K := K)) → mAlgGen A = 41) ∧
      (ZpdGenNonnil.IsIso A (mNall (K := K)) → mAlgGen A = 41) ∧
      (ZpdGenNonnil.IsIso A (mNmn (K := K)) → mAlgGen A = 41) ∧
      (ZpdGenNonnil.IsIso A (mNml (K := K)) → mAlgGen A = 41) ∧
      (ZpdGenNonnil.IsIso A (mNnl (K := K)) → mAlgGen A = 41) ∧
      (ZpdGenNonnil.IsIso A (mNdist (K := K)) → mAlgGen A = 41) ∧
      (ZpdGenNonnil.IsIso A (mR3a (K := K)) → mAlgGen A = 40) ∧
      (ZpdGenNonnil.IsIso A (mR4i (K := K)) → mAlgGen A = 40) ∧
      (ZpdGenNonnil.IsIso A (mR4p (K := K)) → mAlgGen A = 40) ∧
      (ZpdGenNonnil.IsIso A (mR6 (K := K)) → mAlgGen A = 40)) ∧
      (mAlgGen A = 41 ∨ mAlgGen A = 40) :=
  Zpd.Dim7Gen.thm_mainGen_of_classification
    (fun G hG => isModel13Gen_unconditional G hG) hA

/-- Unconditional arbitrary-based-algebra `thm:main`. -/
theorem thm_mainGen_ofBasis_unconditional
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hA : Zpd.Dim7Gen.InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b)) :
    Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 41 ∨
      Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 40 :=
  (thm_mainGen_unconditional hA).2

/-- Unconditional arbitrary-based-algebra `thm:main`, in the intrinsic
`InDecompClassOf` formulation of `Dim7GenKernelNF`. -/
theorem thm_main_intrinsic_unconditional
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hA : ZpdDim7GenKernelNF.InDecompClassOf K A) :
    Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 41 ∨
      Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 40 :=
  ZpdDim7GenKernelNF.thm_main_intrinsic_of_classification
    (fun G hG => isModel13Gen_unconditional G hG) b hA

/-- Unconditional generic `thm:kernels` normal forms for every decomposition. -/
theorem thm_kernelsGen_unconditional {A : Alg7Gen K} (hA : ZpdGenNonnil.InDecompClass A)
    (D : ZpdDim7GenKernelNF.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7KernelNF.IsKernelNormalForm (K := K)
      (ZpdDim7GenKernelNF.kernelSub A D bX bY) :=
  ZpdDim7GenKernelNF.thm_kernelsGen_of_classification
    (fun G hG => isModel13Gen_unconditional G hG) hA D bX bY

/-- Unconditional arbitrary-based-algebra `thm:kernels`. -/
theorem thm_kernels_intrinsic_unconditional
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hA : ZpdDim7GenKernelNF.InDecompClassOf (K := K) (A := A))
    (D : ZpdDim7GenKernelNF.DecompOf K A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7KernelNF.IsKernelNormalForm (K := K)
      (ZpdDim7GenKernelNF.kernelSubOf K A D bX bY) :=
  ZpdDim7GenKernelNF.thm_kernels_intrinsic_of_classification
    (fun G hG => isModel13Gen_unconditional G hG) b hA D bX bY

/-- Any `IsIsoToCoord` model is `Alg7Gen`-isomorphic to the coordinate model
`ofBasis b`. -/
lemma isIso_alg7Gen_of_isIsoToCoord_ofBasis
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A) {M : Alg7Gen K}
    (hAM : Zpd.Dim7Gen.IsIsoToCoord A M) :
    ZpdGenNonnil.IsIso (Zpd.Dim7Gen.ofBasis (K := K) b) M := by
  rcases hAM with ⟨eM, hM⟩
  have hG : ∀ u v : V7 K,
      b.equivFun.symm ((Zpd.Dim7Gen.ofBasis (K := K) b).mul u v) =
        b.equivFun.symm u * b.equivFun.symm v := by
    intro u v
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply, Zpd.Dim7Gen.equivFun_mul]
    simp only [LinearEquiv.apply_symm_apply]
  refine ⟨b.equivFun.symm.trans eM, ?_⟩
  intro u v
  change eM (b.equivFun.symm ((Zpd.Dim7Gen.ofBasis (K := K) b).mul u v)) =
    M.mul (eM (b.equivFun.symm u)) (eM (b.equivFun.symm v))
  rw [hG u v, hM]

/-- Unconditional arbitrary-based-algebra nonnilpotent exact-one
classification, expressed via `IsIsoToCoord`. -/
theorem nonNilpotent_classification_ofBasis_unconditional
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hnon : Zpd.Dim7Gen.IsNonNilpotentAlg (Zpd.Dim7Gen.ofBasis (K := K) b))
    (hA : Zpd.Dim7Gen.InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b)) :
    ∃! i : Fin 8, Zpd.Dim7Gen.IsIsoToCoord A
      (ZpdGenNonnil.genModel8 (K := K) i) := by
  rcases nonNilpotent_classification_gen (Zpd.Dim7Gen.ofBasis (K := K) b)
    hnon hA with ⟨i, hi, huniq⟩
  refine ⟨i, ?_, ?_⟩
  · exact ZpdGenNonnil.isIsoToCoord_trans (Zpd.Dim7Gen.isIsoToCoord_ofBasis b) hi
  · intro j hj
    exact huniq j (isIso_alg7Gen_of_isIsoToCoord_ofBasis b hj)

/-- Combined unconditional arbitrary-based-algebra `thm:main` and
`thm:kernels`, in the intrinsic formulation. -/
theorem thm_main_kernels_intrinsic_unconditional
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hA : ZpdDim7GenKernelNF.InDecompClassOf K A)
    (D : ZpdDim7GenKernelNF.DecompOf K A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    (Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 41 ∨
        Zpd.Dim7Gen.mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 40) ∧
      ZpdDim7KernelNF.IsKernelNormalForm (K := K)
        (ZpdDim7GenKernelNF.kernelSubOf K A D bX bY) :=
  ZpdDim7GenKernelNF.thm_main_kernels_intrinsic_of_classification
    (fun G hG => isModel13Gen_unconditional G hG) b hA D bX bY

end ZpdGenNonnilR6Corrected
