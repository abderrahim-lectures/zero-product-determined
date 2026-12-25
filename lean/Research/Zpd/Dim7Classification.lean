import Research.Zpd.Dim7NilFromA
import Research.Zpd.Dim7NonnilR34Integrated
import Research.Zpd.Dim7NonnilR2Dims
import Research.Zpd.Dim7NonnilR6Dims
import Research.Zpd.Dim7Assembly

/-!
# Assembly of the classification theorems and the main consequences

This module proves `thm:nilpotent` unconditionally from `Dim7NilFromA`.
For the non-nilpotent side it exposes the exact-one classification and the
disjunction of the eight models; only the `r = 6` Peirce branch is left as an
explicit hypothesis in `Dim7NonnilR34Integrated`.
-/

set_option linter.unusedVariables false

open Zpd.Dim7
open ZpdNonnilFinal

namespace ZpdDim7Classification

variable {K : Type*} [Field K]

/-- Unconditional `thm:nilpotent`: every nilpotent algebra in the decomposition
class is isomorphic to one of the five explicit nilpotent models. -/
theorem thm_nilpotent (A : Alg7 K) (hnil : IsNilpotentAlg A)
    (hA : InDecompClass A) :
    IsIso A (Nall (K := K)) ∨ IsIso A (Nmn (K := K)) ∨
      IsIso A (Nml (K := K)) ∨ IsIso A (Nnl (K := K)) ∨
      IsIso A (Ndist (K := K)) := by
  have hA2 : Module.finrank K (A2 A) = 5 := hA.1
  have hL4 := ZpdNonnil.inDecompClass_finrank_AnnL hA
  have hR4 := ZpdNonnil.inDecompClass_finrank_AnnR hA
  have hL : Module.finrank K (AnnL A) = 4 :=
    le_antisymm (ZpdNilClass.finrank_AnnL_le_four A hnil hA2) hL4
  have hR : Module.finrank K (AnnR A) = 4 :=
    le_antisymm (ZpdNilClass.finrank_AnnR_le_four A hnil hA2) hR4
  exact ZpdNilFromA.isIso_disjunction_of_nilpotent A hnil hA2 hL hR

/-- The eight-way disjunction form of `thm:nonnilpotent`, conditional only on
the `r = 6` Peirce branch. -/
theorem thm_nonnilpotent_disjunction_of_R6
    (hR6 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
      IsIso A (nonnilModel8 (K := K) 7))
    (A : Alg7 K) (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    IsIso A (R2 (K := K)) ∨ IsIso A (R3a (K := K)) ∨
      IsIso A (R3b (K := K)) ∨ IsIso A (R3c (K := K)) ∨
      IsIso A (R3d (K := K)) ∨ IsIso A (R4i (K := K)) ∨
      IsIso A (R4p (K := K)) ∨ IsIso A (R6 (K := K)) := by
  have hex := nonNilpotent_classification_of_R6 hR6 A hnon hA
  obtain ⟨i, hi, _⟩ := hex
  fin_cases i
  · left
    simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nonnilModel8_zero] using hi
  · right; left
    simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nonnilModel8_one] using hi
  · right; right; left
    simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nonnilModel8_two] using hi
  · right; right; right; left
    simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nonnilModel8_three] using hi
  · right; right; right; right; left
    simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nonnilModel8_four] using hi
  · right; right; right; right; right; left
    simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nonnilModel8_five] using hi
  · right; right; right; right; right; right; left
    simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nonnilModel8_six] using hi
  · right; right; right; right; right; right; right
    simpa only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nonnilModel8_seven] using hi

/-- The full `IsModel13` classification disjunction, conditional only on the
`r = 6` Peirce branch. -/
theorem isModel13_of_inDecompClass
    (hR6 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
      IsIso A (nonnilModel8 (K := K) 7))
    (A : Alg7 K) (hA : InDecompClass A) : ZpdDim7Assembly.IsModel13 (K := K) A := by
  by_cases hnil : IsNilpotentAlg A
  · rcases thm_nilpotent A hnil hA with h | h | h | h | h <;>
      repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · have hnon : IsNonNilpotentAlg A := hnil
    rcases thm_nonnilpotent_disjunction_of_R6 hR6 A hnon hA with
      h | h | h | h | h | h | h | h <;>
      repeat (first | exact Or.inl h | exact h | apply Or.inr)

/-- `thm:main` conditional only on the `r = 6` Peirce branch. -/
theorem thm_main_of_R6
    (hR6 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
      IsIso A (nonnilModel8 (K := K) 7))
    {A : Alg7 K} (hA : InDecompClass A) :
    ((IsIso A (R2 (K := K)) → mAlg A = 41) ∧
      (IsIso A (R3b (K := K)) → mAlg A = 41) ∧
      (IsIso A (R3c (K := K)) → mAlg A = 41) ∧
      (IsIso A (R3d (K := K)) → mAlg A = 41) ∧
      (IsIso A (Nall (K := K)) → mAlg A = 41) ∧
      (IsIso A (Nmn (K := K)) → mAlg A = 41) ∧
      (IsIso A (Nml (K := K)) → mAlg A = 41) ∧
      (IsIso A (Nnl (K := K)) → mAlg A = 41) ∧
      (IsIso A (Ndist (K := K)) → mAlg A = 41) ∧
      (IsIso A (R3a (K := K)) → mAlg A = 40) ∧
      (IsIso A (R4i (K := K)) → mAlg A = 40) ∧
      (IsIso A (R4p (K := K)) → mAlg A = 40) ∧
      (IsIso A (R6 (K := K)) → mAlg A = 40)) ∧
      (mAlg A = 41 ∨ mAlg A = 40) :=
  ZpdDim7Assembly.thm_main_of_classification
    (isModel13_of_inDecompClass hR6) hA

/-- `thm:kernels` conditional only on the `r = 6` Peirce branch. -/
theorem thm_kernels_of_R6
    (hR6 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
      IsIso A (nonnilModel8 (K := K) 7))
    {A : Alg7 K} (hA : InDecompClass A)
    (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7KernelNF.IsKernelNormalForm (K := K)
      (Zpd.Dim7.Indep.kernelSub A D bX bY) :=
  ZpdDim7Assembly.thm_kernels_of_classification
    (isModel13_of_inDecompClass hR6) hA D bX bY


/-- Unconditional nilpotent branch of `thm:kernels`: every nilpotent algebra in
the decomposition class has kernel slice left-right equivalent to `K_C`,
for every decomposition and every basis choice. -/
theorem thm_kernels_nilpotent (A : Alg7 K) (hnil : IsNilpotentAlg A)
    (hA : InDecompClass A)
    (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7.LeftRightEquiv (K := K) (ZpdDim7.KC (K := K))
      (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  rcases thm_nilpotent A hnil hA with h | h | h | h | h
  · exact ZpdDim7KernelNF.kernelSub_Nall_of_iso h D bX bY
  · exact ZpdDim7KernelNF.kernelSub_Nmn_of_iso h D bX bY
  · exact ZpdDim7KernelNF.kernelSub_Nml_of_iso h D bX bY
  · exact ZpdDim7KernelNF.kernelSub_Nnl_of_iso h D bX bY
  · exact ZpdDim7KernelNF.kernelSub_Ndist_of_iso h D bX bY


/-- Unconditional nilpotent branch of `thm:main`: every nilpotent algebra in the
decomposition class has `m(A) = 41`. -/
theorem thm_main_nilpotent (A : Alg7 K) (hnil : IsNilpotentAlg A)
    (hA : InDecompClass A) : mAlg A = 41 := by
  rcases thm_nilpotent A hnil hA with h | h | h | h | h
  · exact ZpdDim7ModelMain.mAlg_eq_41_of_iso_Nall h
  · exact ZpdDim7ModelMain.mAlg_eq_41_of_iso_Nmn h
  · exact ZpdDim7ModelMain.mAlg_eq_41_of_iso_Nml h
  · exact ZpdDim7ModelMain.mAlg_eq_41_of_iso_Nnl h
  · exact ZpdDim7ModelMain.mAlg_eq_41_of_iso_Ndist h

end ZpdDim7Classification
