import Research.Zpd.Dim7Alg
import Research.Zpd.Dim7ModelMain
import Research.Zpd.Dim7KernelNF

/-!
# Assembly of Theorems `thm:main` and `thm:kernels` from the classification

This module packages the reduction of the arbitrary-algebra statements of
`thm:main` and `thm:kernels` to the classification disjunction
`IsModel13`: every algebra in the decomposition class is isomorphic to one
of the thirteen explicit `Alg7` models.

The model values (`ZpdDim7ModelMain.mAlg_models`) and the left-right
normal-form table (`ZpdDim7KernelNF.thm_kernels_table_of_iso`) are proved
unconditionally; the theorems below make the exact dependence on the
classification explicit and avoid re-stating any proof.
-/

open Zpd.Dim7
open ZpdDim7ModelMain
open ZpdDim7KernelNF

namespace ZpdDim7Assembly

variable {K : Type*} [Field K]

/-- The classification disjunction for the decomposition class: every
seven-dimensional associative algebra with `dim A² = 5` in the decomposition
class is isomorphic to one of the thirteen explicit models. -/
def IsModel13 (A : Alg7 K) : Prop :=
  IsIso A (R2 (K := K)) ∨ IsIso A (R3a (K := K)) ∨
  IsIso A (R3b (K := K)) ∨ IsIso A (R3c (K := K)) ∨
  IsIso A (R3d (K := K)) ∨ IsIso A (R4i (K := K)) ∨
  IsIso A (R4p (K := K)) ∨ IsIso A (R6 (K := K)) ∨
  IsIso A (Nall (K := K)) ∨ IsIso A (Nmn (K := K)) ∨
  IsIso A (Nml (K := K)) ∨ IsIso A (Nnl (K := K)) ∨
  IsIso A (Ndist (K := K))

/-- Under the classification disjunction, `thm:main` holds for every
algebra in the decomposition class: the value is `41` on the nine classes
`R2, R3b, R3c, R3d, Nall, Nmn, Nml, Nnl, Ndist` and `40` on the four classes
`R3a, R4i, R4p, R6`. -/
theorem thm_main_of_classification
    (hclass : ∀ A : Alg7 K, InDecompClass A → IsModel13 (K := K) A)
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
      (mAlg A = 41 ∨ mAlg A = 40) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun h => mAlg_eq_41_of_iso_R2 h
  · exact fun h => mAlg_eq_41_of_iso_R3b h
  · exact fun h => mAlg_eq_41_of_iso_R3c h
  · exact fun h => mAlg_eq_41_of_iso_R3d h
  · exact fun h => mAlg_eq_41_of_iso_Nall h
  · exact fun h => mAlg_eq_41_of_iso_Nmn h
  · exact fun h => mAlg_eq_41_of_iso_Nml h
  · exact fun h => mAlg_eq_41_of_iso_Nnl h
  · exact fun h => mAlg_eq_41_of_iso_Ndist h
  · exact fun h => mAlg_eq_40_of_iso_R3a h
  · exact fun h => mAlg_eq_40_of_iso_R4i h
  · exact fun h => mAlg_eq_40_of_iso_R4p h
  · exact fun h => mAlg_eq_40_of_iso_R6 h
  · rcases hclass A hA with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl (mAlg_eq_41_of_iso_R2 h)
    · exact Or.inr (mAlg_eq_40_of_iso_R3a h)
    · exact Or.inl (mAlg_eq_41_of_iso_R3b h)
    · exact Or.inl (mAlg_eq_41_of_iso_R3c h)
    · exact Or.inl (mAlg_eq_41_of_iso_R3d h)
    · exact Or.inr (mAlg_eq_40_of_iso_R4i h)
    · exact Or.inr (mAlg_eq_40_of_iso_R4p h)
    · exact Or.inr (mAlg_eq_40_of_iso_R6 h)
    · exact Or.inl (mAlg_eq_41_of_iso_Nall h)
    · exact Or.inl (mAlg_eq_41_of_iso_Nmn h)
    · exact Or.inl (mAlg_eq_41_of_iso_Nml h)
    · exact Or.inl (mAlg_eq_41_of_iso_Nnl h)
    · exact Or.inl (mAlg_eq_41_of_iso_Ndist h)

/-- Under the classification disjunction, `thm:kernels` holds for every
algebra in the decomposition class: every kernel slice is left-right
equivalent to one of the five normal forms. -/
theorem thm_kernels_of_classification
    (hclass : ∀ A : Alg7 K, InDecompClass A → IsModel13 (K := K) A)
    {A : Alg7 K} (hA : InDecompClass A)
    (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    IsKernelNormalForm (K := K) (Zpd.Dim7.Indep.kernelSub A D bX bY) :=
  ZpdDim7KernelNF.thm_kernels_of_classification hclass hA D bX bY

end ZpdDim7Assembly
