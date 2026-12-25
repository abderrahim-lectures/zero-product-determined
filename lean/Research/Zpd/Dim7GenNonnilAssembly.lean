import Research.Zpd.Dim7GenNonnilIdempotent
import Research.Zpd.Dim7NilGen
import Research.Zpd.Dim7GenKernelNF
import Research.Zpd.Dim7ModelSeparationR

/-!
# Generic non-nilpotent assembly over `Alg7Gen K`

This module combines the generic low-rank branches of `ZpdGenNonnil` with the
generic nilpotent classification `ZpdDim7ClassificationGen.thm_nilpotent`.
The corrected `r = 6` branch is kept as the single explicit hypothesis
`∀ A e, ... finrank C e = 6 → IsIso A mR3a ∨ IsIso A mR6`; every downstream
statement (exact-one classification, thirteen-model disjunction, `thm:main`,
`thm:kernels`) is derived from it without further assumptions.
-/

open Zpd.Dim7
open Zpd.Dim7Gen

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

/-- The generic corrected `r = 6` branch hypothesis. -/
def R6Branch (K : Type*) [Field K] : Prop :=
  ∀ (A : Alg7Gen K) (e : AlgCarrier A), e ≠ 0 → e * e = e →
    InDecompClass A → Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
    IsIso A (mR3a (K := K)) ∨ IsIso A (mR6 (K := K))

/-- Corrected eight-way non-nilpotent disjunction over `Alg7Gen K`. -/
theorem thm_nonnilpotent_disjunction_gen_of_R6_or_R3a
    (hR6 : R6Branch K)
    (A : Alg7Gen K) (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    IsIso A (mR2 (K := K)) ∨ IsIso A (mR3a (K := K)) ∨
      IsIso A (mR3b (K := K)) ∨ IsIso A (mR3c (K := K)) ∨
      IsIso A (mR3d (K := K)) ∨ IsIso A (mR4i (K := K)) ∨
      IsIso A (mR4p (K := K)) ∨ IsIso A (mR6 (K := K)) := by
  obtain ⟨e, hne, he, hc⟩ := dimC_cases_nonNilpotent_gen A hnon hA
  rcases hc with h2 | h3 | h4 | h6
  · exact Or.inl (isIso_mR2_of_finrank_C_two A e he hne hA h2)
  · rcases r3_classification_gen A e he hne hA h3 with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · rcases r4_isIso_trichotomy_gen A e he hne hA h4 with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inl h)
  · rcases hR6 A e hne he hA h6 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-- The eight generic non-nilpotent models in the paper's order. -/
def genModel8 : Fin 8 → Alg7Gen K
  | 0 => mR2 (K := K)
  | 1 => mR3a (K := K)
  | 2 => mR3b (K := K)
  | 3 => mR3c (K := K)
  | 4 => mR3d (K := K)
  | 5 => mR4i (K := K)
  | 6 => mR4p (K := K)
  | 7 => mR6 (K := K)

lemma genModel8_eq_ofAlg7 (i : Fin 8) :
    genModel8 (K := K) i =
      Alg7Gen.ofAlg7 (ZpdDim7ModelSep.model8 (K := K) i) := by
  fin_cases i <;> rfl

theorem genModel8_pairwise_not_isIso (i j : Fin 8) (hij : i ≠ j) :
    ¬ IsIso (genModel8 (K := K) i) (genModel8 (K := K) j) := by
  rw [genModel8_eq_ofAlg7, genModel8_eq_ofAlg7]
  intro h
  exact ZpdDim7ModelSep.model8_pairwise_not_isIso i j hij
    (Zpd.Dim7Gen.isIso_of_isIso_ofAlg7 h)

theorem existsUnique_genModel8_iso_of_exists {A : Alg7Gen K}
    (h : ∃ i : Fin 8, IsIso A (genModel8 (K := K) i)) :
    ∃! i : Fin 8, IsIso A (genModel8 (K := K) i) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  exact genModel8_pairwise_not_isIso i j (fun h => hji h.symm)
    (Zpd.Dim7Gen.isIso_trans (Zpd.Dim7Gen.isIso_symm hi) hj)

theorem existsUnique_genModel8_iso_of_disjunction {A : Alg7Gen K}
    (h : IsIso A (genModel8 (K := K) 0) ∨
      IsIso A (genModel8 (K := K) 1) ∨
      IsIso A (genModel8 (K := K) 2) ∨
      IsIso A (genModel8 (K := K) 3) ∨
      IsIso A (genModel8 (K := K) 4) ∨
      IsIso A (genModel8 (K := K) 5) ∨
      IsIso A (genModel8 (K := K) 6) ∨
      IsIso A (genModel8 (K := K) 7)) :
    ∃! i : Fin 8, IsIso A (genModel8 (K := K) i) := by
  rcases h with h | h | h | h | h | h | h | h
  · exact existsUnique_genModel8_iso_of_exists ⟨0, h⟩
  · exact existsUnique_genModel8_iso_of_exists ⟨1, h⟩
  · exact existsUnique_genModel8_iso_of_exists ⟨2, h⟩
  · exact existsUnique_genModel8_iso_of_exists ⟨3, h⟩
  · exact existsUnique_genModel8_iso_of_exists ⟨4, h⟩
  · exact existsUnique_genModel8_iso_of_exists ⟨5, h⟩
  · exact existsUnique_genModel8_iso_of_exists ⟨6, h⟩
  · exact existsUnique_genModel8_iso_of_exists ⟨7, h⟩

/-- Exact-one non-nilpotent classification over `Alg7Gen K`. -/
theorem nonNilpotent_classification_of_R6_or_R3a_gen
    (hR6 : R6Branch K)
    (A : Alg7Gen K) (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    ∃! i : Fin 8, IsIso A (genModel8 (K := K) i) :=
  existsUnique_genModel8_iso_of_disjunction
    (thm_nonnilpotent_disjunction_gen_of_R6_or_R3a hR6 A hnon hA)

/-- Thirteen-model classification over `Alg7Gen K`, conditional only on the
corrected generic `r = 6` branch. -/
theorem isModel13Gen_of_R6_or_R3a (hR6 : R6Branch K)
    (A : Alg7Gen K) (hA : InDecompClass A) : IsModel13Gen (K := K) A := by
  by_cases hnil : IsNilpotentAlg A
  · rcases ZpdDim7ClassificationGen.thm_nilpotent A hnil hA with
      h | h | h | h | h <;>
      repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · have hnon : IsNonNilpotentAlg A := hnil
    rcases thm_nonnilpotent_disjunction_gen_of_R6_or_R3a hR6 A hnon hA with
      h | h | h | h | h | h | h | h <;>
      repeat (first | exact Or.inl h | exact h | apply Or.inr)

/-- Conditional `thm:main` over `Alg7Gen K` from the corrected generic
`r = 6` branch. -/
theorem thm_mainGen_of_R6_or_R3a (hR6 : R6Branch K)
    {A : Alg7Gen K} (hA : InDecompClass A) :
    ((IsIso A (mR2 (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mR3b (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mR3c (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mR3d (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mNall (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mNmn (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mNml (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mNnl (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mNdist (K := K)) → mAlgGen A = 41) ∧
      (IsIso A (mR3a (K := K)) → mAlgGen A = 40) ∧
      (IsIso A (mR4i (K := K)) → mAlgGen A = 40) ∧
      (IsIso A (mR4p (K := K)) → mAlgGen A = 40) ∧
      (IsIso A (mR6 (K := K)) → mAlgGen A = 40)) ∧
      (mAlgGen A = 41 ∨ mAlgGen A = 40) :=
  Zpd.Dim7Gen.thm_mainGen_of_classification
    (fun G hG => isModel13Gen_of_R6_or_R3a hR6 G hG) hA

/-- Conditional arbitrary-based-algebra `thm:main` from the corrected generic
`r = 6` branch. -/
theorem thm_mainGen_ofBasis_of_R6_or_R3a (hR6 : R6Branch K)
    {A : Type*} [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 7) K A)
    (hA : InDecompClass (Zpd.Dim7Gen.ofBasis (K := K) b)) :
    mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 41 ∨
      mAlgGen (Zpd.Dim7Gen.ofBasis (K := K) b) = 40 :=
  Zpd.Dim7Gen.thm_mainGen_ofBasis_of_classification
    (fun G hG => isModel13Gen_of_R6_or_R3a hR6 G hG) b hA

/-- Conditional `thm:kernels` over `Alg7Gen K` from the corrected generic
`r = 6` branch. -/
theorem thm_kernelsGen_of_R6_or_R3a (hR6 : R6Branch K)
    {A : Alg7Gen K} (hA : InDecompClass A)
    (D : ZpdDim7GenKernelNF.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7KernelNF.IsKernelNormalForm (K := K)
      (ZpdDim7GenKernelNF.kernelSub A D bX bY) :=
  ZpdDim7GenKernelNF.thm_kernelsGen_of_classification
    (fun G hG => isModel13Gen_of_R6_or_R3a hR6 G hG) hA D bX bY

end ZpdGenNonnil
