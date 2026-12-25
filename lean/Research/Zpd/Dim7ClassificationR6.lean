import Research.Zpd.Dim7NonnilR34Integrated
import Research.Zpd.Dim7Classification

/-!
# Corrected `r = 6` branch assembly

The raw branch `dim C(e) = 6 -> IsIso A R6` is false for an arbitrary
non-zero idempotent (see `Dim7R6Counterexample.lean`).  This module accepts the
corrected branch hypothesis
`dim C(e) = 6 -> IsIso A R3a ∨ IsIso A R6`
and discharges the full non-nilpotent classification, `thm:main` and
`thm:kernels` once that hypothesis is proved.
-/

set_option linter.unusedVariables false

open Zpd.Dim7
open ZpdNonnilFinal

namespace ZpdDim7Classification

variable {K : Type*} [Field K]

/-- Corrected eight-way disjunction of the non-nilpotent classification,
conditional on the corrected `r = 6` branch (R3a or R6). -/
theorem thm_nonnilpotent_disjunction_of_R6_or_R3a
    (hR6 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
      IsIso A (R3a (K := K)) ∨ IsIso A (R6 (K := K)))
    (A : Alg7 K) (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    IsIso A (R2 (K := K)) ∨ IsIso A (R3a (K := K)) ∨
      IsIso A (R3b (K := K)) ∨ IsIso A (R3c (K := K)) ∨
      IsIso A (R3d (K := K)) ∨ IsIso A (R4i (K := K)) ∨
      IsIso A (R4p (K := K)) ∨ IsIso A (R6 (K := K)) := by
  obtain ⟨e, hne, he, hc⟩ :=
    ZpdNonnil.dimC_cases_nonNilpotent A hnon hA
  rcases hc with h2 | h3 | h4 | h6
  · exact Or.inl (ZpdNonnil.isIso_R2_of_finrank_C_two A e he hne hA h2)
  · rcases ZpdNonnil.r3_classification A e he hne hA h3 with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · rcases ZpdNonnil.r4_isIso_trichotomy A e he hne hA h4 with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inl h)
  · rcases hR6 A e hne he hA h6 with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-- Exact-one non-nilpotent classification conditional on the corrected
`r = 6` branch. -/
theorem nonNilpotent_classification_of_R6_or_R3a
    (hR6 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
      IsIso A (R3a (K := K)) ∨ IsIso A (R6 (K := K)))
    (A : Alg7 K) (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    ∃! i : Fin 8, IsIso A (nonnilModel8 (K := K) i) := by
  rcases thm_nonnilpotent_disjunction_of_R6_or_R3a hR6 A hnon hA with
    h | h | h | h | h | h | h | h
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 0)
      (by simpa only [nonnilModel8_zero] using h)
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 1)
      (by simpa only [nonnilModel8_one] using h)
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 2)
      (by simpa only [nonnilModel8_two] using h)
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 3)
      (by simpa only [nonnilModel8_three] using h)
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 4)
      (by simpa only [nonnilModel8_four] using h)
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 5)
      (by simpa only [nonnilModel8_five] using h)
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 6)
      (by simpa only [nonnilModel8_six] using h)
  · exact existsUnique_nonnilModel8_iso_of_iso (i := 7)
      (by simpa only [nonnilModel8_seven] using h)

/-- Full `IsModel13` classification conditional on the corrected `r = 6`
branch. -/
theorem isModel13_of_inDecompClass_R6_or_R3a
    (hR6 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
      IsIso A (R3a (K := K)) ∨ IsIso A (R6 (K := K)))
    (A : Alg7 K) (hA : InDecompClass A) :
    ZpdDim7Assembly.IsModel13 (K := K) A := by
  by_cases hnil : IsNilpotentAlg A
  · rcases thm_nilpotent A hnil hA with h | h | h | h | h <;>
      repeat (first | exact Or.inl h | exact h | apply Or.inr)
  · have hnon : IsNonNilpotentAlg A := hnil
    rcases thm_nonnilpotent_disjunction_of_R6_or_R3a hR6 A hnon hA with
      h | h | h | h | h | h | h | h <;>
      repeat (first | exact Or.inl h | exact h | apply Or.inr)

/-- `thm:main` conditional on the corrected `r = 6` branch. -/
theorem thm_main_of_R6_or_R3a
    (hR6 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
      IsIso A (R3a (K := K)) ∨ IsIso A (R6 (K := K)))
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
    (isModel13_of_inDecompClass_R6_or_R3a hR6) hA

/-- `thm:kernels` conditional on the corrected `r = 6` branch. -/
theorem thm_kernels_of_R6_or_R3a
    (hR6 : ∀ (A : Alg7 K) (e : ZpdNonnil.AlgCarrier A), e ≠ 0 → e * e = e →
      InDecompClass A →
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6 →
      IsIso A (R3a (K := K)) ∨ IsIso A (R6 (K := K)))
    {A : Alg7 K} (hA : InDecompClass A)
    (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7KernelNF.IsKernelNormalForm (K := K)
      (Zpd.Dim7.Indep.kernelSub A D bX bY) :=
  ZpdDim7Assembly.thm_kernels_of_classification
    (isModel13_of_inDecompClass_R6_or_R3a hR6) hA D bX bY

end ZpdDim7Classification
