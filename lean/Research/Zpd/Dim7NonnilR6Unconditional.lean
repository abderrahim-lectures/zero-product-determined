import Research.Zpd.Dim7NonnilR6Dichotomy
import Research.Zpd.Dim7NonnilR6CubeZero
import Research.Zpd.Dim7RadicalLift

/-!
# Unconditional corrected `r = 6` branch, `thm:nonnilpotent`, `thm:main`, `thm:kernels`

This module closes the only remaining input of `Dim7NonnilR6CubeZero`: the
tensor dichotomy of `Dim7NonnilR6Dichotomy` says that in the six-dimensional
corner either all triple products vanish (`C³ = 0`) or `C² C = C²`.  The
second alternative contradicts nilpotence of the corner, so a nilpotent corner
satisfies `C³ = 0`; then `isIso_R6_of_cubeZero` gives the `R6` model.  Feeding
this into the radical-lift idempotent theorem yields all unconditional
classification, main-value and kernel statements.
-/

open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZpdDim7CorrectedAssembly

variable {K : Type*} [Field K]

lemma cubeZero_of_C3Zero {A : Alg7 K} {e : ZpdNonnil.AlgCarrier A}
    (h : ZpdNonnilR6.C3Zero A e) : ZpdNonnilR6.CubeZero A e := by
  intro x y z
  exact h x x.2 y y.2 z z.2

lemma C3Zero_of_cubeZero {A : Alg7 K} {e : ZpdNonnil.AlgCarrier A}
    (h : ZpdNonnilR6.CubeZero A e) : ZpdNonnilR6.C3Zero A e := by
  intro a ha b hb c hc
  exact h ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩

/-- In the `r = 6` corner, nilpotence of the corner forces `C³ = 0`. -/
theorem r6CubeZeroStatement : R6CubeZeroStatement K := by
  intro A e he hne hA hr hnil
  obtain ⟨hS, hX, hY, hC2dim, hLC, hRC⟩ :=
    ZpdNonnil.dimC_eq_six_corner_dims A e he hne hA hr
  have hC2_ne_bot : ZpdPeirce.C2 (K := K) e ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hC2dim
    norm_num at hC2dim
  have hC_ne_bot : ZpdPeirce.C (K := K) e ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hr
    norm_num at hr
  rcases ZpdNonnilR6.r6_C3_zero_or_mulSpan_C2_C_eq A e he hne hA hr with hC3 | hC2C
  · exact (peirceCornerPow_two_eq_bot_iff_cubeZero e he).mpr
      (cubeZero_of_C3Zero hC3)
  · exfalso
    obtain ⟨m, hm⟩ :=
      ZpdDim7RadicalLift.exists_peirceCornerPow_eq_bot_of_isNilpotentPeirceCorner hnil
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
                ZpdPeirce.mulSpan_mono ih (le_refl _)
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

/-- Corrected nilpotent-corner `r = 6` statement, now unconditional. -/
theorem r6NilpotentCornerStatement : R6NilpotentCornerStatement K :=
  r6_nilpotentCorner_of_cubeZero r6CubeZeroStatement

/-- The direct `R6` isomorphism from a nilpotent Peirce corner. -/
theorem isIso_R6_of_nilpotentCorner (A : Alg7 K)
    (e : ZpdNonnil.AlgCarrier A) (he : e * e = e)
    (hne : e ≠ 0) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6)
    (hnil : ZpdDim7RadicalLift.IsNilpotentPeirceCorner (K := K) e he) :
    Zpd.Dim7.IsIso A (Zpd.Dim7.R6 (K := K)) :=
  r6NilpotentCornerStatement A e he hne hA hr hnil

/-- Unconditional non-nilpotent eight-way disjunction. -/
theorem thm_nonnilpotent_disjunction (A : Alg7 K)
    (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    Zpd.Dim7.IsIso A (Zpd.Dim7.R2 (K := K)) ∨
      Zpd.Dim7.IsIso A (Zpd.Dim7.R3a (K := K)) ∨
      Zpd.Dim7.IsIso A (Zpd.Dim7.R3b (K := K)) ∨
      Zpd.Dim7.IsIso A (Zpd.Dim7.R3c (K := K)) ∨
      Zpd.Dim7.IsIso A (Zpd.Dim7.R3d (K := K)) ∨
      Zpd.Dim7.IsIso A (Zpd.Dim7.R4i (K := K)) ∨
      Zpd.Dim7.IsIso A (Zpd.Dim7.R4p (K := K)) ∨
      Zpd.Dim7.IsIso A (Zpd.Dim7.R6 (K := K)) :=
  thm_nonnilpotent_disjunction_of_cubeZero r6CubeZeroStatement A hnon hA

/-- Unconditional exact-one non-nilpotent classification. -/
theorem nonNilpotent_classification (A : Alg7 K)
    (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    ∃! i : Fin 8, Zpd.Dim7.IsIso A (ZpdNonnilFinal.nonnilModel8 (K := K) i) :=
  nonNilpotent_classification_of_cubeZero r6CubeZeroStatement A hnon hA

/-- Unconditional thirteen-model classification. -/
theorem isModel13 (A : Alg7 K) (hA : InDecompClass A) :
    ZpdDim7Assembly.IsModel13 (K := K) A :=
  isModel13_of_cubeZero r6CubeZeroStatement A hA

/-- Unconditional `thm:main` value conclusion over natural-table `Alg7`. -/
theorem thm_main {A : Alg7 K} (hA : InDecompClass A) :
    Zpd.Dim7.mAlg A = 41 ∨ Zpd.Dim7.mAlg A = 40 :=
  thm_main_of_cubeZero r6CubeZeroStatement hA

/-- Unconditional `thm:kernels` normal forms for every decomposition and bases. -/
theorem thm_kernels {A : Alg7 K} (hA : InDecompClass A)
    (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7KernelNF.IsKernelNormalForm (K := K)
      (Zpd.Dim7.Indep.kernelSub A D bX bY) :=
  thm_kernels_of_cubeZero r6CubeZeroStatement hA D bX bY

end ZpdDim7CorrectedAssembly

namespace Zpd.PaperAffineRankDim7

open ZpdDim7CorrectedAssembly

variable {K : Type*} [Field K]

theorem paper_thm_nonnilpotent (A : Zpd.Dim7.Alg7 K)
    (hnon : Zpd.Dim7.IsNonNilpotentAlg A) (hA : Zpd.Dim7.InDecompClass A) :
    Zpd.Dim7.IsIso A (Zpd.Dim7.R2 (K := K)) ∨
      Zpd.Dim7.IsIso A (Zpd.Dim7.R3a (K := K)) ∨
      Zpd.Dim7.IsIso A (Zpd.Dim7.R3b (K := K)) ∨
      Zpd.Dim7.IsIso A (Zpd.Dim7.R3c (K := K)) ∨
      Zpd.Dim7.IsIso A (Zpd.Dim7.R3d (K := K)) ∨
      Zpd.Dim7.IsIso A (Zpd.Dim7.R4i (K := K)) ∨
      Zpd.Dim7.IsIso A (Zpd.Dim7.R4p (K := K)) ∨
      Zpd.Dim7.IsIso A (Zpd.Dim7.R6 (K := K)) :=
  thm_nonnilpotent_disjunction A hnon hA

theorem paper_thm_nonnilpotent_exact_one (A : Zpd.Dim7.Alg7 K)
    (hnon : Zpd.Dim7.IsNonNilpotentAlg A) (hA : Zpd.Dim7.InDecompClass A) :
    ∃! i : Fin 8, Zpd.Dim7.IsIso A (ZpdNonnilFinal.nonnilModel8 (K := K) i) :=
  nonNilpotent_classification A hnon hA

theorem paper_thm_main {A : Zpd.Dim7.Alg7 K} (hA : Zpd.Dim7.InDecompClass A) :
    Zpd.Dim7.mAlg A = 41 ∨ Zpd.Dim7.mAlg A = 40 :=
  thm_main hA

theorem paper_thm_kernels {A : Zpd.Dim7.Alg7 K} (hA : Zpd.Dim7.InDecompClass A)
    (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7KernelNF.IsKernelNormalForm (K := K)
      (Zpd.Dim7.Indep.kernelSub A D bX bY) :=
  thm_kernels hA D bX bY

end Zpd.PaperAffineRankDim7
