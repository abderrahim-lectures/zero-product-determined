import Research.Zpd.PaperNullstellensatzM2SeparatorBridge
import Research.Zpd.PaperNullstellensatzM2RunGap

/-!
# A full residual-geometry obstruction to a two-word common cover

This is an abstract word-pattern certificate, not a `PartitionProp` model and
not a counterexample to the source theorem. It shows that the two balanced
complement-block witnesses in the target-minimal-four geometry need not have a
common allowed isolating partition, even after imposing every residual
run-cover and odd-gap identity available at those witnesses.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TargetFourCommonCoverObstruction

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.SupportedParityPath

/-- The zero-scalar minimal four-set in the abstract label pattern. -/
def A : Finset (Fin 10) := {0, 1, 2, 3}

/-- The nonzero-scalar minimal four-set, meeting `A` in exactly one label. -/
def C : Finset (Fin 10) := {0, 4, 5, 6}

/-- The zero-scalar five-block in the complement of `A`. -/
def B : Finset (Fin 10) := {4, 5, 7, 8, 9}

/-- The nonzero-scalar five-block in the complement of `C`. -/
def D : Finset (Fin 10) := {1, 2, 7, 8, 9}

/-- A word in which `B` and its complement are the two parity covers. -/
def sigmaB : Equiv.Perm (Fin 10) where
  toFun := ![0, 5, 6, 4, 2, 7, 3, 8, 1, 9]
  invFun := ![0, 8, 4, 6, 3, 1, 2, 5, 7, 9]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

/-- A second word in which `D` and its complement are the two parity covers. -/
def sigmaD : Equiv.Perm (Fin 10) where
  toFun := ![6, 9, 4, 8, 0, 1, 3, 2, 5, 7]
  invFun := ![4, 5, 7, 6, 2, 8, 0, 9, 3, 1]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

lemma card_A : A.card = 4 := by
  unfold A
  exact of_decide_eq_true rfl

lemma card_B : B.card = 5 := by
  unfold B
  exact of_decide_eq_true rfl

lemma card_C : C.card = 4 := by
  unfold C
  exact of_decide_eq_true rfl

lemma card_D : D.card = 5 := by
  unfold D
  exact of_decide_eq_true rfl

lemma card_inter_A_C : (A ∩ C).card = 1 := by
  unfold A C
  exact of_decide_eq_true rfl

lemma B_subset_compl_A : B ⊆ Aᶜ := by
  unfold A B
  exact of_decide_eq_true rfl

lemma D_subset_compl_C : D ⊆ Cᶜ := by
  unfold C D
  exact of_decide_eq_true rfl

lemma inter_B_D : B ∩ D = (A ∪ C)ᶜ := by
  unfold A B C D
  exact of_decide_eq_true rfl

lemma card_inter_B_D : (B ∩ D).card = 3 := by
  rw [inter_B_D]
  unfold A C
  exact of_decide_eq_true rfl

/-- Explicit position-cover certificates avoid unfolding `SameBlock`. -/
lemma positionCover_sigmaB_B : PositionCover sigmaB B := by
  unfold PositionCover B sigmaB
  exact of_decide_eq_true rfl

lemma positionCover_sigmaB_compl_B : PositionCover sigmaB Bᶜ := by
  unfold PositionCover B sigmaB
  exact of_decide_eq_true rfl

lemma positionCover_sigmaD_D : PositionCover sigmaD D := by
  unfold PositionCover D sigmaD
  exact of_decide_eq_true rfl

lemma positionCover_sigmaD_compl_D : PositionCover sigmaD Dᶜ := by
  unfold PositionCover D sigmaD
  exact of_decide_eq_true rfl

lemma isolates_sigmaB_B : Isolates B sigmaB :=
  isolates_of_positionCover positionCover_sigmaB_B

lemma isolates_sigmaB_compl_B : Isolates Bᶜ sigmaB :=
  isolates_of_positionCover positionCover_sigmaB_compl_B

lemma isolates_sigmaD_D : Isolates D sigmaD :=
  isolates_of_positionCover positionCover_sigmaD_D

lemma isolates_sigmaD_compl_D : Isolates Dᶜ sigmaD :=
  isolates_of_positionCover positionCover_sigmaD_compl_D

/-- At the zero-scalar `B` witness, the nonzero residual forces these bounds. -/
lemma runCoverBound_sigmaB_C : runCoverBound sigmaB C = 7 := by
  unfold runCoverBound runCoverCost C sigmaB
  exact of_decide_eq_true rfl

lemma runCoverBound_sigmaB_D : runCoverBound sigmaB D = 7 := by
  unfold runCoverBound runCoverCost D sigmaB
  exact of_decide_eq_true rfl

/-- At the nonzero-scalar `D` witness, the zero residual forces these bounds. -/
lemma runCoverBound_sigmaD_A : runCoverBound sigmaD A = 7 := by
  unfold runCoverBound runCoverCost A sigmaD
  exact of_decide_eq_true rfl

lemma runCoverBound_sigmaD_B : runCoverBound sigmaD B = 7 := by
  unfold runCoverBound runCoverCost B sigmaD
  exact of_decide_eq_true rfl

lemma oddGapCount_sigmaB_C : oddGapCount C sigmaB = 0 := by
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount sigmaB C
  rw [runCoverBound_sigmaB_C, card_C] at hid
  have hfinal : oddGapCount C sigmaB = 0 := by omega
  exact hfinal

lemma oddGapCount_sigmaB_D : oddGapCount D sigmaB = 1 := by
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount sigmaB D
  rw [runCoverBound_sigmaB_D, card_D] at hid
  have hfinal : oddGapCount D sigmaB = 1 := by omega
  exact hfinal

lemma oddGapCount_sigmaD_A : oddGapCount A sigmaD = 0 := by
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount sigmaD A
  rw [runCoverBound_sigmaD_A, card_A] at hid
  have hfinal : oddGapCount A sigmaD = 0 := by omega
  exact hfinal

lemma oddGapCount_sigmaD_B : oddGapCount B sigmaD = 1 := by
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount sigmaD B
  rw [runCoverBound_sigmaD_B, card_B] at hid
  have hfinal : oddGapCount B sigmaD = 1 := by omega
  exact hfinal

/-- All 1,024 label subsets are checked. No allowed partition covers both paths. -/
def CommonCoverCertificate : Prop :=
  ∀ U : Finset (Fin 10), U.card < 7 →
    ¬ (PositionCover sigmaB U ∧ PositionCover sigmaD U)

set_option maxRecDepth 100000 in
lemma commonCoverCertificate : CommonCoverCertificate := by
  unfold CommonCoverCertificate PositionCover
  exact of_decide_eq_true rfl

/-- The complete abstract obstruction. It does not refute the target theorem. -/
theorem no_common_isolates_with_full_targetFour_residual_pattern :
    A.card = 4 ∧ B.card = 5 ∧ C.card = 4 ∧ D.card = 5 ∧
    (A ∩ C).card = 1 ∧ B ⊆ Aᶜ ∧ D ⊆ Cᶜ ∧
    B ∩ D = (A ∪ C)ᶜ ∧ (B ∩ D).card = 3 ∧
    Isolates B sigmaB ∧ Isolates Bᶜ sigmaB ∧
    Isolates D sigmaD ∧ Isolates Dᶜ sigmaD ∧
    runCoverBound sigmaB C = 7 ∧ oddGapCount C sigmaB = 0 ∧
    runCoverBound sigmaB D = 7 ∧ oddGapCount D sigmaB = 1 ∧
    runCoverBound sigmaD A = 7 ∧ oddGapCount A sigmaD = 0 ∧
    runCoverBound sigmaD B = 7 ∧ oddGapCount B sigmaD = 1 ∧
    ∀ U : Finset (Fin 10), U.card < 7 →
      ¬ (Isolates U sigmaB ∧ Isolates U sigmaD) := by
  refine ⟨card_A, card_B, card_C, card_D, card_inter_A_C,
    B_subset_compl_A, D_subset_compl_C, inter_B_D, card_inter_B_D,
    isolates_sigmaB_B, isolates_sigmaB_compl_B,
    isolates_sigmaD_D, isolates_sigmaD_compl_D,
    runCoverBound_sigmaB_C, oddGapCount_sigmaB_C,
    runCoverBound_sigmaB_D, oddGapCount_sigmaB_D,
    runCoverBound_sigmaD_A, oddGapCount_sigmaD_A,
    runCoverBound_sigmaD_B, oddGapCount_sigmaD_B, ?_⟩
  intro U hU hcommon
  apply commonCoverCertificate U hU
  exact ⟨(isolates_iff_positionCover (q := 5) (U := U) sigmaB).mp hcommon.1,
    (isolates_iff_positionCover (q := 5) (U := U) sigmaD).mp hcommon.2⟩

end Zpd.PaperM2.TargetFourCommonCoverObstruction
