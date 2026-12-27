import Research.Zpd.FzpdM2ExamplesF3FCPureDef

/-!
# Pure-coordinate certificate for the fC example

This module checks one block of pure-coordinate zero certificates.
-/

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Zpd.FzpdM2.ExamplesF3.FC
open Zpd.FzpdM2.ExamplesF3
local notation "F3" => ZMod 3
local notation "α" => fCcoeff (ZMod 3)

lemma pureLater_28 : pureLaterCheck ⟨28, by norm_num [N]⟩ ⟨102, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_28 (i : Fin N) (hji : ⟨28, by norm_num [N]⟩ < i) :
    psi ⟨28, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_28
  have hval : evalTerms (psiTerms ⟨28, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨102, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨28, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_29 : pureLaterCheck ⟨29, by norm_num [N]⟩ ⟨150, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_29 (i : Fin N) (hji : ⟨29, by norm_num [N]⟩ < i) :
    psi ⟨29, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_29
  have hval : evalTerms (psiTerms ⟨29, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨150, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨29, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_30 : pureLaterCheck ⟨30, by norm_num [N]⟩ ⟨105, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_30 (i : Fin N) (hji : ⟨30, by norm_num [N]⟩ < i) :
    psi ⟨30, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_30
  have hval : evalTerms (psiTerms ⟨30, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨105, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨30, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_31 : pureLaterCheck ⟨31, by norm_num [N]⟩ ⟨22, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_31 (i : Fin N) (hji : ⟨31, by norm_num [N]⟩ < i) :
    psi ⟨31, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_31
  have hval : evalTerms (psiTerms ⟨31, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨22, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨31, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_32 : pureLaterCheck ⟨32, by norm_num [N]⟩ ⟨217, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_32 (i : Fin N) (hji : ⟨32, by norm_num [N]⟩ < i) :
    psi ⟨32, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_32
  have hval : evalTerms (psiTerms ⟨32, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨217, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨32, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_33 : pureLaterCheck ⟨33, by norm_num [N]⟩ ⟨38, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_33 (i : Fin N) (hji : ⟨33, by norm_num [N]⟩ < i) :
    psi ⟨33, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_33
  have hval : evalTerms (psiTerms ⟨33, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨38, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨33, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_34 : pureLaterCheck ⟨34, by norm_num [N]⟩ ⟨41, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_34 (i : Fin N) (hji : ⟨34, by norm_num [N]⟩ < i) :
    psi ⟨34, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_34
  have hval : evalTerms (psiTerms ⟨34, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨41, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨34, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_35 : pureLaterCheck ⟨35, by norm_num [N]⟩ ⟨18, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_35 (i : Fin N) (hji : ⟨35, by norm_num [N]⟩ < i) :
    psi ⟨35, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_35
  have hval : evalTerms (psiTerms ⟨35, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨18, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨35, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_36 : pureLaterCheck ⟨36, by norm_num [N]⟩ ⟨24, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_36 (i : Fin N) (hji : ⟨36, by norm_num [N]⟩ < i) :
    psi ⟨36, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_36
  have hval : evalTerms (psiTerms ⟨36, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨24, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨36, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_37 : pureLaterCheck ⟨37, by norm_num [N]⟩ ⟨33, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_37 (i : Fin N) (hji : ⟨37, by norm_num [N]⟩ < i) :
    psi ⟨37, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_37
  have hval : evalTerms (psiTerms ⟨37, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨33, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨37, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_38 : pureLaterCheck ⟨38, by norm_num [N]⟩ ⟨36, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_38 (i : Fin N) (hji : ⟨38, by norm_num [N]⟩ < i) :
    psi ⟨38, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_38
  have hval : evalTerms (psiTerms ⟨38, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨36, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨38, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_39 : pureLaterCheck ⟨39, by norm_num [N]⟩ ⟨70, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_39 (i : Fin N) (hji : ⟨39, by norm_num [N]⟩ < i) :
    psi ⟨39, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_39
  have hval : evalTerms (psiTerms ⟨39, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨70, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨39, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_40 : pureLaterCheck ⟨40, by norm_num [N]⟩ ⟨73, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_40 (i : Fin N) (hji : ⟨40, by norm_num [N]⟩ < i) :
    psi ⟨40, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_40
  have hval : evalTerms (psiTerms ⟨40, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨73, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨40, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_41 : pureLaterCheck ⟨41, by norm_num [N]⟩ ⟨66, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_41 (i : Fin N) (hji : ⟨41, by norm_num [N]⟩ < i) :
    psi ⟨41, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_41
  have hval : evalTerms (psiTerms ⟨41, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨66, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨41, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_42 : pureLaterCheck ⟨42, by norm_num [N]⟩ ⟨72, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_42 (i : Fin N) (hji : ⟨42, by norm_num [N]⟩ < i) :
    psi ⟨42, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_42
  have hval : evalTerms (psiTerms ⟨42, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨72, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨42, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_43 : pureLaterCheck ⟨43, by norm_num [N]⟩ ⟨98, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_43 (i : Fin N) (hji : ⟨43, by norm_num [N]⟩ < i) :
    psi ⟨43, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_43
  have hval : evalTerms (psiTerms ⟨43, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨98, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨43, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_44 : pureLaterCheck ⟨44, by norm_num [N]⟩ ⟨97, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_44 (i : Fin N) (hji : ⟨44, by norm_num [N]⟩ < i) :
    psi ⟨44, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_44
  have hval : evalTerms (psiTerms ⟨44, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨97, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨44, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_45 : pureLaterCheck ⟨45, by norm_num [N]⟩ ⟨100, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_45 (i : Fin N) (hji : ⟨45, by norm_num [N]⟩ < i) :
    psi ⟨45, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_45
  have hval : evalTerms (psiTerms ⟨45, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨100, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨45, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_46 : pureLaterCheck ⟨46, by norm_num [N]⟩ ⟨104, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_46 (i : Fin N) (hji : ⟨46, by norm_num [N]⟩ < i) :
    psi ⟨46, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_46
  have hval : evalTerms (psiTerms ⟨46, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨104, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨46, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_47 : pureLaterCheck ⟨47, by norm_num [N]⟩ ⟨114, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_47 (i : Fin N) (hji : ⟨47, by norm_num [N]⟩ < i) :
    psi ⟨47, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_47
  have hval : evalTerms (psiTerms ⟨47, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨114, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨47, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_48 : pureLaterCheck ⟨48, by norm_num [N]⟩ ⟨120, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_48 (i : Fin N) (hji : ⟨48, by norm_num [N]⟩ < i) :
    psi ⟨48, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_48
  have hval : evalTerms (psiTerms ⟨48, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨120, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨48, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_49 : pureLaterCheck ⟨49, by norm_num [N]⟩ ⟨134, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_49 (i : Fin N) (hji : ⟨49, by norm_num [N]⟩ < i) :
    psi ⟨49, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_49
  have hval : evalTerms (psiTerms ⟨49, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨134, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨49, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_50 : pureLaterCheck ⟨50, by norm_num [N]⟩ ⟨137, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_50 (i : Fin N) (hji : ⟨50, by norm_num [N]⟩ < i) :
    psi ⟨50, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_50
  have hval : evalTerms (psiTerms ⟨50, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨137, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨50, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_51 : pureLaterCheck ⟨51, by norm_num [N]⟩ ⟨129, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_51 (i : Fin N) (hji : ⟨51, by norm_num [N]⟩ < i) :
    psi ⟨51, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_51
  have hval : evalTerms (psiTerms ⟨51, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨129, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨51, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_52 : pureLaterCheck ⟨52, by norm_num [N]⟩ ⟨132, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_52 (i : Fin N) (hji : ⟨52, by norm_num [N]⟩ < i) :
    psi ⟨52, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_52
  have hval : evalTerms (psiTerms ⟨52, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨132, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨52, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_53 : pureLaterCheck ⟨53, by norm_num [N]⟩ ⟨146, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_53 (i : Fin N) (hji : ⟨53, by norm_num [N]⟩ < i) :
    psi ⟨53, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_53
  have hval : evalTerms (psiTerms ⟨53, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨146, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨53, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_54 : pureLaterCheck ⟨54, by norm_num [N]⟩ ⟨145, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_54 (i : Fin N) (hji : ⟨54, by norm_num [N]⟩ < i) :
    psi ⟨54, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_54
  have hval : evalTerms (psiTerms ⟨54, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨145, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨54, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_55 : pureLaterCheck ⟨55, by norm_num [N]⟩ ⟨148, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_55 (i : Fin N) (hji : ⟨55, by norm_num [N]⟩ < i) :
    psi ⟨55, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_55
  have hval : evalTerms (psiTerms ⟨55, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨148, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨55, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_56 : pureLaterCheck ⟨56, by norm_num [N]⟩ ⟨152, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_56 (i : Fin N) (hji : ⟨56, by norm_num [N]⟩ < i) :
    psi ⟨56, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_56
  have hval : evalTerms (psiTerms ⟨56, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨152, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨56, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_57 : pureLaterCheck ⟨57, by norm_num [N]⟩ ⟨177, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_57 (i : Fin N) (hji : ⟨57, by norm_num [N]⟩ < i) :
    psi ⟨57, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_57
  have hval : evalTerms (psiTerms ⟨57, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨177, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨57, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_58 : pureLaterCheck ⟨58, by norm_num [N]⟩ ⟨180, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_58 (i : Fin N) (hji : ⟨58, by norm_num [N]⟩ < i) :
    psi ⟨58, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_58
  have hval : evalTerms (psiTerms ⟨58, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨180, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨58, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_59 : pureLaterCheck ⟨59, by norm_num [N]⟩ ⟨210, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_59 (i : Fin N) (hji : ⟨59, by norm_num [N]⟩ < i) :
    psi ⟨59, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_59
  have hval : evalTerms (psiTerms ⟨59, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨210, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨59, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

end Zpd.FzpdM2.ExamplesF3.FC
