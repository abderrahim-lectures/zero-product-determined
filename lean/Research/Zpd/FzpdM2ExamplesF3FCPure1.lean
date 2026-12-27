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

lemma pureLater_60 : pureLaterCheck ⟨60, by norm_num [N]⟩ ⟨216, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_60 (i : Fin N) (hji : ⟨60, by norm_num [N]⟩ < i) :
    psi ⟨60, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_60
  have hval : evalTerms (psiTerms ⟨60, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨216, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨60, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_61 : pureLaterCheck ⟨61, by norm_num [N]⟩ ⟨225, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_61 (i : Fin N) (hji : ⟨61, by norm_num [N]⟩ < i) :
    psi ⟨61, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_61
  have hval : evalTerms (psiTerms ⟨61, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨225, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨61, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_62 : pureLaterCheck ⟨62, by norm_num [N]⟩ ⟨228, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_62 (i : Fin N) (hji : ⟨62, by norm_num [N]⟩ < i) :
    psi ⟨62, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_62
  have hval : evalTerms (psiTerms ⟨62, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨228, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨62, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_63 : pureLaterCheck ⟨63, by norm_num [N]⟩ ⟨3, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_63 (i : Fin N) (hji : ⟨63, by norm_num [N]⟩ < i) :
    psi ⟨63, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_63
  have hval : evalTerms (psiTerms ⟨63, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨3, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨63, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_64 : pureLaterCheck ⟨64, by norm_num [N]⟩ ⟨2, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_64 (i : Fin N) (hji : ⟨64, by norm_num [N]⟩ < i) :
    psi ⟨64, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_64
  have hval : evalTerms (psiTerms ⟨64, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨2, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨64, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_65 : pureLaterCheck ⟨65, by norm_num [N]⟩ ⟨1, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_65 (i : Fin N) (hji : ⟨65, by norm_num [N]⟩ < i) :
    psi ⟨65, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_65
  have hval : evalTerms (psiTerms ⟨65, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨1, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨65, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_66 : pureLaterCheck ⟨66, by norm_num [N]⟩ ⟨0, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_66 (i : Fin N) (hji : ⟨66, by norm_num [N]⟩ < i) :
    psi ⟨66, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_66
  have hval : evalTerms (psiTerms ⟨66, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨0, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨66, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_67 : pureLaterCheck ⟨67, by norm_num [N]⟩ ⟨7, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_67 (i : Fin N) (hji : ⟨67, by norm_num [N]⟩ < i) :
    psi ⟨67, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_67
  have hval : evalTerms (psiTerms ⟨67, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨7, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨67, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_68 : pureLaterCheck ⟨68, by norm_num [N]⟩ ⟨6, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_68 (i : Fin N) (hji : ⟨68, by norm_num [N]⟩ < i) :
    psi ⟨68, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_68
  have hval : evalTerms (psiTerms ⟨68, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨6, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨68, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_69 : pureLaterCheck ⟨69, by norm_num [N]⟩ ⟨5, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_69 (i : Fin N) (hji : ⟨69, by norm_num [N]⟩ < i) :
    psi ⟨69, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_69
  have hval : evalTerms (psiTerms ⟨69, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨5, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨69, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_70 : pureLaterCheck ⟨70, by norm_num [N]⟩ ⟨4, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_70 (i : Fin N) (hji : ⟨70, by norm_num [N]⟩ < i) :
    psi ⟨70, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_70
  have hval : evalTerms (psiTerms ⟨70, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨4, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨70, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_71 : pureLaterCheck ⟨71, by norm_num [N]⟩ ⟨11, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_71 (i : Fin N) (hji : ⟨71, by norm_num [N]⟩ < i) :
    psi ⟨71, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_71
  have hval : evalTerms (psiTerms ⟨71, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨11, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨71, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_72 : pureLaterCheck ⟨72, by norm_num [N]⟩ ⟨10, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_72 (i : Fin N) (hji : ⟨72, by norm_num [N]⟩ < i) :
    psi ⟨72, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_72
  have hval : evalTerms (psiTerms ⟨72, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨10, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨72, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_73 : pureLaterCheck ⟨73, by norm_num [N]⟩ ⟨9, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_73 (i : Fin N) (hji : ⟨73, by norm_num [N]⟩ < i) :
    psi ⟨73, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_73
  have hval : evalTerms (psiTerms ⟨73, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨9, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨73, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_74 : pureLaterCheck ⟨74, by norm_num [N]⟩ ⟨8, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_74 (i : Fin N) (hji : ⟨74, by norm_num [N]⟩ < i) :
    psi ⟨74, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_74
  have hval : evalTerms (psiTerms ⟨74, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨8, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨74, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_75 : pureLaterCheck ⟨75, by norm_num [N]⟩ ⟨15, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_75 (i : Fin N) (hji : ⟨75, by norm_num [N]⟩ < i) :
    psi ⟨75, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_75
  have hval : evalTerms (psiTerms ⟨75, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨15, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨75, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_76 : pureLaterCheck ⟨76, by norm_num [N]⟩ ⟨14, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_76 (i : Fin N) (hji : ⟨76, by norm_num [N]⟩ < i) :
    psi ⟨76, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_76
  have hval : evalTerms (psiTerms ⟨76, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨14, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨76, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_77 : pureLaterCheck ⟨77, by norm_num [N]⟩ ⟨13, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_77 (i : Fin N) (hji : ⟨77, by norm_num [N]⟩ < i) :
    psi ⟨77, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_77
  have hval : evalTerms (psiTerms ⟨77, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨13, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨77, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_78 : pureLaterCheck ⟨78, by norm_num [N]⟩ ⟨12, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_78 (i : Fin N) (hji : ⟨78, by norm_num [N]⟩ < i) :
    psi ⟨78, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_78
  have hval : evalTerms (psiTerms ⟨78, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨12, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨78, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_79 : pureLaterCheck ⟨79, by norm_num [N]⟩ ⟨19, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_79 (i : Fin N) (hji : ⟨79, by norm_num [N]⟩ < i) :
    psi ⟨79, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_79
  have hval : evalTerms (psiTerms ⟨79, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨19, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨79, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_80 : pureLaterCheck ⟨80, by norm_num [N]⟩ ⟨17, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_80 (i : Fin N) (hji : ⟨80, by norm_num [N]⟩ < i) :
    psi ⟨80, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_80
  have hval : evalTerms (psiTerms ⟨80, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨17, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨80, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_81 : pureLaterCheck ⟨81, by norm_num [N]⟩ ⟨16, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_81 (i : Fin N) (hji : ⟨81, by norm_num [N]⟩ < i) :
    psi ⟨81, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_81
  have hval : evalTerms (psiTerms ⟨81, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨16, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨81, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_82 : pureLaterCheck ⟨82, by norm_num [N]⟩ ⟨23, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_82 (i : Fin N) (hji : ⟨82, by norm_num [N]⟩ < i) :
    psi ⟨82, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_82
  have hval : evalTerms (psiTerms ⟨82, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨23, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨82, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_83 : pureLaterCheck ⟨83, by norm_num [N]⟩ ⟨21, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_83 (i : Fin N) (hji : ⟨83, by norm_num [N]⟩ < i) :
    psi ⟨83, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_83
  have hval : evalTerms (psiTerms ⟨83, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨21, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨83, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_84 : pureLaterCheck ⟨84, by norm_num [N]⟩ ⟨20, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_84 (i : Fin N) (hji : ⟨84, by norm_num [N]⟩ < i) :
    psi ⟨84, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_84
  have hval : evalTerms (psiTerms ⟨84, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨20, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨84, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_85 : pureLaterCheck ⟨85, by norm_num [N]⟩ ⟨26, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_85 (i : Fin N) (hji : ⟨85, by norm_num [N]⟩ < i) :
    psi ⟨85, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_85
  have hval : evalTerms (psiTerms ⟨85, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨26, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨85, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_86 : pureLaterCheck ⟨86, by norm_num [N]⟩ ⟨31, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_86 (i : Fin N) (hji : ⟨86, by norm_num [N]⟩ < i) :
    psi ⟨86, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_86
  have hval : evalTerms (psiTerms ⟨86, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨31, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨86, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_87 : pureLaterCheck ⟨87, by norm_num [N]⟩ ⟨29, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_87 (i : Fin N) (hji : ⟨87, by norm_num [N]⟩ < i) :
    psi ⟨87, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_87
  have hval : evalTerms (psiTerms ⟨87, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨29, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨87, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_88 : pureLaterCheck ⟨88, by norm_num [N]⟩ ⟨28, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_88 (i : Fin N) (hji : ⟨88, by norm_num [N]⟩ < i) :
    psi ⟨88, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_88
  have hval : evalTerms (psiTerms ⟨88, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨28, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨88, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_89 : pureLaterCheck ⟨89, by norm_num [N]⟩ ⟨35, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_89 (i : Fin N) (hji : ⟨89, by norm_num [N]⟩ < i) :
    psi ⟨89, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_89
  have hval : evalTerms (psiTerms ⟨89, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨35, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨89, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_90 : pureLaterCheck ⟨90, by norm_num [N]⟩ ⟨34, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_90 (i : Fin N) (hji : ⟨90, by norm_num [N]⟩ < i) :
    psi ⟨90, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_90
  have hval : evalTerms (psiTerms ⟨90, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨34, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨90, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_91 : pureLaterCheck ⟨91, by norm_num [N]⟩ ⟨32, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_91 (i : Fin N) (hji : ⟨91, by norm_num [N]⟩ < i) :
    psi ⟨91, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_91
  have hval : evalTerms (psiTerms ⟨91, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨32, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨91, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

end Zpd.FzpdM2.ExamplesF3.FC
