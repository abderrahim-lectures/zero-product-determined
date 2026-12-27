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

lemma pureLater_92 : pureLaterCheck ⟨92, by norm_num [N]⟩ ⟨37, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_92 (i : Fin N) (hji : ⟨92, by norm_num [N]⟩ < i) :
    psi ⟨92, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_92
  have hval : evalTerms (psiTerms ⟨92, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨37, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨92, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_93 : pureLaterCheck ⟨93, by norm_num [N]⟩ ⟨43, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_93 (i : Fin N) (hji : ⟨93, by norm_num [N]⟩ < i) :
    psi ⟨93, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_93
  have hval : evalTerms (psiTerms ⟨93, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨43, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨93, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_94 : pureLaterCheck ⟨94, by norm_num [N]⟩ ⟨42, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_94 (i : Fin N) (hji : ⟨94, by norm_num [N]⟩ < i) :
    psi ⟨94, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_94
  have hval : evalTerms (psiTerms ⟨94, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨42, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨94, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_95 : pureLaterCheck ⟨95, by norm_num [N]⟩ ⟨40, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_95 (i : Fin N) (hji : ⟨95, by norm_num [N]⟩ < i) :
    psi ⟨95, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_95
  have hval : evalTerms (psiTerms ⟨95, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨40, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨95, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_96 : pureLaterCheck ⟨96, by norm_num [N]⟩ ⟨47, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_96 (i : Fin N) (hji : ⟨96, by norm_num [N]⟩ < i) :
    psi ⟨96, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_96
  have hval : evalTerms (psiTerms ⟨96, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨47, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨96, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_97 : pureLaterCheck ⟨97, by norm_num [N]⟩ ⟨46, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_97 (i : Fin N) (hji : ⟨97, by norm_num [N]⟩ < i) :
    psi ⟨97, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_97
  have hval : evalTerms (psiTerms ⟨97, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨46, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨97, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_98 : pureLaterCheck ⟨98, by norm_num [N]⟩ ⟨44, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_98 (i : Fin N) (hji : ⟨98, by norm_num [N]⟩ < i) :
    psi ⟨98, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_98
  have hval : evalTerms (psiTerms ⟨98, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨44, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨98, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_99 : pureLaterCheck ⟨99, by norm_num [N]⟩ ⟨51, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_99 (i : Fin N) (hji : ⟨99, by norm_num [N]⟩ < i) :
    psi ⟨99, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_99
  have hval : evalTerms (psiTerms ⟨99, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨51, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨99, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_100 : pureLaterCheck ⟨100, by norm_num [N]⟩ ⟨50, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_100 (i : Fin N) (hji : ⟨100, by norm_num [N]⟩ < i) :
    psi ⟨100, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_100
  have hval : evalTerms (psiTerms ⟨100, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨50, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨100, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_101 : pureLaterCheck ⟨101, by norm_num [N]⟩ ⟨49, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_101 (i : Fin N) (hji : ⟨101, by norm_num [N]⟩ < i) :
    psi ⟨101, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_101
  have hval : evalTerms (psiTerms ⟨101, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨49, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨101, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_102 : pureLaterCheck ⟨102, by norm_num [N]⟩ ⟨48, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_102 (i : Fin N) (hji : ⟨102, by norm_num [N]⟩ < i) :
    psi ⟨102, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_102
  have hval : evalTerms (psiTerms ⟨102, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨48, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨102, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_103 : pureLaterCheck ⟨103, by norm_num [N]⟩ ⟨55, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_103 (i : Fin N) (hji : ⟨103, by norm_num [N]⟩ < i) :
    psi ⟨103, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_103
  have hval : evalTerms (psiTerms ⟨103, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨55, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨103, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_104 : pureLaterCheck ⟨104, by norm_num [N]⟩ ⟨54, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_104 (i : Fin N) (hji : ⟨104, by norm_num [N]⟩ < i) :
    psi ⟨104, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_104
  have hval : evalTerms (psiTerms ⟨104, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨54, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨104, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_105 : pureLaterCheck ⟨105, by norm_num [N]⟩ ⟨53, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_105 (i : Fin N) (hji : ⟨105, by norm_num [N]⟩ < i) :
    psi ⟨105, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_105
  have hval : evalTerms (psiTerms ⟨105, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨53, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨105, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_106 : pureLaterCheck ⟨106, by norm_num [N]⟩ ⟨52, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_106 (i : Fin N) (hji : ⟨106, by norm_num [N]⟩ < i) :
    psi ⟨106, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_106
  have hval : evalTerms (psiTerms ⟨106, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨52, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨106, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_107 : pureLaterCheck ⟨107, by norm_num [N]⟩ ⟨59, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_107 (i : Fin N) (hji : ⟨107, by norm_num [N]⟩ < i) :
    psi ⟨107, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_107
  have hval : evalTerms (psiTerms ⟨107, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨59, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨107, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_108 : pureLaterCheck ⟨108, by norm_num [N]⟩ ⟨58, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_108 (i : Fin N) (hji : ⟨108, by norm_num [N]⟩ < i) :
    psi ⟨108, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_108
  have hval : evalTerms (psiTerms ⟨108, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨58, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨108, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_109 : pureLaterCheck ⟨109, by norm_num [N]⟩ ⟨57, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_109 (i : Fin N) (hji : ⟨109, by norm_num [N]⟩ < i) :
    psi ⟨109, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_109
  have hval : evalTerms (psiTerms ⟨109, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨57, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨109, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_110 : pureLaterCheck ⟨110, by norm_num [N]⟩ ⟨56, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_110 (i : Fin N) (hji : ⟨110, by norm_num [N]⟩ < i) :
    psi ⟨110, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_110
  have hval : evalTerms (psiTerms ⟨110, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨56, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨110, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_111 : pureLaterCheck ⟨111, by norm_num [N]⟩ ⟨63, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_111 (i : Fin N) (hji : ⟨111, by norm_num [N]⟩ < i) :
    psi ⟨111, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_111
  have hval : evalTerms (psiTerms ⟨111, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨63, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨111, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_112 : pureLaterCheck ⟨112, by norm_num [N]⟩ ⟨62, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_112 (i : Fin N) (hji : ⟨112, by norm_num [N]⟩ < i) :
    psi ⟨112, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_112
  have hval : evalTerms (psiTerms ⟨112, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨62, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨112, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_113 : pureLaterCheck ⟨113, by norm_num [N]⟩ ⟨61, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_113 (i : Fin N) (hji : ⟨113, by norm_num [N]⟩ < i) :
    psi ⟨113, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_113
  have hval : evalTerms (psiTerms ⟨113, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨61, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨113, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_114 : pureLaterCheck ⟨114, by norm_num [N]⟩ ⟨60, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_114 (i : Fin N) (hji : ⟨114, by norm_num [N]⟩ < i) :
    psi ⟨114, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_114
  have hval : evalTerms (psiTerms ⟨114, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨60, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨114, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_115 : pureLaterCheck ⟨115, by norm_num [N]⟩ ⟨67, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_115 (i : Fin N) (hji : ⟨115, by norm_num [N]⟩ < i) :
    psi ⟨115, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_115
  have hval : evalTerms (psiTerms ⟨115, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨67, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨115, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_116 : pureLaterCheck ⟨116, by norm_num [N]⟩ ⟨65, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_116 (i : Fin N) (hji : ⟨116, by norm_num [N]⟩ < i) :
    psi ⟨116, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_116
  have hval : evalTerms (psiTerms ⟨116, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨65, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨116, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_117 : pureLaterCheck ⟨117, by norm_num [N]⟩ ⟨64, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_117 (i : Fin N) (hji : ⟨117, by norm_num [N]⟩ < i) :
    psi ⟨117, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_117
  have hval : evalTerms (psiTerms ⟨117, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨64, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨117, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_118 : pureLaterCheck ⟨118, by norm_num [N]⟩ ⟨71, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_118 (i : Fin N) (hji : ⟨118, by norm_num [N]⟩ < i) :
    psi ⟨118, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_118
  have hval : evalTerms (psiTerms ⟨118, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨71, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨118, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_119 : pureLaterCheck ⟨119, by norm_num [N]⟩ ⟨69, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_119 (i : Fin N) (hji : ⟨119, by norm_num [N]⟩ < i) :
    psi ⟨119, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_119
  have hval : evalTerms (psiTerms ⟨119, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨69, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨119, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_120 : pureLaterCheck ⟨120, by norm_num [N]⟩ ⟨68, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_120 (i : Fin N) (hji : ⟨120, by norm_num [N]⟩ < i) :
    psi ⟨120, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_120
  have hval : evalTerms (psiTerms ⟨120, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨68, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨120, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_121 : pureLaterCheck ⟨121, by norm_num [N]⟩ ⟨74, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_121 (i : Fin N) (hji : ⟨121, by norm_num [N]⟩ < i) :
    psi ⟨121, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_121
  have hval : evalTerms (psiTerms ⟨121, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨74, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨121, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_122 : pureLaterCheck ⟨122, by norm_num [N]⟩ ⟨79, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_122 (i : Fin N) (hji : ⟨122, by norm_num [N]⟩ < i) :
    psi ⟨122, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_122
  have hval : evalTerms (psiTerms ⟨122, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨79, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨122, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_123 : pureLaterCheck ⟨123, by norm_num [N]⟩ ⟨77, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_123 (i : Fin N) (hji : ⟨123, by norm_num [N]⟩ < i) :
    psi ⟨123, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_123
  have hval : evalTerms (psiTerms ⟨123, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨77, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨123, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

end Zpd.FzpdM2.ExamplesF3.FC
