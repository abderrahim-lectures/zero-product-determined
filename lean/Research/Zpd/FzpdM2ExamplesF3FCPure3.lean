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

lemma pureLater_124 : pureLaterCheck ⟨124, by norm_num [N]⟩ ⟨76, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_124 (i : Fin N) (hji : ⟨124, by norm_num [N]⟩ < i) :
    psi ⟨124, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_124
  have hval : evalTerms (psiTerms ⟨124, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨76, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨124, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_125 : pureLaterCheck ⟨125, by norm_num [N]⟩ ⟨83, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_125 (i : Fin N) (hji : ⟨125, by norm_num [N]⟩ < i) :
    psi ⟨125, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_125
  have hval : evalTerms (psiTerms ⟨125, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨83, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨125, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_126 : pureLaterCheck ⟨126, by norm_num [N]⟩ ⟨82, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_126 (i : Fin N) (hji : ⟨126, by norm_num [N]⟩ < i) :
    psi ⟨126, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_126
  have hval : evalTerms (psiTerms ⟨126, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨82, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨126, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_127 : pureLaterCheck ⟨127, by norm_num [N]⟩ ⟨81, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_127 (i : Fin N) (hji : ⟨127, by norm_num [N]⟩ < i) :
    psi ⟨127, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_127
  have hval : evalTerms (psiTerms ⟨127, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨81, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨127, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_128 : pureLaterCheck ⟨128, by norm_num [N]⟩ ⟨80, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_128 (i : Fin N) (hji : ⟨128, by norm_num [N]⟩ < i) :
    psi ⟨128, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_128
  have hval : evalTerms (psiTerms ⟨128, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨80, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨128, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_129 : pureLaterCheck ⟨129, by norm_num [N]⟩ ⟨87, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_129 (i : Fin N) (hji : ⟨129, by norm_num [N]⟩ < i) :
    psi ⟨129, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_129
  have hval : evalTerms (psiTerms ⟨129, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨87, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨129, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_130 : pureLaterCheck ⟨130, by norm_num [N]⟩ ⟨86, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_130 (i : Fin N) (hji : ⟨130, by norm_num [N]⟩ < i) :
    psi ⟨130, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_130
  have hval : evalTerms (psiTerms ⟨130, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨86, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨130, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_131 : pureLaterCheck ⟨131, by norm_num [N]⟩ ⟨85, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_131 (i : Fin N) (hji : ⟨131, by norm_num [N]⟩ < i) :
    psi ⟨131, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_131
  have hval : evalTerms (psiTerms ⟨131, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨85, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨131, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_132 : pureLaterCheck ⟨132, by norm_num [N]⟩ ⟨84, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_132 (i : Fin N) (hji : ⟨132, by norm_num [N]⟩ < i) :
    psi ⟨132, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_132
  have hval : evalTerms (psiTerms ⟨132, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨84, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨132, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_133 : pureLaterCheck ⟨133, by norm_num [N]⟩ ⟨91, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_133 (i : Fin N) (hji : ⟨133, by norm_num [N]⟩ < i) :
    psi ⟨133, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_133
  have hval : evalTerms (psiTerms ⟨133, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨91, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨133, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_134 : pureLaterCheck ⟨134, by norm_num [N]⟩ ⟨90, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_134 (i : Fin N) (hji : ⟨134, by norm_num [N]⟩ < i) :
    psi ⟨134, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_134
  have hval : evalTerms (psiTerms ⟨134, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨90, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨134, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_135 : pureLaterCheck ⟨135, by norm_num [N]⟩ ⟨89, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_135 (i : Fin N) (hji : ⟨135, by norm_num [N]⟩ < i) :
    psi ⟨135, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_135
  have hval : evalTerms (psiTerms ⟨135, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨89, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨135, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_136 : pureLaterCheck ⟨136, by norm_num [N]⟩ ⟨88, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_136 (i : Fin N) (hji : ⟨136, by norm_num [N]⟩ < i) :
    psi ⟨136, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_136
  have hval : evalTerms (psiTerms ⟨136, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨88, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨136, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_137 : pureLaterCheck ⟨137, by norm_num [N]⟩ ⟨95, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_137 (i : Fin N) (hji : ⟨137, by norm_num [N]⟩ < i) :
    psi ⟨137, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_137
  have hval : evalTerms (psiTerms ⟨137, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨95, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨137, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_138 : pureLaterCheck ⟨138, by norm_num [N]⟩ ⟨94, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_138 (i : Fin N) (hji : ⟨138, by norm_num [N]⟩ < i) :
    psi ⟨138, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_138
  have hval : evalTerms (psiTerms ⟨138, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨94, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨138, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_139 : pureLaterCheck ⟨139, by norm_num [N]⟩ ⟨93, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_139 (i : Fin N) (hji : ⟨139, by norm_num [N]⟩ < i) :
    psi ⟨139, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_139
  have hval : evalTerms (psiTerms ⟨139, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨93, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨139, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_140 : pureLaterCheck ⟨140, by norm_num [N]⟩ ⟨92, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_140 (i : Fin N) (hji : ⟨140, by norm_num [N]⟩ < i) :
    psi ⟨140, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_140
  have hval : evalTerms (psiTerms ⟨140, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨92, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨140, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_141 : pureLaterCheck ⟨141, by norm_num [N]⟩ ⟨99, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_141 (i : Fin N) (hji : ⟨141, by norm_num [N]⟩ < i) :
    psi ⟨141, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_141
  have hval : evalTerms (psiTerms ⟨141, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨99, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨141, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_142 : pureLaterCheck ⟨142, by norm_num [N]⟩ ⟨96, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_142 (i : Fin N) (hji : ⟨142, by norm_num [N]⟩ < i) :
    psi ⟨142, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_142
  have hval : evalTerms (psiTerms ⟨142, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨96, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨142, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_143 : pureLaterCheck ⟨143, by norm_num [N]⟩ ⟨101, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_143 (i : Fin N) (hji : ⟨143, by norm_num [N]⟩ < i) :
    psi ⟨143, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_143
  have hval : evalTerms (psiTerms ⟨143, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨101, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨143, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_144 : pureLaterCheck ⟨144, by norm_num [N]⟩ ⟨106, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_144 (i : Fin N) (hji : ⟨144, by norm_num [N]⟩ < i) :
    psi ⟨144, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_144
  have hval : evalTerms (psiTerms ⟨144, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨106, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨144, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_145 : pureLaterCheck ⟨145, by norm_num [N]⟩ ⟨111, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_145 (i : Fin N) (hji : ⟨145, by norm_num [N]⟩ < i) :
    psi ⟨145, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_145
  have hval : evalTerms (psiTerms ⟨145, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨111, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨145, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_146 : pureLaterCheck ⟨146, by norm_num [N]⟩ ⟨108, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_146 (i : Fin N) (hji : ⟨146, by norm_num [N]⟩ < i) :
    psi ⟨146, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_146
  have hval : evalTerms (psiTerms ⟨146, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨108, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨146, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_147 : pureLaterCheck ⟨147, by norm_num [N]⟩ ⟨115, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_147 (i : Fin N) (hji : ⟨147, by norm_num [N]⟩ < i) :
    psi ⟨147, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_147
  have hval : evalTerms (psiTerms ⟨147, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨115, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨147, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_148 : pureLaterCheck ⟨148, by norm_num [N]⟩ ⟨113, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_148 (i : Fin N) (hji : ⟨148, by norm_num [N]⟩ < i) :
    psi ⟨148, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_148
  have hval : evalTerms (psiTerms ⟨148, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨113, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨148, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_149 : pureLaterCheck ⟨149, by norm_num [N]⟩ ⟨112, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_149 (i : Fin N) (hji : ⟨149, by norm_num [N]⟩ < i) :
    psi ⟨149, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_149
  have hval : evalTerms (psiTerms ⟨149, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨112, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨149, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_150 : pureLaterCheck ⟨150, by norm_num [N]⟩ ⟨119, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_150 (i : Fin N) (hji : ⟨150, by norm_num [N]⟩ < i) :
    psi ⟨150, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_150
  have hval : evalTerms (psiTerms ⟨150, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨119, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨150, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_151 : pureLaterCheck ⟨151, by norm_num [N]⟩ ⟨117, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_151 (i : Fin N) (hji : ⟨151, by norm_num [N]⟩ < i) :
    psi ⟨151, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_151
  have hval : evalTerms (psiTerms ⟨151, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨117, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨151, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_152 : pureLaterCheck ⟨152, by norm_num [N]⟩ ⟨116, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_152 (i : Fin N) (hji : ⟨152, by norm_num [N]⟩ < i) :
    psi ⟨152, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_152
  have hval : evalTerms (psiTerms ⟨152, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨116, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨152, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_153 : pureLaterCheck ⟨153, by norm_num [N]⟩ ⟨122, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_153 (i : Fin N) (hji : ⟨153, by norm_num [N]⟩ < i) :
    psi ⟨153, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_153
  have hval : evalTerms (psiTerms ⟨153, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨122, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨153, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_154 : pureLaterCheck ⟨154, by norm_num [N]⟩ ⟨127, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_154 (i : Fin N) (hji : ⟨154, by norm_num [N]⟩ < i) :
    psi ⟨154, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_154
  have hval : evalTerms (psiTerms ⟨154, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨127, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨154, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_155 : pureLaterCheck ⟨155, by norm_num [N]⟩ ⟨125, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_155 (i : Fin N) (hji : ⟨155, by norm_num [N]⟩ < i) :
    psi ⟨155, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_155
  have hval : evalTerms (psiTerms ⟨155, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨125, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨155, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

end Zpd.FzpdM2.ExamplesF3.FC
