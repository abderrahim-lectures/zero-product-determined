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

lemma pureLater_156 : pureLaterCheck ⟨156, by norm_num [N]⟩ ⟨124, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_156 (i : Fin N) (hji : ⟨156, by norm_num [N]⟩ < i) :
    psi ⟨156, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_156
  have hval : evalTerms (psiTerms ⟨156, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨124, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨156, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_157 : pureLaterCheck ⟨157, by norm_num [N]⟩ ⟨131, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_157 (i : Fin N) (hji : ⟨157, by norm_num [N]⟩ < i) :
    psi ⟨157, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_157
  have hval : evalTerms (psiTerms ⟨157, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨131, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨157, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_158 : pureLaterCheck ⟨158, by norm_num [N]⟩ ⟨130, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_158 (i : Fin N) (hji : ⟨158, by norm_num [N]⟩ < i) :
    psi ⟨158, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_158
  have hval : evalTerms (psiTerms ⟨158, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨130, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨158, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_159 : pureLaterCheck ⟨159, by norm_num [N]⟩ ⟨128, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_159 (i : Fin N) (hji : ⟨159, by norm_num [N]⟩ < i) :
    psi ⟨159, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_159
  have hval : evalTerms (psiTerms ⟨159, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨128, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨159, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_160 : pureLaterCheck ⟨160, by norm_num [N]⟩ ⟨133, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_160 (i : Fin N) (hji : ⟨160, by norm_num [N]⟩ < i) :
    psi ⟨160, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_160
  have hval : evalTerms (psiTerms ⟨160, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨133, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨160, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_161 : pureLaterCheck ⟨161, by norm_num [N]⟩ ⟨139, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_161 (i : Fin N) (hji : ⟨161, by norm_num [N]⟩ < i) :
    psi ⟨161, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_161
  have hval : evalTerms (psiTerms ⟨161, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨139, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨161, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_162 : pureLaterCheck ⟨162, by norm_num [N]⟩ ⟨138, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_162 (i : Fin N) (hji : ⟨162, by norm_num [N]⟩ < i) :
    psi ⟨162, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_162
  have hval : evalTerms (psiTerms ⟨162, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨138, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨162, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_163 : pureLaterCheck ⟨163, by norm_num [N]⟩ ⟨136, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_163 (i : Fin N) (hji : ⟨163, by norm_num [N]⟩ < i) :
    psi ⟨163, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_163
  have hval : evalTerms (psiTerms ⟨163, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨136, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨163, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_164 : pureLaterCheck ⟨164, by norm_num [N]⟩ ⟨143, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_164 (i : Fin N) (hji : ⟨164, by norm_num [N]⟩ < i) :
    psi ⟨164, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_164
  have hval : evalTerms (psiTerms ⟨164, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨143, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨164, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_165 : pureLaterCheck ⟨165, by norm_num [N]⟩ ⟨142, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_165 (i : Fin N) (hji : ⟨165, by norm_num [N]⟩ < i) :
    psi ⟨165, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_165
  have hval : evalTerms (psiTerms ⟨165, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨142, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨165, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_166 : pureLaterCheck ⟨166, by norm_num [N]⟩ ⟨140, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_166 (i : Fin N) (hji : ⟨166, by norm_num [N]⟩ < i) :
    psi ⟨166, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_166
  have hval : evalTerms (psiTerms ⟨166, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨140, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨166, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_167 : pureLaterCheck ⟨167, by norm_num [N]⟩ ⟨147, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_167 (i : Fin N) (hji : ⟨167, by norm_num [N]⟩ < i) :
    psi ⟨167, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_167
  have hval : evalTerms (psiTerms ⟨167, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨147, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨167, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_168 : pureLaterCheck ⟨168, by norm_num [N]⟩ ⟨144, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_168 (i : Fin N) (hji : ⟨168, by norm_num [N]⟩ < i) :
    psi ⟨168, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_168
  have hval : evalTerms (psiTerms ⟨168, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨144, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨168, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_169 : pureLaterCheck ⟨169, by norm_num [N]⟩ ⟨149, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_169 (i : Fin N) (hji : ⟨169, by norm_num [N]⟩ < i) :
    psi ⟨169, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_169
  have hval : evalTerms (psiTerms ⟨169, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨149, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨169, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_170 : pureLaterCheck ⟨170, by norm_num [N]⟩ ⟨154, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_170 (i : Fin N) (hji : ⟨170, by norm_num [N]⟩ < i) :
    psi ⟨170, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_170
  have hval : evalTerms (psiTerms ⟨170, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨154, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨170, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_171 : pureLaterCheck ⟨171, by norm_num [N]⟩ ⟨159, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_171 (i : Fin N) (hji : ⟨171, by norm_num [N]⟩ < i) :
    psi ⟨171, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_171
  have hval : evalTerms (psiTerms ⟨171, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨159, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨171, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_172 : pureLaterCheck ⟨172, by norm_num [N]⟩ ⟨156, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_172 (i : Fin N) (hji : ⟨172, by norm_num [N]⟩ < i) :
    psi ⟨172, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_172
  have hval : evalTerms (psiTerms ⟨172, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨156, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨172, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_173 : pureLaterCheck ⟨173, by norm_num [N]⟩ ⟨163, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_173 (i : Fin N) (hji : ⟨173, by norm_num [N]⟩ < i) :
    psi ⟨173, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_173
  have hval : evalTerms (psiTerms ⟨173, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨163, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨173, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_174 : pureLaterCheck ⟨174, by norm_num [N]⟩ ⟨162, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_174 (i : Fin N) (hji : ⟨174, by norm_num [N]⟩ < i) :
    psi ⟨174, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_174
  have hval : evalTerms (psiTerms ⟨174, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨162, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨174, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_175 : pureLaterCheck ⟨175, by norm_num [N]⟩ ⟨161, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_175 (i : Fin N) (hji : ⟨175, by norm_num [N]⟩ < i) :
    psi ⟨175, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_175
  have hval : evalTerms (psiTerms ⟨175, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨161, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨175, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_176 : pureLaterCheck ⟨176, by norm_num [N]⟩ ⟨160, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_176 (i : Fin N) (hji : ⟨176, by norm_num [N]⟩ < i) :
    psi ⟨176, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_176
  have hval : evalTerms (psiTerms ⟨176, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨160, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨176, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_177 : pureLaterCheck ⟨177, by norm_num [N]⟩ ⟨167, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_177 (i : Fin N) (hji : ⟨177, by norm_num [N]⟩ < i) :
    psi ⟨177, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_177
  have hval : evalTerms (psiTerms ⟨177, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨167, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨177, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_178 : pureLaterCheck ⟨178, by norm_num [N]⟩ ⟨166, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_178 (i : Fin N) (hji : ⟨178, by norm_num [N]⟩ < i) :
    psi ⟨178, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_178
  have hval : evalTerms (psiTerms ⟨178, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨166, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨178, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_179 : pureLaterCheck ⟨179, by norm_num [N]⟩ ⟨165, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_179 (i : Fin N) (hji : ⟨179, by norm_num [N]⟩ < i) :
    psi ⟨179, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_179
  have hval : evalTerms (psiTerms ⟨179, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨165, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨179, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_180 : pureLaterCheck ⟨180, by norm_num [N]⟩ ⟨164, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_180 (i : Fin N) (hji : ⟨180, by norm_num [N]⟩ < i) :
    psi ⟨180, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_180
  have hval : evalTerms (psiTerms ⟨180, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨164, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨180, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_181 : pureLaterCheck ⟨181, by norm_num [N]⟩ ⟨171, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_181 (i : Fin N) (hji : ⟨181, by norm_num [N]⟩ < i) :
    psi ⟨181, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_181
  have hval : evalTerms (psiTerms ⟨181, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨171, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨181, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_182 : pureLaterCheck ⟨182, by norm_num [N]⟩ ⟨170, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_182 (i : Fin N) (hji : ⟨182, by norm_num [N]⟩ < i) :
    psi ⟨182, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_182
  have hval : evalTerms (psiTerms ⟨182, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨170, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨182, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_183 : pureLaterCheck ⟨183, by norm_num [N]⟩ ⟨169, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_183 (i : Fin N) (hji : ⟨183, by norm_num [N]⟩ < i) :
    psi ⟨183, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_183
  have hval : evalTerms (psiTerms ⟨183, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨169, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨183, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_184 : pureLaterCheck ⟨184, by norm_num [N]⟩ ⟨168, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_184 (i : Fin N) (hji : ⟨184, by norm_num [N]⟩ < i) :
    psi ⟨184, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_184
  have hval : evalTerms (psiTerms ⟨184, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨168, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨184, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_185 : pureLaterCheck ⟨185, by norm_num [N]⟩ ⟨175, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_185 (i : Fin N) (hji : ⟨185, by norm_num [N]⟩ < i) :
    psi ⟨185, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_185
  have hval : evalTerms (psiTerms ⟨185, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨175, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨185, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_186 : pureLaterCheck ⟨186, by norm_num [N]⟩ ⟨174, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_186 (i : Fin N) (hji : ⟨186, by norm_num [N]⟩ < i) :
    psi ⟨186, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_186
  have hval : evalTerms (psiTerms ⟨186, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨174, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨186, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_187 : pureLaterCheck ⟨187, by norm_num [N]⟩ ⟨173, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_187 (i : Fin N) (hji : ⟨187, by norm_num [N]⟩ < i) :
    psi ⟨187, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_187
  have hval : evalTerms (psiTerms ⟨187, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨173, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨187, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

end Zpd.FzpdM2.ExamplesF3.FC
