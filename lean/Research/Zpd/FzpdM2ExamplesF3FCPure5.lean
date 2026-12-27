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

lemma pureLater_188 : pureLaterCheck ⟨188, by norm_num [N]⟩ ⟨172, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_188 (i : Fin N) (hji : ⟨188, by norm_num [N]⟩ < i) :
    psi ⟨188, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_188
  have hval : evalTerms (psiTerms ⟨188, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨172, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨188, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_189 : pureLaterCheck ⟨189, by norm_num [N]⟩ ⟨179, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_189 (i : Fin N) (hji : ⟨189, by norm_num [N]⟩ < i) :
    psi ⟨189, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_189
  have hval : evalTerms (psiTerms ⟨189, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨179, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨189, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_190 : pureLaterCheck ⟨190, by norm_num [N]⟩ ⟨178, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_190 (i : Fin N) (hji : ⟨190, by norm_num [N]⟩ < i) :
    psi ⟨190, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_190
  have hval : evalTerms (psiTerms ⟨190, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨178, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨190, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_191 : pureLaterCheck ⟨191, by norm_num [N]⟩ ⟨176, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_191 (i : Fin N) (hji : ⟨191, by norm_num [N]⟩ < i) :
    psi ⟨191, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_191
  have hval : evalTerms (psiTerms ⟨191, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨176, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨191, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_192 : pureLaterCheck ⟨192, by norm_num [N]⟩ ⟨181, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_192 (i : Fin N) (hji : ⟨192, by norm_num [N]⟩ < i) :
    psi ⟨192, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_192
  have hval : evalTerms (psiTerms ⟨192, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨181, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨192, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_193 : pureLaterCheck ⟨193, by norm_num [N]⟩ ⟨187, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_193 (i : Fin N) (hji : ⟨193, by norm_num [N]⟩ < i) :
    psi ⟨193, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_193
  have hval : evalTerms (psiTerms ⟨193, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨187, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨193, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_194 : pureLaterCheck ⟨194, by norm_num [N]⟩ ⟨186, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_194 (i : Fin N) (hji : ⟨194, by norm_num [N]⟩ < i) :
    psi ⟨194, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_194
  have hval : evalTerms (psiTerms ⟨194, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨186, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨194, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_195 : pureLaterCheck ⟨195, by norm_num [N]⟩ ⟨184, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_195 (i : Fin N) (hji : ⟨195, by norm_num [N]⟩ < i) :
    psi ⟨195, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_195
  have hval : evalTerms (psiTerms ⟨195, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨184, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨195, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_196 : pureLaterCheck ⟨196, by norm_num [N]⟩ ⟨191, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_196 (i : Fin N) (hji : ⟨196, by norm_num [N]⟩ < i) :
    psi ⟨196, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_196
  have hval : evalTerms (psiTerms ⟨196, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨191, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨196, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_197 : pureLaterCheck ⟨197, by norm_num [N]⟩ ⟨190, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_197 (i : Fin N) (hji : ⟨197, by norm_num [N]⟩ < i) :
    psi ⟨197, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_197
  have hval : evalTerms (psiTerms ⟨197, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨190, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨197, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_198 : pureLaterCheck ⟨198, by norm_num [N]⟩ ⟨188, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_198 (i : Fin N) (hji : ⟨198, by norm_num [N]⟩ < i) :
    psi ⟨198, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_198
  have hval : evalTerms (psiTerms ⟨198, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨188, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨198, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_199 : pureLaterCheck ⟨199, by norm_num [N]⟩ ⟨195, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_199 (i : Fin N) (hji : ⟨199, by norm_num [N]⟩ < i) :
    psi ⟨199, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_199
  have hval : evalTerms (psiTerms ⟨199, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨195, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨199, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_200 : pureLaterCheck ⟨200, by norm_num [N]⟩ ⟨194, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_200 (i : Fin N) (hji : ⟨200, by norm_num [N]⟩ < i) :
    psi ⟨200, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_200
  have hval : evalTerms (psiTerms ⟨200, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨194, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨200, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_201 : pureLaterCheck ⟨201, by norm_num [N]⟩ ⟨193, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_201 (i : Fin N) (hji : ⟨201, by norm_num [N]⟩ < i) :
    psi ⟨201, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_201
  have hval : evalTerms (psiTerms ⟨201, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨193, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨201, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_202 : pureLaterCheck ⟨202, by norm_num [N]⟩ ⟨192, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_202 (i : Fin N) (hji : ⟨202, by norm_num [N]⟩ < i) :
    psi ⟨202, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_202
  have hval : evalTerms (psiTerms ⟨202, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨192, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨202, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_203 : pureLaterCheck ⟨203, by norm_num [N]⟩ ⟨199, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_203 (i : Fin N) (hji : ⟨203, by norm_num [N]⟩ < i) :
    psi ⟨203, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_203
  have hval : evalTerms (psiTerms ⟨203, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨199, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨203, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_204 : pureLaterCheck ⟨204, by norm_num [N]⟩ ⟨198, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_204 (i : Fin N) (hji : ⟨204, by norm_num [N]⟩ < i) :
    psi ⟨204, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_204
  have hval : evalTerms (psiTerms ⟨204, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨198, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨204, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_205 : pureLaterCheck ⟨205, by norm_num [N]⟩ ⟨197, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_205 (i : Fin N) (hji : ⟨205, by norm_num [N]⟩ < i) :
    psi ⟨205, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_205
  have hval : evalTerms (psiTerms ⟨205, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨197, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨205, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_206 : pureLaterCheck ⟨206, by norm_num [N]⟩ ⟨196, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_206 (i : Fin N) (hji : ⟨206, by norm_num [N]⟩ < i) :
    psi ⟨206, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_206
  have hval : evalTerms (psiTerms ⟨206, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨196, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨206, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_207 : pureLaterCheck ⟨207, by norm_num [N]⟩ ⟨203, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_207 (i : Fin N) (hji : ⟨207, by norm_num [N]⟩ < i) :
    psi ⟨207, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_207
  have hval : evalTerms (psiTerms ⟨207, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨203, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨207, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_208 : pureLaterCheck ⟨208, by norm_num [N]⟩ ⟨202, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_208 (i : Fin N) (hji : ⟨208, by norm_num [N]⟩ < i) :
    psi ⟨208, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_208
  have hval : evalTerms (psiTerms ⟨208, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨202, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨208, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_209 : pureLaterCheck ⟨209, by norm_num [N]⟩ ⟨201, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_209 (i : Fin N) (hji : ⟨209, by norm_num [N]⟩ < i) :
    psi ⟨209, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_209
  have hval : evalTerms (psiTerms ⟨209, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨201, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨209, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_210 : pureLaterCheck ⟨210, by norm_num [N]⟩ ⟨200, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_210 (i : Fin N) (hji : ⟨210, by norm_num [N]⟩ < i) :
    psi ⟨210, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_210
  have hval : evalTerms (psiTerms ⟨210, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨200, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨210, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_211 : pureLaterCheck ⟨211, by norm_num [N]⟩ ⟨207, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_211 (i : Fin N) (hji : ⟨211, by norm_num [N]⟩ < i) :
    psi ⟨211, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_211
  have hval : evalTerms (psiTerms ⟨211, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨207, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨211, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_212 : pureLaterCheck ⟨212, by norm_num [N]⟩ ⟨206, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_212 (i : Fin N) (hji : ⟨212, by norm_num [N]⟩ < i) :
    psi ⟨212, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_212
  have hval : evalTerms (psiTerms ⟨212, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨206, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨212, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_213 : pureLaterCheck ⟨213, by norm_num [N]⟩ ⟨205, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_213 (i : Fin N) (hji : ⟨213, by norm_num [N]⟩ < i) :
    psi ⟨213, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_213
  have hval : evalTerms (psiTerms ⟨213, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨205, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨213, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_214 : pureLaterCheck ⟨214, by norm_num [N]⟩ ⟨204, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_214 (i : Fin N) (hji : ⟨214, by norm_num [N]⟩ < i) :
    psi ⟨214, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_214
  have hval : evalTerms (psiTerms ⟨214, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨204, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨214, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_215 : pureLaterCheck ⟨215, by norm_num [N]⟩ ⟨211, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_215 (i : Fin N) (hji : ⟨215, by norm_num [N]⟩ < i) :
    psi ⟨215, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_215
  have hval : evalTerms (psiTerms ⟨215, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨211, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨215, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_216 : pureLaterCheck ⟨216, by norm_num [N]⟩ ⟨209, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_216 (i : Fin N) (hji : ⟨216, by norm_num [N]⟩ < i) :
    psi ⟨216, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_216
  have hval : evalTerms (psiTerms ⟨216, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨209, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨216, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_217 : pureLaterCheck ⟨217, by norm_num [N]⟩ ⟨208, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_217 (i : Fin N) (hji : ⟨217, by norm_num [N]⟩ < i) :
    psi ⟨217, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_217
  have hval : evalTerms (psiTerms ⟨217, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨208, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨217, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_218 : pureLaterCheck ⟨218, by norm_num [N]⟩ ⟨215, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_218 (i : Fin N) (hji : ⟨218, by norm_num [N]⟩ < i) :
    psi ⟨218, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_218
  have hval : evalTerms (psiTerms ⟨218, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨215, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨218, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

lemma pureLater_219 : pureLaterCheck ⟨219, by norm_num [N]⟩ ⟨213, by norm_num [N]⟩ = true := by
  with_unfolding_all rfl

lemma off_219 (i : Fin N) (hji : ⟨219, by norm_num [N]⟩ < i) :
    psi ⟨219, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_219
  have hval : evalTerms (psiTerms ⟨219, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨213, by norm_num [N]⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨219, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

end Zpd.FzpdM2.ExamplesF3.FC
