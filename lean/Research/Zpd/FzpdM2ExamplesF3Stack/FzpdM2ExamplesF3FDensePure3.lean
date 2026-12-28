import FzpdM2ExamplesF3FDensePureDef

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Zpd.FzpdM2.ExamplesF3.FDense
open Zpd.FzpdM2.ExamplesF3
local notation "F3" => ZMod 3
local notation "α" => fdensecoeff (ZMod 3)

/-- Singleton triangular form 224 has a zero factor on all later tuples. -/
lemma pureLater_224 : pureLaterCheck ⟨224, by norm_num⟩ ⟨212, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 224 vanishes on every later zero tuple. -/
lemma off_224 (i : Fin N) (hji : ⟨224, by norm_num [N]⟩ < i) :
    psi ⟨224, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_224
  have hval : evalTerms (psiTerms ⟨224, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨212, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨224, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 225 has a zero factor on all later tuples. -/
lemma pureLater_225 : pureLaterCheck ⟨225, by norm_num⟩ ⟨218, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 225 vanishes on every later zero tuple. -/
lemma off_225 (i : Fin N) (hji : ⟨225, by norm_num [N]⟩ < i) :
    psi ⟨225, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_225
  have hval : evalTerms (psiTerms ⟨225, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨218, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨225, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 226 has a zero factor on all later tuples. -/
lemma pureLater_226 : pureLaterCheck ⟨226, by norm_num⟩ ⟨217, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 226 vanishes on every later zero tuple. -/
lemma off_226 (i : Fin N) (hji : ⟨226, by norm_num [N]⟩ < i) :
    psi ⟨226, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_226
  have hval : evalTerms (psiTerms ⟨226, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨217, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨226, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 227 has a zero factor on all later tuples. -/
lemma pureLater_227 : pureLaterCheck ⟨227, by norm_num⟩ ⟨221, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 227 vanishes on every later zero tuple. -/
lemma off_227 (i : Fin N) (hji : ⟨227, by norm_num [N]⟩ < i) :
    psi ⟨227, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_227
  have hval : evalTerms (psiTerms ⟨227, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨221, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨227, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 228 has a zero factor on all later tuples. -/
lemma pureLater_228 : pureLaterCheck ⟨228, by norm_num⟩ ⟨220, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 228 vanishes on every later zero tuple. -/
lemma off_228 (i : Fin N) (hji : ⟨228, by norm_num [N]⟩ < i) :
    psi ⟨228, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_228
  have hval : evalTerms (psiTerms ⟨228, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨220, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨228, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 229 has a zero factor on all later tuples. -/
lemma pureLater_229 : pureLaterCheck ⟨229, by norm_num⟩ ⟨227, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 229 vanishes on every later zero tuple. -/
lemma off_229 (i : Fin N) (hji : ⟨229, by norm_num [N]⟩ < i) :
    psi ⟨229, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_229
  have hval : evalTerms (psiTerms ⟨229, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨227, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨229, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 230 has a zero factor on all later tuples. -/
lemma pureLater_230 : pureLaterCheck ⟨230, by norm_num⟩ ⟨226, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 230 vanishes on every later zero tuple. -/
lemma off_230 (i : Fin N) (hji : ⟨230, by norm_num [N]⟩ < i) :
    psi ⟨230, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_230
  have hval : evalTerms (psiTerms ⟨230, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨226, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨230, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 231 has a zero factor on all later tuples. -/
lemma pureLater_231 : pureLaterCheck ⟨231, by norm_num⟩ ⟨225, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 231 vanishes on every later zero tuple. -/
lemma off_231 (i : Fin N) (hji : ⟨231, by norm_num [N]⟩ < i) :
    psi ⟨231, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_231
  have hval : evalTerms (psiTerms ⟨231, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨225, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨231, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 232 has a zero factor on all later tuples. -/
lemma pureLater_232 : pureLaterCheck ⟨232, by norm_num⟩ ⟨224, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 232 vanishes on every later zero tuple. -/
lemma off_232 (i : Fin N) (hji : ⟨232, by norm_num [N]⟩ < i) :
    psi ⟨232, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_232
  have hval : evalTerms (psiTerms ⟨232, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨224, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨232, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 233 has a zero factor on all later tuples. -/
lemma pureLater_233 : pureLaterCheck ⟨233, by norm_num⟩ ⟨231, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 233 vanishes on every later zero tuple. -/
lemma off_233 (i : Fin N) (hji : ⟨233, by norm_num [N]⟩ < i) :
    psi ⟨233, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_233
  have hval : evalTerms (psiTerms ⟨233, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨231, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨233, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 234 has a zero factor on all later tuples. -/
lemma pureLater_234 : pureLaterCheck ⟨234, by norm_num⟩ ⟨229, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 234 vanishes on every later zero tuple. -/
lemma off_234 (i : Fin N) (hji : ⟨234, by norm_num [N]⟩ < i) :
    psi ⟨234, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_234
  have hval : evalTerms (psiTerms ⟨234, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨229, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨234, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 235 has a zero factor on all later tuples. -/
lemma pureLater_235 : pureLaterCheck ⟨235, by norm_num⟩ ⟨235, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 235 vanishes on every later zero tuple. -/
lemma off_235 (i : Fin N) (hji : ⟨235, by norm_num [N]⟩ < i) :
    psi ⟨235, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_235
  have hval : evalTerms (psiTerms ⟨235, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨235, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨235, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 236 has a zero factor on all later tuples. -/
lemma pureLater_236 : pureLaterCheck ⟨236, by norm_num⟩ ⟨234, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 236 vanishes on every later zero tuple. -/
lemma off_236 (i : Fin N) (hji : ⟨236, by norm_num [N]⟩ < i) :
    psi ⟨236, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_236
  have hval : evalTerms (psiTerms ⟨236, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨234, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨236, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 237 has a zero factor on all later tuples. -/
lemma pureLater_237 : pureLaterCheck ⟨237, by norm_num⟩ ⟨233, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 237 vanishes on every later zero tuple. -/
lemma off_237 (i : Fin N) (hji : ⟨237, by norm_num [N]⟩ < i) :
    psi ⟨237, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_237
  have hval : evalTerms (psiTerms ⟨237, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨233, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨237, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 238 has a zero factor on all later tuples. -/
lemma pureLater_238 : pureLaterCheck ⟨238, by norm_num⟩ ⟨232, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 238 vanishes on every later zero tuple. -/
lemma off_238 (i : Fin N) (hji : ⟨238, by norm_num [N]⟩ < i) :
    psi ⟨238, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_238
  have hval : evalTerms (psiTerms ⟨238, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨232, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨238, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 239 has a zero factor on all later tuples. -/
lemma pureLater_239 : pureLaterCheck ⟨239, by norm_num⟩ ⟨238, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 239 vanishes on every later zero tuple. -/
lemma off_239 (i : Fin N) (hji : ⟨239, by norm_num [N]⟩ < i) :
    psi ⟨239, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_239
  have hval : evalTerms (psiTerms ⟨239, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨238, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨239, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 240 has a zero factor on all later tuples. -/
lemma pureLater_240 : pureLaterCheck ⟨240, by norm_num⟩ ⟨236, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 240 vanishes on every later zero tuple. -/
lemma off_240 (i : Fin N) (hji : ⟨240, by norm_num [N]⟩ < i) :
    psi ⟨240, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_240
  have hval : evalTerms (psiTerms ⟨240, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨236, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨240, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 241 has a zero factor on all later tuples. -/
lemma pureLater_241 : pureLaterCheck ⟨241, by norm_num⟩ ⟨243, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 241 vanishes on every later zero tuple. -/
lemma off_241 (i : Fin N) (hji : ⟨241, by norm_num [N]⟩ < i) :
    psi ⟨241, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_241
  have hval : evalTerms (psiTerms ⟨241, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨243, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨241, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 242 has a zero factor on all later tuples. -/
lemma pureLater_242 : pureLaterCheck ⟨242, by norm_num⟩ ⟨242, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 242 vanishes on every later zero tuple. -/
lemma off_242 (i : Fin N) (hji : ⟨242, by norm_num [N]⟩ < i) :
    psi ⟨242, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_242
  have hval : evalTerms (psiTerms ⟨242, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨242, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨242, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 243 has a zero factor on all later tuples. -/
lemma pureLater_243 : pureLaterCheck ⟨243, by norm_num⟩ ⟨241, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 243 vanishes on every later zero tuple. -/
lemma off_243 (i : Fin N) (hji : ⟨243, by norm_num [N]⟩ < i) :
    psi ⟨243, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_243
  have hval : evalTerms (psiTerms ⟨243, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨241, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨243, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 244 has a zero factor on all later tuples. -/
lemma pureLater_244 : pureLaterCheck ⟨244, by norm_num⟩ ⟨240, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 244 vanishes on every later zero tuple. -/
lemma off_244 (i : Fin N) (hji : ⟨244, by norm_num [N]⟩ < i) :
    psi ⟨244, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_244
  have hval : evalTerms (psiTerms ⟨244, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨240, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨244, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 245 has a zero factor on all later tuples. -/
lemma pureLater_245 : pureLaterCheck ⟨245, by norm_num⟩ ⟨247, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 245 vanishes on every later zero tuple. -/
lemma off_245 (i : Fin N) (hji : ⟨245, by norm_num [N]⟩ < i) :
    psi ⟨245, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_245
  have hval : evalTerms (psiTerms ⟨245, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨247, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨245, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 246 has a zero factor on all later tuples. -/
lemma pureLater_246 : pureLaterCheck ⟨246, by norm_num⟩ ⟨245, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 246 vanishes on every later zero tuple. -/
lemma off_246 (i : Fin N) (hji : ⟨246, by norm_num [N]⟩ < i) :
    psi ⟨246, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_246
  have hval : evalTerms (psiTerms ⟨246, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨245, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨246, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 247 has a zero factor on all later tuples. -/
lemma pureLater_247 : pureLaterCheck ⟨247, by norm_num⟩ ⟨244, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 247 vanishes on every later zero tuple. -/
lemma off_247 (i : Fin N) (hji : ⟨247, by norm_num [N]⟩ < i) :
    psi ⟨247, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_247
  have hval : evalTerms (psiTerms ⟨247, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨244, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨247, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 248 has a zero factor on all later tuples. -/
lemma pureLater_248 : pureLaterCheck ⟨248, by norm_num⟩ ⟨250, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 248 vanishes on every later zero tuple. -/
lemma off_248 (i : Fin N) (hji : ⟨248, by norm_num [N]⟩ < i) :
    psi ⟨248, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_248
  have hval : evalTerms (psiTerms ⟨248, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨250, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨248, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 249 has a zero factor on all later tuples. -/
lemma pureLater_249 : pureLaterCheck ⟨249, by norm_num⟩ ⟨255, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 249 vanishes on every later zero tuple. -/
lemma off_249 (i : Fin N) (hji : ⟨249, by norm_num [N]⟩ < i) :
    psi ⟨249, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_249
  have hval : evalTerms (psiTerms ⟨249, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨255, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨249, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 250 has a zero factor on all later tuples. -/
lemma pureLater_250 : pureLaterCheck ⟨250, by norm_num⟩ ⟨252, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 250 vanishes on every later zero tuple. -/
lemma off_250 (i : Fin N) (hji : ⟨250, by norm_num [N]⟩ < i) :
    psi ⟨250, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_250
  have hval : evalTerms (psiTerms ⟨250, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨252, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨250, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

end Zpd.FzpdM2.ExamplesF3.FDense
