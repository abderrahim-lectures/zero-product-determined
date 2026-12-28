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

/-- Singleton triangular form 160 has a zero factor on all later tuples. -/
lemma pureLater_160 : pureLaterCheck ⟨160, by norm_num⟩ ⟨109, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 160 vanishes on every later zero tuple. -/
lemma off_160 (i : Fin N) (hji : ⟨160, by norm_num [N]⟩ < i) :
    psi ⟨160, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_160
  have hval : evalTerms (psiTerms ⟨160, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨109, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨160, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 161 has a zero factor on all later tuples. -/
lemma pureLater_161 : pureLaterCheck ⟨161, by norm_num⟩ ⟨115, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 161 vanishes on every later zero tuple. -/
lemma off_161 (i : Fin N) (hji : ⟨161, by norm_num [N]⟩ < i) :
    psi ⟨161, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_161
  have hval : evalTerms (psiTerms ⟨161, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨115, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨161, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 162 has a zero factor on all later tuples. -/
lemma pureLater_162 : pureLaterCheck ⟨162, by norm_num⟩ ⟨113, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 162 vanishes on every later zero tuple. -/
lemma off_162 (i : Fin N) (hji : ⟨162, by norm_num [N]⟩ < i) :
    psi ⟨162, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_162
  have hval : evalTerms (psiTerms ⟨162, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨113, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨162, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 163 has a zero factor on all later tuples. -/
lemma pureLater_163 : pureLaterCheck ⟨163, by norm_num⟩ ⟨112, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 163 vanishes on every later zero tuple. -/
lemma off_163 (i : Fin N) (hji : ⟨163, by norm_num [N]⟩ < i) :
    psi ⟨163, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_163
  have hval : evalTerms (psiTerms ⟨163, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨112, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨163, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 164 has a zero factor on all later tuples. -/
lemma pureLater_164 : pureLaterCheck ⟨164, by norm_num⟩ ⟨119, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 164 vanishes on every later zero tuple. -/
lemma off_164 (i : Fin N) (hji : ⟨164, by norm_num [N]⟩ < i) :
    psi ⟨164, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_164
  have hval : evalTerms (psiTerms ⟨164, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨119, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨164, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 165 has a zero factor on all later tuples. -/
lemma pureLater_165 : pureLaterCheck ⟨165, by norm_num⟩ ⟨118, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 165 vanishes on every later zero tuple. -/
lemma off_165 (i : Fin N) (hji : ⟨165, by norm_num [N]⟩ < i) :
    psi ⟨165, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_165
  have hval : evalTerms (psiTerms ⟨165, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨118, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨165, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 166 has a zero factor on all later tuples. -/
lemma pureLater_166 : pureLaterCheck ⟨166, by norm_num⟩ ⟨117, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 166 vanishes on every later zero tuple. -/
lemma off_166 (i : Fin N) (hji : ⟨166, by norm_num [N]⟩ < i) :
    psi ⟨166, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_166
  have hval : evalTerms (psiTerms ⟨166, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨117, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨166, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 167 has a zero factor on all later tuples. -/
lemma pureLater_167 : pureLaterCheck ⟨167, by norm_num⟩ ⟨116, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 167 vanishes on every later zero tuple. -/
lemma off_167 (i : Fin N) (hji : ⟨167, by norm_num [N]⟩ < i) :
    psi ⟨167, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_167
  have hval : evalTerms (psiTerms ⟨167, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨116, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨167, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 168 has a zero factor on all later tuples. -/
lemma pureLater_168 : pureLaterCheck ⟨168, by norm_num⟩ ⟨125, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 168 vanishes on every later zero tuple. -/
lemma off_168 (i : Fin N) (hji : ⟨168, by norm_num [N]⟩ < i) :
    psi ⟨168, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_168
  have hval : evalTerms (psiTerms ⟨168, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨125, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨168, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 169 has a zero factor on all later tuples. -/
lemma pureLater_169 : pureLaterCheck ⟨169, by norm_num⟩ ⟨130, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 169 vanishes on every later zero tuple. -/
lemma off_169 (i : Fin N) (hji : ⟨169, by norm_num [N]⟩ < i) :
    psi ⟨169, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_169
  have hval : evalTerms (psiTerms ⟨169, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨130, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨169, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 170 has a zero factor on all later tuples. -/
lemma pureLater_170 : pureLaterCheck ⟨170, by norm_num⟩ ⟨139, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 170 vanishes on every later zero tuple. -/
lemma off_170 (i : Fin N) (hji : ⟨170, by norm_num [N]⟩ < i) :
    psi ⟨170, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_170
  have hval : evalTerms (psiTerms ⟨170, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨139, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨170, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 171 has a zero factor on all later tuples. -/
lemma pureLater_171 : pureLaterCheck ⟨171, by norm_num⟩ ⟨138, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 171 vanishes on every later zero tuple. -/
lemma off_171 (i : Fin N) (hji : ⟨171, by norm_num [N]⟩ < i) :
    psi ⟨171, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_171
  have hval : evalTerms (psiTerms ⟨171, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨138, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨171, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 172 has a zero factor on all later tuples. -/
lemma pureLater_172 : pureLaterCheck ⟨172, by norm_num⟩ ⟨137, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 172 vanishes on every later zero tuple. -/
lemma off_172 (i : Fin N) (hji : ⟨172, by norm_num [N]⟩ < i) :
    psi ⟨172, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_172
  have hval : evalTerms (psiTerms ⟨172, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨137, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨172, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 173 has a zero factor on all later tuples. -/
lemma pureLater_173 : pureLaterCheck ⟨173, by norm_num⟩ ⟨136, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 173 vanishes on every later zero tuple. -/
lemma off_173 (i : Fin N) (hji : ⟨173, by norm_num [N]⟩ < i) :
    psi ⟨173, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_173
  have hval : evalTerms (psiTerms ⟨173, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨136, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨173, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 174 has a zero factor on all later tuples. -/
lemma pureLater_174 : pureLaterCheck ⟨174, by norm_num⟩ ⟨143, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 174 vanishes on every later zero tuple. -/
lemma off_174 (i : Fin N) (hji : ⟨174, by norm_num [N]⟩ < i) :
    psi ⟨174, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_174
  have hval : evalTerms (psiTerms ⟨174, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨143, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨174, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 175 has a zero factor on all later tuples. -/
lemma pureLater_175 : pureLaterCheck ⟨175, by norm_num⟩ ⟨142, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 175 vanishes on every later zero tuple. -/
lemma off_175 (i : Fin N) (hji : ⟨175, by norm_num [N]⟩ < i) :
    psi ⟨175, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_175
  have hval : evalTerms (psiTerms ⟨175, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨142, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨175, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 176 has a zero factor on all later tuples. -/
lemma pureLater_176 : pureLaterCheck ⟨176, by norm_num⟩ ⟨140, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 176 vanishes on every later zero tuple. -/
lemma off_176 (i : Fin N) (hji : ⟨176, by norm_num [N]⟩ < i) :
    psi ⟨176, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_176
  have hval : evalTerms (psiTerms ⟨176, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨140, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨176, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 177 has a zero factor on all later tuples. -/
lemma pureLater_177 : pureLaterCheck ⟨177, by norm_num⟩ ⟨146, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 177 vanishes on every later zero tuple. -/
lemma off_177 (i : Fin N) (hji : ⟨177, by norm_num [N]⟩ < i) :
    psi ⟨177, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_177
  have hval : evalTerms (psiTerms ⟨177, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨146, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨177, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 178 has a zero factor on all later tuples. -/
lemma pureLater_178 : pureLaterCheck ⟨178, by norm_num⟩ ⟨145, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 178 vanishes on every later zero tuple. -/
lemma off_178 (i : Fin N) (hji : ⟨178, by norm_num [N]⟩ < i) :
    psi ⟨178, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_178
  have hval : evalTerms (psiTerms ⟨178, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨145, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨178, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 179 has a zero factor on all later tuples. -/
lemma pureLater_179 : pureLaterCheck ⟨179, by norm_num⟩ ⟨151, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 179 vanishes on every later zero tuple. -/
lemma off_179 (i : Fin N) (hji : ⟨179, by norm_num [N]⟩ < i) :
    psi ⟨179, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_179
  have hval : evalTerms (psiTerms ⟨179, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨151, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨179, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 180 has a zero factor on all later tuples. -/
lemma pureLater_180 : pureLaterCheck ⟨180, by norm_num⟩ ⟨149, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 180 vanishes on every later zero tuple. -/
lemma off_180 (i : Fin N) (hji : ⟨180, by norm_num [N]⟩ < i) :
    psi ⟨180, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_180
  have hval : evalTerms (psiTerms ⟨180, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨149, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨180, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 181 has a zero factor on all later tuples. -/
lemma pureLater_181 : pureLaterCheck ⟨181, by norm_num⟩ ⟨155, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 181 vanishes on every later zero tuple. -/
lemma off_181 (i : Fin N) (hji : ⟨181, by norm_num [N]⟩ < i) :
    psi ⟨181, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_181
  have hval : evalTerms (psiTerms ⟨181, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨155, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨181, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 182 has a zero factor on all later tuples. -/
lemma pureLater_182 : pureLaterCheck ⟨182, by norm_num⟩ ⟨154, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 182 vanishes on every later zero tuple. -/
lemma off_182 (i : Fin N) (hji : ⟨182, by norm_num [N]⟩ < i) :
    psi ⟨182, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_182
  have hval : evalTerms (psiTerms ⟨182, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨154, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨182, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 183 has a zero factor on all later tuples. -/
lemma pureLater_183 : pureLaterCheck ⟨183, by norm_num⟩ ⟨153, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 183 vanishes on every later zero tuple. -/
lemma off_183 (i : Fin N) (hji : ⟨183, by norm_num [N]⟩ < i) :
    psi ⟨183, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_183
  have hval : evalTerms (psiTerms ⟨183, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨153, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨183, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 184 has a zero factor on all later tuples. -/
lemma pureLater_184 : pureLaterCheck ⟨184, by norm_num⟩ ⟨152, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 184 vanishes on every later zero tuple. -/
lemma off_184 (i : Fin N) (hji : ⟨184, by norm_num [N]⟩ < i) :
    psi ⟨184, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_184
  have hval : evalTerms (psiTerms ⟨184, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨152, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨184, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 185 has a zero factor on all later tuples. -/
lemma pureLater_185 : pureLaterCheck ⟨185, by norm_num⟩ ⟨158, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 185 vanishes on every later zero tuple. -/
lemma off_185 (i : Fin N) (hji : ⟨185, by norm_num [N]⟩ < i) :
    psi ⟨185, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_185
  have hval : evalTerms (psiTerms ⟨185, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨158, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨185, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 186 has a zero factor on all later tuples. -/
lemma pureLater_186 : pureLaterCheck ⟨186, by norm_num⟩ ⟨156, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 186 vanishes on every later zero tuple. -/
lemma off_186 (i : Fin N) (hji : ⟨186, by norm_num [N]⟩ < i) :
    psi ⟨186, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_186
  have hval : evalTerms (psiTerms ⟨186, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨156, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨186, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 187 has a zero factor on all later tuples. -/
lemma pureLater_187 : pureLaterCheck ⟨187, by norm_num⟩ ⟨163, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 187 vanishes on every later zero tuple. -/
lemma off_187 (i : Fin N) (hji : ⟨187, by norm_num [N]⟩ < i) :
    psi ⟨187, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_187
  have hval : evalTerms (psiTerms ⟨187, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨163, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨187, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 188 has a zero factor on all later tuples. -/
lemma pureLater_188 : pureLaterCheck ⟨188, by norm_num⟩ ⟨162, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 188 vanishes on every later zero tuple. -/
lemma off_188 (i : Fin N) (hji : ⟨188, by norm_num [N]⟩ < i) :
    psi ⟨188, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_188
  have hval : evalTerms (psiTerms ⟨188, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨162, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨188, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 189 has a zero factor on all later tuples. -/
lemma pureLater_189 : pureLaterCheck ⟨189, by norm_num⟩ ⟨161, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 189 vanishes on every later zero tuple. -/
lemma off_189 (i : Fin N) (hji : ⟨189, by norm_num [N]⟩ < i) :
    psi ⟨189, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_189
  have hval : evalTerms (psiTerms ⟨189, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨161, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨189, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 190 has a zero factor on all later tuples. -/
lemma pureLater_190 : pureLaterCheck ⟨190, by norm_num⟩ ⟨160, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 190 vanishes on every later zero tuple. -/
lemma off_190 (i : Fin N) (hji : ⟨190, by norm_num [N]⟩ < i) :
    psi ⟨190, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_190
  have hval : evalTerms (psiTerms ⟨190, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨160, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨190, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 191 has a zero factor on all later tuples. -/
lemma pureLater_191 : pureLaterCheck ⟨191, by norm_num⟩ ⟨167, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 191 vanishes on every later zero tuple. -/
lemma off_191 (i : Fin N) (hji : ⟨191, by norm_num [N]⟩ < i) :
    psi ⟨191, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_191
  have hval : evalTerms (psiTerms ⟨191, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨167, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨191, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 192 has a zero factor on all later tuples. -/
lemma pureLater_192 : pureLaterCheck ⟨192, by norm_num⟩ ⟨166, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 192 vanishes on every later zero tuple. -/
lemma off_192 (i : Fin N) (hji : ⟨192, by norm_num [N]⟩ < i) :
    psi ⟨192, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_192
  have hval : evalTerms (psiTerms ⟨192, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨166, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨192, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 193 has a zero factor on all later tuples. -/
lemma pureLater_193 : pureLaterCheck ⟨193, by norm_num⟩ ⟨171, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 193 vanishes on every later zero tuple. -/
lemma off_193 (i : Fin N) (hji : ⟨193, by norm_num [N]⟩ < i) :
    psi ⟨193, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_193
  have hval : evalTerms (psiTerms ⟨193, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨171, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨193, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 194 has a zero factor on all later tuples. -/
lemma pureLater_194 : pureLaterCheck ⟨194, by norm_num⟩ ⟨170, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 194 vanishes on every later zero tuple. -/
lemma off_194 (i : Fin N) (hji : ⟨194, by norm_num [N]⟩ < i) :
    psi ⟨194, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_194
  have hval : evalTerms (psiTerms ⟨194, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨170, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨194, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 195 has a zero factor on all later tuples. -/
lemma pureLater_195 : pureLaterCheck ⟨195, by norm_num⟩ ⟨169, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 195 vanishes on every later zero tuple. -/
lemma off_195 (i : Fin N) (hji : ⟨195, by norm_num [N]⟩ < i) :
    psi ⟨195, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_195
  have hval : evalTerms (psiTerms ⟨195, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨169, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨195, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 196 has a zero factor on all later tuples. -/
lemma pureLater_196 : pureLaterCheck ⟨196, by norm_num⟩ ⟨168, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 196 vanishes on every later zero tuple. -/
lemma off_196 (i : Fin N) (hji : ⟨196, by norm_num [N]⟩ < i) :
    psi ⟨196, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_196
  have hval : evalTerms (psiTerms ⟨196, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨168, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨196, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 197 has a zero factor on all later tuples. -/
lemma pureLater_197 : pureLaterCheck ⟨197, by norm_num⟩ ⟨175, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 197 vanishes on every later zero tuple. -/
lemma off_197 (i : Fin N) (hji : ⟨197, by norm_num [N]⟩ < i) :
    psi ⟨197, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_197
  have hval : evalTerms (psiTerms ⟨197, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨175, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨197, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 198 has a zero factor on all later tuples. -/
lemma pureLater_198 : pureLaterCheck ⟨198, by norm_num⟩ ⟨174, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 198 vanishes on every later zero tuple. -/
lemma off_198 (i : Fin N) (hji : ⟨198, by norm_num [N]⟩ < i) :
    psi ⟨198, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_198
  have hval : evalTerms (psiTerms ⟨198, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨174, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨198, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 199 has a zero factor on all later tuples. -/
lemma pureLater_199 : pureLaterCheck ⟨199, by norm_num⟩ ⟨172, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 199 vanishes on every later zero tuple. -/
lemma off_199 (i : Fin N) (hji : ⟨199, by norm_num [N]⟩ < i) :
    psi ⟨199, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_199
  have hval : evalTerms (psiTerms ⟨199, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨172, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨199, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 200 has a zero factor on all later tuples. -/
lemma pureLater_200 : pureLaterCheck ⟨200, by norm_num⟩ ⟨178, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 200 vanishes on every later zero tuple. -/
lemma off_200 (i : Fin N) (hji : ⟨200, by norm_num [N]⟩ < i) :
    psi ⟨200, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_200
  have hval : evalTerms (psiTerms ⟨200, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨178, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨200, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 201 has a zero factor on all later tuples. -/
lemma pureLater_201 : pureLaterCheck ⟨201, by norm_num⟩ ⟨182, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 201 vanishes on every later zero tuple. -/
lemma off_201 (i : Fin N) (hji : ⟨201, by norm_num [N]⟩ < i) :
    psi ⟨201, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_201
  have hval : evalTerms (psiTerms ⟨201, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨182, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨201, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 202 has a zero factor on all later tuples. -/
lemma pureLater_202 : pureLaterCheck ⟨202, by norm_num⟩ ⟨187, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 202 vanishes on every later zero tuple. -/
lemma off_202 (i : Fin N) (hji : ⟨202, by norm_num [N]⟩ < i) :
    psi ⟨202, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_202
  have hval : evalTerms (psiTerms ⟨202, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨187, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨202, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 203 has a zero factor on all later tuples. -/
lemma pureLater_203 : pureLaterCheck ⟨203, by norm_num⟩ ⟨186, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 203 vanishes on every later zero tuple. -/
lemma off_203 (i : Fin N) (hji : ⟨203, by norm_num [N]⟩ < i) :
    psi ⟨203, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_203
  have hval : evalTerms (psiTerms ⟨203, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨186, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨203, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 204 has a zero factor on all later tuples. -/
lemma pureLater_204 : pureLaterCheck ⟨204, by norm_num⟩ ⟨185, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 204 vanishes on every later zero tuple. -/
lemma off_204 (i : Fin N) (hji : ⟨204, by norm_num [N]⟩ < i) :
    psi ⟨204, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_204
  have hval : evalTerms (psiTerms ⟨204, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨185, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨204, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 205 has a zero factor on all later tuples. -/
lemma pureLater_205 : pureLaterCheck ⟨205, by norm_num⟩ ⟨184, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 205 vanishes on every later zero tuple. -/
lemma off_205 (i : Fin N) (hji : ⟨205, by norm_num [N]⟩ < i) :
    psi ⟨205, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_205
  have hval : evalTerms (psiTerms ⟨205, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨184, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨205, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 206 has a zero factor on all later tuples. -/
lemma pureLater_206 : pureLaterCheck ⟨206, by norm_num⟩ ⟨190, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 206 vanishes on every later zero tuple. -/
lemma off_206 (i : Fin N) (hji : ⟨206, by norm_num [N]⟩ < i) :
    psi ⟨206, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_206
  have hval : evalTerms (psiTerms ⟨206, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨190, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨206, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 207 has a zero factor on all later tuples. -/
lemma pureLater_207 : pureLaterCheck ⟨207, by norm_num⟩ ⟨188, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 207 vanishes on every later zero tuple. -/
lemma off_207 (i : Fin N) (hji : ⟨207, by norm_num [N]⟩ < i) :
    psi ⟨207, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_207
  have hval : evalTerms (psiTerms ⟨207, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨188, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨207, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 208 has a zero factor on all later tuples. -/
lemma pureLater_208 : pureLaterCheck ⟨208, by norm_num⟩ ⟨195, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 208 vanishes on every later zero tuple. -/
lemma off_208 (i : Fin N) (hji : ⟨208, by norm_num [N]⟩ < i) :
    psi ⟨208, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_208
  have hval : evalTerms (psiTerms ⟨208, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨195, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨208, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 209 has a zero factor on all later tuples. -/
lemma pureLater_209 : pureLaterCheck ⟨209, by norm_num⟩ ⟨194, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 209 vanishes on every later zero tuple. -/
lemma off_209 (i : Fin N) (hji : ⟨209, by norm_num [N]⟩ < i) :
    psi ⟨209, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_209
  have hval : evalTerms (psiTerms ⟨209, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨194, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨209, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 210 has a zero factor on all later tuples. -/
lemma pureLater_210 : pureLaterCheck ⟨210, by norm_num⟩ ⟨193, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 210 vanishes on every later zero tuple. -/
lemma off_210 (i : Fin N) (hji : ⟨210, by norm_num [N]⟩ < i) :
    psi ⟨210, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_210
  have hval : evalTerms (psiTerms ⟨210, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨193, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨210, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 211 has a zero factor on all later tuples. -/
lemma pureLater_211 : pureLaterCheck ⟨211, by norm_num⟩ ⟨192, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 211 vanishes on every later zero tuple. -/
lemma off_211 (i : Fin N) (hji : ⟨211, by norm_num [N]⟩ < i) :
    psi ⟨211, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_211
  have hval : evalTerms (psiTerms ⟨211, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨192, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨211, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 212 has a zero factor on all later tuples. -/
lemma pureLater_212 : pureLaterCheck ⟨212, by norm_num⟩ ⟨199, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 212 vanishes on every later zero tuple. -/
lemma off_212 (i : Fin N) (hji : ⟨212, by norm_num [N]⟩ < i) :
    psi ⟨212, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_212
  have hval : evalTerms (psiTerms ⟨212, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨199, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨212, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 213 has a zero factor on all later tuples. -/
lemma pureLater_213 : pureLaterCheck ⟨213, by norm_num⟩ ⟨197, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 213 vanishes on every later zero tuple. -/
lemma off_213 (i : Fin N) (hji : ⟨213, by norm_num [N]⟩ < i) :
    psi ⟨213, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_213
  have hval : evalTerms (psiTerms ⟨213, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨197, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨213, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 214 has a zero factor on all later tuples. -/
lemma pureLater_214 : pureLaterCheck ⟨214, by norm_num⟩ ⟨202, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 214 vanishes on every later zero tuple. -/
lemma off_214 (i : Fin N) (hji : ⟨214, by norm_num [N]⟩ < i) :
    psi ⟨214, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_214
  have hval : evalTerms (psiTerms ⟨214, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨202, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨214, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 215 has a zero factor on all later tuples. -/
lemma pureLater_215 : pureLaterCheck ⟨215, by norm_num⟩ ⟨207, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 215 vanishes on every later zero tuple. -/
lemma off_215 (i : Fin N) (hji : ⟨215, by norm_num [N]⟩ < i) :
    psi ⟨215, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_215
  have hval : evalTerms (psiTerms ⟨215, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨207, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨215, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 216 has a zero factor on all later tuples. -/
lemma pureLater_216 : pureLaterCheck ⟨216, by norm_num⟩ ⟨205, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 216 vanishes on every later zero tuple. -/
lemma off_216 (i : Fin N) (hji : ⟨216, by norm_num [N]⟩ < i) :
    psi ⟨216, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_216
  have hval : evalTerms (psiTerms ⟨216, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨205, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨216, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 217 has a zero factor on all later tuples. -/
lemma pureLater_217 : pureLaterCheck ⟨217, by norm_num⟩ ⟨204, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 217 vanishes on every later zero tuple. -/
lemma off_217 (i : Fin N) (hji : ⟨217, by norm_num [N]⟩ < i) :
    psi ⟨217, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_217
  have hval : evalTerms (psiTerms ⟨217, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨204, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨217, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 218 has a zero factor on all later tuples. -/
lemma pureLater_218 : pureLaterCheck ⟨218, by norm_num⟩ ⟨211, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 218 vanishes on every later zero tuple. -/
lemma off_218 (i : Fin N) (hji : ⟨218, by norm_num [N]⟩ < i) :
    psi ⟨218, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_218
  have hval : evalTerms (psiTerms ⟨218, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨211, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨218, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 219 has a zero factor on all later tuples. -/
lemma pureLater_219 : pureLaterCheck ⟨219, by norm_num⟩ ⟨210, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 219 vanishes on every later zero tuple. -/
lemma off_219 (i : Fin N) (hji : ⟨219, by norm_num [N]⟩ < i) :
    psi ⟨219, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_219
  have hval : evalTerms (psiTerms ⟨219, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨210, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨219, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 220 has a zero factor on all later tuples. -/
lemma pureLater_220 : pureLaterCheck ⟨220, by norm_num⟩ ⟨209, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 220 vanishes on every later zero tuple. -/
lemma off_220 (i : Fin N) (hji : ⟨220, by norm_num [N]⟩ < i) :
    psi ⟨220, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_220
  have hval : evalTerms (psiTerms ⟨220, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨209, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨220, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 221 has a zero factor on all later tuples. -/
lemma pureLater_221 : pureLaterCheck ⟨221, by norm_num⟩ ⟨208, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 221 vanishes on every later zero tuple. -/
lemma off_221 (i : Fin N) (hji : ⟨221, by norm_num [N]⟩ < i) :
    psi ⟨221, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_221
  have hval : evalTerms (psiTerms ⟨221, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨208, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨221, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 222 has a zero factor on all later tuples. -/
lemma pureLater_222 : pureLaterCheck ⟨222, by norm_num⟩ ⟨215, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 222 vanishes on every later zero tuple. -/
lemma off_222 (i : Fin N) (hji : ⟨222, by norm_num [N]⟩ < i) :
    psi ⟨222, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_222
  have hval : evalTerms (psiTerms ⟨222, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨215, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨222, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 223 has a zero factor on all later tuples. -/
lemma pureLater_223 : pureLaterCheck ⟨223, by norm_num⟩ ⟨213, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 223 vanishes on every later zero tuple. -/
lemma off_223 (i : Fin N) (hji : ⟨223, by norm_num [N]⟩ < i) :
    psi ⟨223, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_223
  have hval : evalTerms (psiTerms ⟨223, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨213, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨223, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

end Zpd.FzpdM2.ExamplesF3.FDense
