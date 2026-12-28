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

/-- Singleton triangular form 32 has a zero factor on all later tuples. -/
lemma pureLater_32 : pureLaterCheck ⟨32, by norm_num⟩ ⟨246, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 32 vanishes on every later zero tuple. -/
lemma off_32 (i : Fin N) (hji : ⟨32, by norm_num [N]⟩ < i) :
    psi ⟨32, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_32
  have hval : evalTerms (psiTerms ⟨32, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨246, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨32, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 33 has a zero factor on all later tuples. -/
lemma pureLater_33 : pureLaterCheck ⟨33, by norm_num⟩ ⟨214, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 33 vanishes on every later zero tuple. -/
lemma off_33 (i : Fin N) (hji : ⟨33, by norm_num [N]⟩ < i) :
    psi ⟨33, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_33
  have hval : evalTerms (psiTerms ⟨33, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨214, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨33, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 34 has a zero factor on all later tuples. -/
lemma pureLater_34 : pureLaterCheck ⟨34, by norm_num⟩ ⟨253, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 34 vanishes on every later zero tuple. -/
lemma off_34 (i : Fin N) (hji : ⟨34, by norm_num [N]⟩ < i) :
    psi ⟨34, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_34
  have hval : evalTerms (psiTerms ⟨34, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨253, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨34, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 35 has a zero factor on all later tuples. -/
lemma pureLater_35 : pureLaterCheck ⟨35, by norm_num⟩ ⟨57, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 35 vanishes on every later zero tuple. -/
lemma off_35 (i : Fin N) (hji : ⟨35, by norm_num [N]⟩ < i) :
    psi ⟨35, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_35
  have hval : evalTerms (psiTerms ⟨35, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨57, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨35, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 36 has a zero factor on all later tuples. -/
lemma pureLater_36 : pureLaterCheck ⟨36, by norm_num⟩ ⟨18, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 36 vanishes on every later zero tuple. -/
lemma off_36 (i : Fin N) (hji : ⟨36, by norm_num [N]⟩ < i) :
    psi ⟨36, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_36
  have hval : evalTerms (psiTerms ⟨36, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨18, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨36, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 37 has a zero factor on all later tuples. -/
lemma pureLater_37 : pureLaterCheck ⟨37, by norm_num⟩ ⟨121, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 37 vanishes on every later zero tuple. -/
lemma off_37 (i : Fin N) (hji : ⟨37, by norm_num [N]⟩ < i) :
    psi ⟨37, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_37
  have hval : evalTerms (psiTerms ⟨37, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨121, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨37, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 38 has a zero factor on all later tuples. -/
lemma pureLater_38 : pureLaterCheck ⟨38, by norm_num⟩ ⟨150, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 38 vanishes on every later zero tuple. -/
lemma off_38 (i : Fin N) (hji : ⟨38, by norm_num [N]⟩ < i) :
    psi ⟨38, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_38
  have hval : evalTerms (psiTerms ⟨38, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨150, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨38, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 39 has a zero factor on all later tuples. -/
lemma pureLater_39 : pureLaterCheck ⟨39, by norm_num⟩ ⟨148, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 39 vanishes on every later zero tuple. -/
lemma off_39 (i : Fin N) (hji : ⟨39, by norm_num [N]⟩ < i) :
    psi ⟨39, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_39
  have hval : evalTerms (psiTerms ⟨39, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨148, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨39, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 40 has a zero factor on all later tuples. -/
lemma pureLater_40 : pureLaterCheck ⟨40, by norm_num⟩ ⟨223, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 40 vanishes on every later zero tuple. -/
lemma off_40 (i : Fin N) (hji : ⟨40, by norm_num [N]⟩ < i) :
    psi ⟨40, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_40
  have hval : evalTerms (psiTerms ⟨40, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨223, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨40, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 41 has a zero factor on all later tuples. -/
lemma pureLater_41 : pureLaterCheck ⟨41, by norm_num⟩ ⟨222, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 41 vanishes on every later zero tuple. -/
lemma off_41 (i : Fin N) (hji : ⟨41, by norm_num [N]⟩ < i) :
    psi ⟨41, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_41
  have hval : evalTerms (psiTerms ⟨41, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨222, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨41, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 42 has a zero factor on all later tuples. -/
lemma pureLater_42 : pureLaterCheck ⟨42, by norm_num⟩ ⟨25, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 42 vanishes on every later zero tuple. -/
lemma off_42 (i : Fin N) (hji : ⟨42, by norm_num [N]⟩ < i) :
    psi ⟨42, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_42
  have hval : evalTerms (psiTerms ⟨42, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨25, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨42, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 43 has a zero factor on all later tuples. -/
lemma pureLater_43 : pureLaterCheck ⟨43, by norm_num⟩ ⟨90, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 43 vanishes on every later zero tuple. -/
lemma off_43 (i : Fin N) (hji : ⟨43, by norm_num [N]⟩ < i) :
    psi ⟨43, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_43
  have hval : evalTerms (psiTerms ⟨43, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨90, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨43, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 44 has a zero factor on all later tuples. -/
lemma pureLater_44 : pureLaterCheck ⟨44, by norm_num⟩ ⟨239, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 44 vanishes on every later zero tuple. -/
lemma off_44 (i : Fin N) (hji : ⟨44, by norm_num [N]⟩ < i) :
    psi ⟨44, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_44
  have hval : evalTerms (psiTerms ⟨44, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨239, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨44, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 45 has a zero factor on all later tuples. -/
lemma pureLater_45 : pureLaterCheck ⟨45, by norm_num⟩ ⟨230, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 45 vanishes on every later zero tuple. -/
lemma off_45 (i : Fin N) (hji : ⟨45, by norm_num [N]⟩ < i) :
    psi ⟨45, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_45
  have hval : evalTerms (psiTerms ⟨45, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨230, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨45, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 46 has a zero factor on all later tuples. -/
lemma pureLater_46 : pureLaterCheck ⟨46, by norm_num⟩ ⟨228, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 46 vanishes on every later zero tuple. -/
lemma off_46 (i : Fin N) (hji : ⟨46, by norm_num [N]⟩ < i) :
    psi ⟨46, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_46
  have hval : evalTerms (psiTerms ⟨46, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨228, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨46, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 47 has a zero factor on all later tuples. -/
lemma pureLater_47 : pureLaterCheck ⟨47, by norm_num⟩ ⟨2, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 47 vanishes on every later zero tuple. -/
lemma off_47 (i : Fin N) (hji : ⟨47, by norm_num [N]⟩ < i) :
    psi ⟨47, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_47
  have hval : evalTerms (psiTerms ⟨47, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨2, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨47, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 48 has a zero factor on all later tuples. -/
lemma pureLater_48 : pureLaterCheck ⟨48, by norm_num⟩ ⟨196, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 48 vanishes on every later zero tuple. -/
lemma off_48 (i : Fin N) (hji : ⟨48, by norm_num [N]⟩ < i) :
    psi ⟨48, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_48
  have hval : evalTerms (psiTerms ⟨48, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨196, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨48, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 49 has a zero factor on all later tuples. -/
lemma pureLater_49 : pureLaterCheck ⟨49, by norm_num⟩ ⟨96, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 49 vanishes on every later zero tuple. -/
lemma off_49 (i : Fin N) (hji : ⟨49, by norm_num [N]⟩ < i) :
    psi ⟨49, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_49
  have hval : evalTerms (psiTerms ⟨49, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨96, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨49, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 50 has a zero factor on all later tuples. -/
lemma pureLater_50 : pureLaterCheck ⟨50, by norm_num⟩ ⟨82, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 50 vanishes on every later zero tuple. -/
lemma off_50 (i : Fin N) (hji : ⟨50, by norm_num [N]⟩ < i) :
    psi ⟨50, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_50
  have hval : evalTerms (psiTerms ⟨50, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨82, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨50, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 51 has a zero factor on all later tuples. -/
lemma pureLater_51 : pureLaterCheck ⟨51, by norm_num⟩ ⟨32, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 51 vanishes on every later zero tuple. -/
lemma off_51 (i : Fin N) (hji : ⟨51, by norm_num [N]⟩ < i) :
    psi ⟨51, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_51
  have hval : evalTerms (psiTerms ⟨51, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨32, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨51, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 52 has a zero factor on all later tuples. -/
lemma pureLater_52 : pureLaterCheck ⟨52, by norm_num⟩ ⟨9, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 52 vanishes on every later zero tuple. -/
lemma off_52 (i : Fin N) (hji : ⟨52, by norm_num [N]⟩ < i) :
    psi ⟨52, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_52
  have hval : evalTerms (psiTerms ⟨52, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨9, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨52, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 53 has a zero factor on all later tuples. -/
lemma pureLater_53 : pureLaterCheck ⟨53, by norm_num⟩ ⟨98, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 53 vanishes on every later zero tuple. -/
lemma off_53 (i : Fin N) (hji : ⟨53, by norm_num [N]⟩ < i) :
    psi ⟨53, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_53
  have hval : evalTerms (psiTerms ⟨53, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨98, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨53, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 54 has a zero factor on all later tuples. -/
lemma pureLater_54 : pureLaterCheck ⟨54, by norm_num⟩ ⟨165, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 54 vanishes on every later zero tuple. -/
lemma off_54 (i : Fin N) (hji : ⟨54, by norm_num [N]⟩ < i) :
    psi ⟨54, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_54
  have hval : evalTerms (psiTerms ⟨54, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨165, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨54, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 55 has a zero factor on all later tuples. -/
lemma pureLater_55 : pureLaterCheck ⟨55, by norm_num⟩ ⟨164, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 55 vanishes on every later zero tuple. -/
lemma off_55 (i : Fin N) (hji : ⟨55, by norm_num [N]⟩ < i) :
    psi ⟨55, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_55
  have hval : evalTerms (psiTerms ⟨55, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨164, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨55, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 56 has a zero factor on all later tuples. -/
lemma pureLater_56 : pureLaterCheck ⟨56, by norm_num⟩ ⟨66, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 56 vanishes on every later zero tuple. -/
lemma off_56 (i : Fin N) (hji : ⟨56, by norm_num [N]⟩ < i) :
    psi ⟨56, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_56
  have hval : evalTerms (psiTerms ⟨56, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨66, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨56, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 57 has a zero factor on all later tuples. -/
lemma pureLater_57 : pureLaterCheck ⟨57, by norm_num⟩ ⟨141, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 57 vanishes on every later zero tuple. -/
lemma off_57 (i : Fin N) (hji : ⟨57, by norm_num [N]⟩ < i) :
    psi ⟨57, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_57
  have hval : evalTerms (psiTerms ⟨57, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨141, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨57, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 58 has a zero factor on all later tuples. -/
lemma pureLater_58 : pureLaterCheck ⟨58, by norm_num⟩ ⟨41, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 58 vanishes on every later zero tuple. -/
lemma off_58 (i : Fin N) (hji : ⟨58, by norm_num [N]⟩ < i) :
    psi ⟨58, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_58
  have hval : evalTerms (psiTerms ⟨58, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨41, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨58, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 59 has a zero factor on all later tuples. -/
lemma pureLater_59 : pureLaterCheck ⟨59, by norm_num⟩ ⟨33, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 59 vanishes on every later zero tuple. -/
lemma off_59 (i : Fin N) (hji : ⟨59, by norm_num [N]⟩ < i) :
    psi ⟨59, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_59
  have hval : evalTerms (psiTerms ⟨59, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨33, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨59, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 60 has a zero factor on all later tuples. -/
lemma pureLater_60 : pureLaterCheck ⟨60, by norm_num⟩ ⟨134, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 60 vanishes on every later zero tuple. -/
lemma off_60 (i : Fin N) (hji : ⟨60, by norm_num [N]⟩ < i) :
    psi ⟨60, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_60
  have hval : evalTerms (psiTerms ⟨60, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨134, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨60, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 61 has a zero factor on all later tuples. -/
lemma pureLater_61 : pureLaterCheck ⟨61, by norm_num⟩ ⟨16, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 61 vanishes on every later zero tuple. -/
lemma off_61 (i : Fin N) (hji : ⟨61, by norm_num [N]⟩ < i) :
    psi ⟨61, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_61
  have hval : evalTerms (psiTerms ⟨61, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨16, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨61, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 62 has a zero factor on all later tuples. -/
lemma pureLater_62 : pureLaterCheck ⟨62, by norm_num⟩ ⟨72, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 62 vanishes on every later zero tuple. -/
lemma off_62 (i : Fin N) (hji : ⟨62, by norm_num [N]⟩ < i) :
    psi ⟨62, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_62
  have hval : evalTerms (psiTerms ⟨62, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨72, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨62, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 63 has a zero factor on all later tuples. -/
lemma pureLater_63 : pureLaterCheck ⟨63, by norm_num⟩ ⟨132, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 63 vanishes on every later zero tuple. -/
lemma off_63 (i : Fin N) (hji : ⟨63, by norm_num [N]⟩ < i) :
    psi ⟨63, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_63
  have hval : evalTerms (psiTerms ⟨63, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨132, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨63, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 64 has a zero factor on all later tuples. -/
lemma pureLater_64 : pureLaterCheck ⟨64, by norm_num⟩ ⟨64, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 64 vanishes on every later zero tuple. -/
lemma off_64 (i : Fin N) (hji : ⟨64, by norm_num [N]⟩ < i) :
    psi ⟨64, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_64
  have hval : evalTerms (psiTerms ⟨64, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨64, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨64, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 65 has a zero factor on all later tuples. -/
lemma pureLater_65 : pureLaterCheck ⟨65, by norm_num⟩ ⟨59, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 65 vanishes on every later zero tuple. -/
lemma off_65 (i : Fin N) (hji : ⟨65, by norm_num [N]⟩ < i) :
    psi ⟨65, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_65
  have hval : evalTerms (psiTerms ⟨65, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨59, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨65, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 66 has a zero factor on all later tuples. -/
lemma pureLater_66 : pureLaterCheck ⟨66, by norm_num⟩ ⟨1, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 66 vanishes on every later zero tuple. -/
lemma off_66 (i : Fin N) (hji : ⟨66, by norm_num [N]⟩ < i) :
    psi ⟨66, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_66
  have hval : evalTerms (psiTerms ⟨66, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨1, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨66, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 67 has a zero factor on all later tuples. -/
lemma pureLater_67 : pureLaterCheck ⟨67, by norm_num⟩ ⟨6, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 67 vanishes on every later zero tuple. -/
lemma off_67 (i : Fin N) (hji : ⟨67, by norm_num [N]⟩ < i) :
    psi ⟨67, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_67
  have hval : evalTerms (psiTerms ⟨67, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨6, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨67, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 68 has a zero factor on all later tuples. -/
lemma pureLater_68 : pureLaterCheck ⟨68, by norm_num⟩ ⟨4, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 68 vanishes on every later zero tuple. -/
lemma off_68 (i : Fin N) (hji : ⟨68, by norm_num [N]⟩ < i) :
    psi ⟨68, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_68
  have hval : evalTerms (psiTerms ⟨68, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨4, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨68, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 69 has a zero factor on all later tuples. -/
lemma pureLater_69 : pureLaterCheck ⟨69, by norm_num⟩ ⟨36, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 69 vanishes on every later zero tuple. -/
lemma off_69 (i : Fin N) (hji : ⟨69, by norm_num [N]⟩ < i) :
    psi ⟨69, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_69
  have hval : evalTerms (psiTerms ⟨69, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨36, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨69, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 70 has a zero factor on all later tuples. -/
lemma pureLater_70 : pureLaterCheck ⟨70, by norm_num⟩ ⟨52, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 70 vanishes on every later zero tuple. -/
lemma off_70 (i : Fin N) (hji : ⟨70, by norm_num [N]⟩ < i) :
    psi ⟨70, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_70
  have hval : evalTerms (psiTerms ⟨70, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨52, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨70, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 71 has a zero factor on all later tuples. -/
lemma pureLater_71 : pureLaterCheck ⟨71, by norm_num⟩ ⟨74, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 71 vanishes on every later zero tuple. -/
lemma off_71 (i : Fin N) (hji : ⟨71, by norm_num [N]⟩ < i) :
    psi ⟨71, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_71
  have hval : evalTerms (psiTerms ⟨71, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨74, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨71, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 72 has a zero factor on all later tuples. -/
lemma pureLater_72 : pureLaterCheck ⟨72, by norm_num⟩ ⟨78, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 72 vanishes on every later zero tuple. -/
lemma off_72 (i : Fin N) (hji : ⟨72, by norm_num [N]⟩ < i) :
    psi ⟨72, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_72
  have hval : evalTerms (psiTerms ⟨72, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨78, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨72, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 73 has a zero factor on all later tuples. -/
lemma pureLater_73 : pureLaterCheck ⟨73, by norm_num⟩ ⟨76, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 73 vanishes on every later zero tuple. -/
lemma off_73 (i : Fin N) (hji : ⟨73, by norm_num [N]⟩ < i) :
    psi ⟨73, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_73
  have hval : evalTerms (psiTerms ⟨73, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨76, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨73, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 74 has a zero factor on all later tuples. -/
lemma pureLater_74 : pureLaterCheck ⟨74, by norm_num⟩ ⟨108, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 74 vanishes on every later zero tuple. -/
lemma off_74 (i : Fin N) (hji : ⟨74, by norm_num [N]⟩ < i) :
    psi ⟨74, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_74
  have hval : evalTerms (psiTerms ⟨74, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨108, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨74, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 75 has a zero factor on all later tuples. -/
lemma pureLater_75 : pureLaterCheck ⟨75, by norm_num⟩ ⟨124, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 75 vanishes on every later zero tuple. -/
lemma off_75 (i : Fin N) (hji : ⟨75, by norm_num [N]⟩ < i) :
    psi ⟨75, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_75
  have hval : evalTerms (psiTerms ⟨75, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨124, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨75, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 76 has a zero factor on all later tuples. -/
lemma pureLater_76 : pureLaterCheck ⟨76, by norm_num⟩ ⟨129, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 76 vanishes on every later zero tuple. -/
lemma off_76 (i : Fin N) (hji : ⟨76, by norm_num [N]⟩ < i) :
    psi ⟨76, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_76
  have hval : evalTerms (psiTerms ⟨76, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨129, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨76, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 77 has a zero factor on all later tuples. -/
lemma pureLater_77 : pureLaterCheck ⟨77, by norm_num⟩ ⟨133, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 77 vanishes on every later zero tuple. -/
lemma off_77 (i : Fin N) (hji : ⟨77, by norm_num [N]⟩ < i) :
    psi ⟨77, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_77
  have hval : evalTerms (psiTerms ⟨77, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨133, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨77, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 78 has a zero factor on all later tuples. -/
lemma pureLater_78 : pureLaterCheck ⟨78, by norm_num⟩ ⟨128, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 78 vanishes on every later zero tuple. -/
lemma off_78 (i : Fin N) (hji : ⟨78, by norm_num [N]⟩ < i) :
    psi ⟨78, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_78
  have hval : evalTerms (psiTerms ⟨78, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨128, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨78, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 79 has a zero factor on all later tuples. -/
lemma pureLater_79 : pureLaterCheck ⟨79, by norm_num⟩ ⟨144, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 79 vanishes on every later zero tuple. -/
lemma off_79 (i : Fin N) (hji : ⟨79, by norm_num [N]⟩ < i) :
    psi ⟨79, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_79
  have hval : evalTerms (psiTerms ⟨79, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨144, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨79, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 80 has a zero factor on all later tuples. -/
lemma pureLater_80 : pureLaterCheck ⟨80, by norm_num⟩ ⟨191, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 80 vanishes on every later zero tuple. -/
lemma off_80 (i : Fin N) (hji : ⟨80, by norm_num [N]⟩ < i) :
    psi ⟨80, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_80
  have hval : evalTerms (psiTerms ⟨80, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨191, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨80, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 81 has a zero factor on all later tuples. -/
lemma pureLater_81 : pureLaterCheck ⟨81, by norm_num⟩ ⟨176, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 81 vanishes on every later zero tuple. -/
lemma off_81 (i : Fin N) (hji : ⟨81, by norm_num [N]⟩ < i) :
    psi ⟨81, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_81
  have hval : evalTerms (psiTerms ⟨81, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨176, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨81, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 82 has a zero factor on all later tuples. -/
lemma pureLater_82 : pureLaterCheck ⟨82, by norm_num⟩ ⟨201, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 82 vanishes on every later zero tuple. -/
lemma off_82 (i : Fin N) (hji : ⟨82, by norm_num [N]⟩ < i) :
    psi ⟨82, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_82
  have hval : evalTerms (psiTerms ⟨82, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨201, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨82, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 83 has a zero factor on all later tuples. -/
lemma pureLater_83 : pureLaterCheck ⟨83, by norm_num⟩ ⟨206, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 83 vanishes on every later zero tuple. -/
lemma off_83 (i : Fin N) (hji : ⟨83, by norm_num [N]⟩ < i) :
    psi ⟨83, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_83
  have hval : evalTerms (psiTerms ⟨83, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨206, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨83, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 84 has a zero factor on all later tuples. -/
lemma pureLater_84 : pureLaterCheck ⟨84, by norm_num⟩ ⟨200, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 84 vanishes on every later zero tuple. -/
lemma off_84 (i : Fin N) (hji : ⟨84, by norm_num [N]⟩ < i) :
    psi ⟨84, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_84
  have hval : evalTerms (psiTerms ⟨84, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨200, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨84, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 85 has a zero factor on all later tuples. -/
lemma pureLater_85 : pureLaterCheck ⟨85, by norm_num⟩ ⟨216, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 85 vanishes on every later zero tuple. -/
lemma off_85 (i : Fin N) (hji : ⟨85, by norm_num [N]⟩ < i) :
    psi ⟨85, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_85
  have hval : evalTerms (psiTerms ⟨85, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨216, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨85, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 86 has a zero factor on all later tuples. -/
lemma pureLater_86 : pureLaterCheck ⟨86, by norm_num⟩ ⟨248, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 86 vanishes on every later zero tuple. -/
lemma off_86 (i : Fin N) (hji : ⟨86, by norm_num [N]⟩ < i) :
    psi ⟨86, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_86
  have hval : evalTerms (psiTerms ⟨86, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨248, by norm_num⟩, 2)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨86, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 87 has a zero factor on all later tuples. -/
lemma pureLater_87 : pureLaterCheck ⟨87, by norm_num⟩ ⟨3, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 87 vanishes on every later zero tuple. -/
lemma off_87 (i : Fin N) (hji : ⟨87, by norm_num [N]⟩ < i) :
    psi ⟨87, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_87
  have hval : evalTerms (psiTerms ⟨87, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨3, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨87, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 88 has a zero factor on all later tuples. -/
lemma pureLater_88 : pureLaterCheck ⟨88, by norm_num⟩ ⟨0, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 88 vanishes on every later zero tuple. -/
lemma off_88 (i : Fin N) (hji : ⟨88, by norm_num [N]⟩ < i) :
    psi ⟨88, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_88
  have hval : evalTerms (psiTerms ⟨88, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨0, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨88, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 89 has a zero factor on all later tuples. -/
lemma pureLater_89 : pureLaterCheck ⟨89, by norm_num⟩ ⟨5, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 89 vanishes on every later zero tuple. -/
lemma off_89 (i : Fin N) (hji : ⟨89, by norm_num [N]⟩ < i) :
    psi ⟨89, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_89
  have hval : evalTerms (psiTerms ⟨89, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨5, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨89, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 90 has a zero factor on all later tuples. -/
lemma pureLater_90 : pureLaterCheck ⟨90, by norm_num⟩ ⟨11, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 90 vanishes on every later zero tuple. -/
lemma off_90 (i : Fin N) (hji : ⟨90, by norm_num [N]⟩ < i) :
    psi ⟨90, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_90
  have hval : evalTerms (psiTerms ⟨90, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨11, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨90, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 91 has a zero factor on all later tuples. -/
lemma pureLater_91 : pureLaterCheck ⟨91, by norm_num⟩ ⟨10, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 91 vanishes on every later zero tuple. -/
lemma off_91 (i : Fin N) (hji : ⟨91, by norm_num [N]⟩ < i) :
    psi ⟨91, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_91
  have hval : evalTerms (psiTerms ⟨91, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨10, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨91, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 92 has a zero factor on all later tuples. -/
lemma pureLater_92 : pureLaterCheck ⟨92, by norm_num⟩ ⟨8, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 92 vanishes on every later zero tuple. -/
lemma off_92 (i : Fin N) (hji : ⟨92, by norm_num [N]⟩ < i) :
    psi ⟨92, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_92
  have hval : evalTerms (psiTerms ⟨92, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨8, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨92, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 93 has a zero factor on all later tuples. -/
lemma pureLater_93 : pureLaterCheck ⟨93, by norm_num⟩ ⟨15, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 93 vanishes on every later zero tuple. -/
lemma off_93 (i : Fin N) (hji : ⟨93, by norm_num [N]⟩ < i) :
    psi ⟨93, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_93
  have hval : evalTerms (psiTerms ⟨93, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨15, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨93, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 94 has a zero factor on all later tuples. -/
lemma pureLater_94 : pureLaterCheck ⟨94, by norm_num⟩ ⟨14, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 94 vanishes on every later zero tuple. -/
lemma off_94 (i : Fin N) (hji : ⟨94, by norm_num [N]⟩ < i) :
    psi ⟨94, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_94
  have hval : evalTerms (psiTerms ⟨94, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨14, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨94, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 95 has a zero factor on all later tuples. -/
lemma pureLater_95 : pureLaterCheck ⟨95, by norm_num⟩ ⟨13, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 95 vanishes on every later zero tuple. -/
lemma off_95 (i : Fin N) (hji : ⟨95, by norm_num [N]⟩ < i) :
    psi ⟨95, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_95
  have hval : evalTerms (psiTerms ⟨95, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨13, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨95, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

end Zpd.FzpdM2.ExamplesF3.FDense
