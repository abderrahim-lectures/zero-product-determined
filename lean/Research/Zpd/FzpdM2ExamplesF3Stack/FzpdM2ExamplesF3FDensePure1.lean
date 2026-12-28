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

/-- Singleton triangular form 96 has a zero factor on all later tuples. -/
lemma pureLater_96 : pureLaterCheck ⟨96, by norm_num⟩ ⟨12, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 96 vanishes on every later zero tuple. -/
lemma off_96 (i : Fin N) (hji : ⟨96, by norm_num [N]⟩ < i) :
    psi ⟨96, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_96
  have hval : evalTerms (psiTerms ⟨96, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨12, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨96, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 97 has a zero factor on all later tuples. -/
lemma pureLater_97 : pureLaterCheck ⟨97, by norm_num⟩ ⟨19, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 97 vanishes on every later zero tuple. -/
lemma off_97 (i : Fin N) (hji : ⟨97, by norm_num [N]⟩ < i) :
    psi ⟨97, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_97
  have hval : evalTerms (psiTerms ⟨97, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨19, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨97, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 98 has a zero factor on all later tuples. -/
lemma pureLater_98 : pureLaterCheck ⟨98, by norm_num⟩ ⟨17, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 98 vanishes on every later zero tuple. -/
lemma off_98 (i : Fin N) (hji : ⟨98, by norm_num [N]⟩ < i) :
    psi ⟨98, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_98
  have hval : evalTerms (psiTerms ⟨98, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨17, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨98, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 99 has a zero factor on all later tuples. -/
lemma pureLater_99 : pureLaterCheck ⟨99, by norm_num⟩ ⟨23, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 99 vanishes on every later zero tuple. -/
lemma off_99 (i : Fin N) (hji : ⟨99, by norm_num [N]⟩ < i) :
    psi ⟨99, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_99
  have hval : evalTerms (psiTerms ⟨99, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨23, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨99, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 100 has a zero factor on all later tuples. -/
lemma pureLater_100 : pureLaterCheck ⟨100, by norm_num⟩ ⟨22, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 100 vanishes on every later zero tuple. -/
lemma off_100 (i : Fin N) (hji : ⟨100, by norm_num [N]⟩ < i) :
    psi ⟨100, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_100
  have hval : evalTerms (psiTerms ⟨100, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨22, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨100, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 101 has a zero factor on all later tuples. -/
lemma pureLater_101 : pureLaterCheck ⟨101, by norm_num⟩ ⟨21, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 101 vanishes on every later zero tuple. -/
lemma off_101 (i : Fin N) (hji : ⟨101, by norm_num [N]⟩ < i) :
    psi ⟨101, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_101
  have hval : evalTerms (psiTerms ⟨101, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨21, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨101, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 102 has a zero factor on all later tuples. -/
lemma pureLater_102 : pureLaterCheck ⟨102, by norm_num⟩ ⟨20, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 102 vanishes on every later zero tuple. -/
lemma off_102 (i : Fin N) (hji : ⟨102, by norm_num [N]⟩ < i) :
    psi ⟨102, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_102
  have hval : evalTerms (psiTerms ⟨102, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨20, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨102, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 103 has a zero factor on all later tuples. -/
lemma pureLater_103 : pureLaterCheck ⟨103, by norm_num⟩ ⟨26, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 103 vanishes on every later zero tuple. -/
lemma off_103 (i : Fin N) (hji : ⟨103, by norm_num [N]⟩ < i) :
    psi ⟨103, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_103
  have hval : evalTerms (psiTerms ⟨103, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨26, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨103, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 104 has a zero factor on all later tuples. -/
lemma pureLater_104 : pureLaterCheck ⟨104, by norm_num⟩ ⟨24, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 104 vanishes on every later zero tuple. -/
lemma off_104 (i : Fin N) (hji : ⟨104, by norm_num [N]⟩ < i) :
    psi ⟨104, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_104
  have hval : evalTerms (psiTerms ⟨104, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨24, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨104, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 105 has a zero factor on all later tuples. -/
lemma pureLater_105 : pureLaterCheck ⟨105, by norm_num⟩ ⟨31, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 105 vanishes on every later zero tuple. -/
lemma off_105 (i : Fin N) (hji : ⟨105, by norm_num [N]⟩ < i) :
    psi ⟨105, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_105
  have hval : evalTerms (psiTerms ⟨105, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨31, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨105, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 106 has a zero factor on all later tuples. -/
lemma pureLater_106 : pureLaterCheck ⟨106, by norm_num⟩ ⟨30, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 106 vanishes on every later zero tuple. -/
lemma off_106 (i : Fin N) (hji : ⟨106, by norm_num [N]⟩ < i) :
    psi ⟨106, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_106
  have hval : evalTerms (psiTerms ⟨106, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨30, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨106, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 107 has a zero factor on all later tuples. -/
lemma pureLater_107 : pureLaterCheck ⟨107, by norm_num⟩ ⟨29, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 107 vanishes on every later zero tuple. -/
lemma off_107 (i : Fin N) (hji : ⟨107, by norm_num [N]⟩ < i) :
    psi ⟨107, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_107
  have hval : evalTerms (psiTerms ⟨107, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨29, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨107, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 108 has a zero factor on all later tuples. -/
lemma pureLater_108 : pureLaterCheck ⟨108, by norm_num⟩ ⟨28, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 108 vanishes on every later zero tuple. -/
lemma off_108 (i : Fin N) (hji : ⟨108, by norm_num [N]⟩ < i) :
    psi ⟨108, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_108
  have hval : evalTerms (psiTerms ⟨108, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨28, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨108, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 109 has a zero factor on all later tuples. -/
lemma pureLater_109 : pureLaterCheck ⟨109, by norm_num⟩ ⟨35, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 109 vanishes on every later zero tuple. -/
lemma off_109 (i : Fin N) (hji : ⟨109, by norm_num [N]⟩ < i) :
    psi ⟨109, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_109
  have hval : evalTerms (psiTerms ⟨109, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨35, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨109, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 110 has a zero factor on all later tuples. -/
lemma pureLater_110 : pureLaterCheck ⟨110, by norm_num⟩ ⟨34, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 110 vanishes on every later zero tuple. -/
lemma off_110 (i : Fin N) (hji : ⟨110, by norm_num [N]⟩ < i) :
    psi ⟨110, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_110
  have hval : evalTerms (psiTerms ⟨110, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨34, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨110, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 111 has a zero factor on all later tuples. -/
lemma pureLater_111 : pureLaterCheck ⟨111, by norm_num⟩ ⟨38, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 111 vanishes on every later zero tuple. -/
lemma off_111 (i : Fin N) (hji : ⟨111, by norm_num [N]⟩ < i) :
    psi ⟨111, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_111
  have hval : evalTerms (psiTerms ⟨111, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨38, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨111, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 112 has a zero factor on all later tuples. -/
lemma pureLater_112 : pureLaterCheck ⟨112, by norm_num⟩ ⟨37, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 112 vanishes on every later zero tuple. -/
lemma off_112 (i : Fin N) (hji : ⟨112, by norm_num [N]⟩ < i) :
    psi ⟨112, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_112
  have hval : evalTerms (psiTerms ⟨112, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨37, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨112, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 113 has a zero factor on all later tuples. -/
lemma pureLater_113 : pureLaterCheck ⟨113, by norm_num⟩ ⟨43, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 113 vanishes on every later zero tuple. -/
lemma off_113 (i : Fin N) (hji : ⟨113, by norm_num [N]⟩ < i) :
    psi ⟨113, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_113
  have hval : evalTerms (psiTerms ⟨113, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨43, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨113, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 114 has a zero factor on all later tuples. -/
lemma pureLater_114 : pureLaterCheck ⟨114, by norm_num⟩ ⟨42, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 114 vanishes on every later zero tuple. -/
lemma off_114 (i : Fin N) (hji : ⟨114, by norm_num [N]⟩ < i) :
    psi ⟨114, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_114
  have hval : evalTerms (psiTerms ⟨114, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨42, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨114, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 115 has a zero factor on all later tuples. -/
lemma pureLater_115 : pureLaterCheck ⟨115, by norm_num⟩ ⟨40, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 115 vanishes on every later zero tuple. -/
lemma off_115 (i : Fin N) (hji : ⟨115, by norm_num [N]⟩ < i) :
    psi ⟨115, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_115
  have hval : evalTerms (psiTerms ⟨115, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨40, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨115, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 116 has a zero factor on all later tuples. -/
lemma pureLater_116 : pureLaterCheck ⟨116, by norm_num⟩ ⟨47, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 116 vanishes on every later zero tuple. -/
lemma off_116 (i : Fin N) (hji : ⟨116, by norm_num [N]⟩ < i) :
    psi ⟨116, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_116
  have hval : evalTerms (psiTerms ⟨116, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨47, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨116, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 117 has a zero factor on all later tuples. -/
lemma pureLater_117 : pureLaterCheck ⟨117, by norm_num⟩ ⟨46, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 117 vanishes on every later zero tuple. -/
lemma off_117 (i : Fin N) (hji : ⟨117, by norm_num [N]⟩ < i) :
    psi ⟨117, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_117
  have hval : evalTerms (psiTerms ⟨117, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨46, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨117, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 118 has a zero factor on all later tuples. -/
lemma pureLater_118 : pureLaterCheck ⟨118, by norm_num⟩ ⟨45, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 118 vanishes on every later zero tuple. -/
lemma off_118 (i : Fin N) (hji : ⟨118, by norm_num [N]⟩ < i) :
    psi ⟨118, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_118
  have hval : evalTerms (psiTerms ⟨118, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨45, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨118, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 119 has a zero factor on all later tuples. -/
lemma pureLater_119 : pureLaterCheck ⟨119, by norm_num⟩ ⟨44, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 119 vanishes on every later zero tuple. -/
lemma off_119 (i : Fin N) (hji : ⟨119, by norm_num [N]⟩ < i) :
    psi ⟨119, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_119
  have hval : evalTerms (psiTerms ⟨119, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨44, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨119, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 120 has a zero factor on all later tuples. -/
lemma pureLater_120 : pureLaterCheck ⟨120, by norm_num⟩ ⟨51, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 120 vanishes on every later zero tuple. -/
lemma off_120 (i : Fin N) (hji : ⟨120, by norm_num [N]⟩ < i) :
    psi ⟨120, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_120
  have hval : evalTerms (psiTerms ⟨120, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨51, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨120, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 121 has a zero factor on all later tuples. -/
lemma pureLater_121 : pureLaterCheck ⟨121, by norm_num⟩ ⟨50, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 121 vanishes on every later zero tuple. -/
lemma off_121 (i : Fin N) (hji : ⟨121, by norm_num [N]⟩ < i) :
    psi ⟨121, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_121
  have hval : evalTerms (psiTerms ⟨121, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨50, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨121, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 122 has a zero factor on all later tuples. -/
lemma pureLater_122 : pureLaterCheck ⟨122, by norm_num⟩ ⟨48, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 122 vanishes on every later zero tuple. -/
lemma off_122 (i : Fin N) (hji : ⟨122, by norm_num [N]⟩ < i) :
    psi ⟨122, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_122
  have hval : evalTerms (psiTerms ⟨122, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨48, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨122, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 123 has a zero factor on all later tuples. -/
lemma pureLater_123 : pureLaterCheck ⟨123, by norm_num⟩ ⟨53, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 123 vanishes on every later zero tuple. -/
lemma off_123 (i : Fin N) (hji : ⟨123, by norm_num [N]⟩ < i) :
    psi ⟨123, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_123
  have hval : evalTerms (psiTerms ⟨123, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨53, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨123, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 124 has a zero factor on all later tuples. -/
lemma pureLater_124 : pureLaterCheck ⟨124, by norm_num⟩ ⟨58, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 124 vanishes on every later zero tuple. -/
lemma off_124 (i : Fin N) (hji : ⟨124, by norm_num [N]⟩ < i) :
    psi ⟨124, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_124
  have hval : evalTerms (psiTerms ⟨124, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨58, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨124, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 125 has a zero factor on all later tuples. -/
lemma pureLater_125 : pureLaterCheck ⟨125, by norm_num⟩ ⟨56, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 125 vanishes on every later zero tuple. -/
lemma off_125 (i : Fin N) (hji : ⟨125, by norm_num [N]⟩ < i) :
    psi ⟨125, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_125
  have hval : evalTerms (psiTerms ⟨125, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨56, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨125, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 126 has a zero factor on all later tuples. -/
lemma pureLater_126 : pureLaterCheck ⟨126, by norm_num⟩ ⟨63, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 126 vanishes on every later zero tuple. -/
lemma off_126 (i : Fin N) (hji : ⟨126, by norm_num [N]⟩ < i) :
    psi ⟨126, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_126
  have hval : evalTerms (psiTerms ⟨126, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨63, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨126, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 127 has a zero factor on all later tuples. -/
lemma pureLater_127 : pureLaterCheck ⟨127, by norm_num⟩ ⟨62, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 127 vanishes on every later zero tuple. -/
lemma off_127 (i : Fin N) (hji : ⟨127, by norm_num [N]⟩ < i) :
    psi ⟨127, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_127
  have hval : evalTerms (psiTerms ⟨127, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨62, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨127, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 128 has a zero factor on all later tuples. -/
lemma pureLater_128 : pureLaterCheck ⟨128, by norm_num⟩ ⟨61, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 128 vanishes on every later zero tuple. -/
lemma off_128 (i : Fin N) (hji : ⟨128, by norm_num [N]⟩ < i) :
    psi ⟨128, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_128
  have hval : evalTerms (psiTerms ⟨128, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨61, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨128, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 129 has a zero factor on all later tuples. -/
lemma pureLater_129 : pureLaterCheck ⟨129, by norm_num⟩ ⟨60, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 129 vanishes on every later zero tuple. -/
lemma off_129 (i : Fin N) (hji : ⟨129, by norm_num [N]⟩ < i) :
    psi ⟨129, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_129
  have hval : evalTerms (psiTerms ⟨129, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨60, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨129, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 130 has a zero factor on all later tuples. -/
lemma pureLater_130 : pureLaterCheck ⟨130, by norm_num⟩ ⟨67, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 130 vanishes on every later zero tuple. -/
lemma off_130 (i : Fin N) (hji : ⟨130, by norm_num [N]⟩ < i) :
    psi ⟨130, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_130
  have hval : evalTerms (psiTerms ⟨130, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨67, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨130, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 131 has a zero factor on all later tuples. -/
lemma pureLater_131 : pureLaterCheck ⟨131, by norm_num⟩ ⟨65, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 131 vanishes on every later zero tuple. -/
lemma off_131 (i : Fin N) (hji : ⟨131, by norm_num [N]⟩ < i) :
    psi ⟨131, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_131
  have hval : evalTerms (psiTerms ⟨131, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨65, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨131, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 132 has a zero factor on all later tuples. -/
lemma pureLater_132 : pureLaterCheck ⟨132, by norm_num⟩ ⟨71, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 132 vanishes on every later zero tuple. -/
lemma off_132 (i : Fin N) (hji : ⟨132, by norm_num [N]⟩ < i) :
    psi ⟨132, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_132
  have hval : evalTerms (psiTerms ⟨132, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨71, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨132, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 133 has a zero factor on all later tuples. -/
lemma pureLater_133 : pureLaterCheck ⟨133, by norm_num⟩ ⟨70, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 133 vanishes on every later zero tuple. -/
lemma off_133 (i : Fin N) (hji : ⟨133, by norm_num [N]⟩ < i) :
    psi ⟨133, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_133
  have hval : evalTerms (psiTerms ⟨133, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨70, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨133, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 134 has a zero factor on all later tuples. -/
lemma pureLater_134 : pureLaterCheck ⟨134, by norm_num⟩ ⟨69, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 134 vanishes on every later zero tuple. -/
lemma off_134 (i : Fin N) (hji : ⟨134, by norm_num [N]⟩ < i) :
    psi ⟨134, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_134
  have hval : evalTerms (psiTerms ⟨134, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨69, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨134, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 135 has a zero factor on all later tuples. -/
lemma pureLater_135 : pureLaterCheck ⟨135, by norm_num⟩ ⟨68, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 135 vanishes on every later zero tuple. -/
lemma off_135 (i : Fin N) (hji : ⟨135, by norm_num [N]⟩ < i) :
    psi ⟨135, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_135
  have hval : evalTerms (psiTerms ⟨135, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨68, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨135, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 136 has a zero factor on all later tuples. -/
lemma pureLater_136 : pureLaterCheck ⟨136, by norm_num⟩ ⟨73, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 136 vanishes on every later zero tuple. -/
lemma off_136 (i : Fin N) (hji : ⟨136, by norm_num [N]⟩ < i) :
    psi ⟨136, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_136
  have hval : evalTerms (psiTerms ⟨136, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨73, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨136, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 137 has a zero factor on all later tuples. -/
lemma pureLater_137 : pureLaterCheck ⟨137, by norm_num⟩ ⟨77, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 137 vanishes on every later zero tuple. -/
lemma off_137 (i : Fin N) (hji : ⟨137, by norm_num [N]⟩ < i) :
    psi ⟨137, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_137
  have hval : evalTerms (psiTerms ⟨137, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨77, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨137, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 138 has a zero factor on all later tuples. -/
lemma pureLater_138 : pureLaterCheck ⟨138, by norm_num⟩ ⟨83, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 138 vanishes on every later zero tuple. -/
lemma off_138 (i : Fin N) (hji : ⟨138, by norm_num [N]⟩ < i) :
    psi ⟨138, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_138
  have hval : evalTerms (psiTerms ⟨138, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨83, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨138, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 139 has a zero factor on all later tuples. -/
lemma pureLater_139 : pureLaterCheck ⟨139, by norm_num⟩ ⟨81, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 139 vanishes on every later zero tuple. -/
lemma off_139 (i : Fin N) (hji : ⟨139, by norm_num [N]⟩ < i) :
    psi ⟨139, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_139
  have hval : evalTerms (psiTerms ⟨139, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨81, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨139, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 140 has a zero factor on all later tuples. -/
lemma pureLater_140 : pureLaterCheck ⟨140, by norm_num⟩ ⟨80, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 140 vanishes on every later zero tuple. -/
lemma off_140 (i : Fin N) (hji : ⟨140, by norm_num [N]⟩ < i) :
    psi ⟨140, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_140
  have hval : evalTerms (psiTerms ⟨140, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨80, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨140, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 141 has a zero factor on all later tuples. -/
lemma pureLater_141 : pureLaterCheck ⟨141, by norm_num⟩ ⟨87, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 141 vanishes on every later zero tuple. -/
lemma off_141 (i : Fin N) (hji : ⟨141, by norm_num [N]⟩ < i) :
    psi ⟨141, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_141
  have hval : evalTerms (psiTerms ⟨141, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨87, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨141, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 142 has a zero factor on all later tuples. -/
lemma pureLater_142 : pureLaterCheck ⟨142, by norm_num⟩ ⟨86, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 142 vanishes on every later zero tuple. -/
lemma off_142 (i : Fin N) (hji : ⟨142, by norm_num [N]⟩ < i) :
    psi ⟨142, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_142
  have hval : evalTerms (psiTerms ⟨142, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨86, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨142, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 143 has a zero factor on all later tuples. -/
lemma pureLater_143 : pureLaterCheck ⟨143, by norm_num⟩ ⟨85, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 143 vanishes on every later zero tuple. -/
lemma off_143 (i : Fin N) (hji : ⟨143, by norm_num [N]⟩ < i) :
    psi ⟨143, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_143
  have hval : evalTerms (psiTerms ⟨143, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨85, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨143, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 144 has a zero factor on all later tuples. -/
lemma pureLater_144 : pureLaterCheck ⟨144, by norm_num⟩ ⟨84, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 144 vanishes on every later zero tuple. -/
lemma off_144 (i : Fin N) (hji : ⟨144, by norm_num [N]⟩ < i) :
    psi ⟨144, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_144
  have hval : evalTerms (psiTerms ⟨144, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨84, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨144, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 145 has a zero factor on all later tuples. -/
lemma pureLater_145 : pureLaterCheck ⟨145, by norm_num⟩ ⟨89, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 145 vanishes on every later zero tuple. -/
lemma off_145 (i : Fin N) (hji : ⟨145, by norm_num [N]⟩ < i) :
    psi ⟨145, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_145
  have hval : evalTerms (psiTerms ⟨145, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨89, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨145, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 146 has a zero factor on all later tuples. -/
lemma pureLater_146 : pureLaterCheck ⟨146, by norm_num⟩ ⟨88, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 146 vanishes on every later zero tuple. -/
lemma off_146 (i : Fin N) (hji : ⟨146, by norm_num [N]⟩ < i) :
    psi ⟨146, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_146
  have hval : evalTerms (psiTerms ⟨146, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨88, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨146, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 147 has a zero factor on all later tuples. -/
lemma pureLater_147 : pureLaterCheck ⟨147, by norm_num⟩ ⟨95, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 147 vanishes on every later zero tuple. -/
lemma off_147 (i : Fin N) (hji : ⟨147, by norm_num [N]⟩ < i) :
    psi ⟨147, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_147
  have hval : evalTerms (psiTerms ⟨147, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨95, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨147, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 148 has a zero factor on all later tuples. -/
lemma pureLater_148 : pureLaterCheck ⟨148, by norm_num⟩ ⟨94, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 148 vanishes on every later zero tuple. -/
lemma off_148 (i : Fin N) (hji : ⟨148, by norm_num [N]⟩ < i) :
    psi ⟨148, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_148
  have hval : evalTerms (psiTerms ⟨148, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨94, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨148, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 149 has a zero factor on all later tuples. -/
lemma pureLater_149 : pureLaterCheck ⟨149, by norm_num⟩ ⟨93, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 149 vanishes on every later zero tuple. -/
lemma off_149 (i : Fin N) (hji : ⟨149, by norm_num [N]⟩ < i) :
    psi ⟨149, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_149
  have hval : evalTerms (psiTerms ⟨149, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨93, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨149, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 150 has a zero factor on all later tuples. -/
lemma pureLater_150 : pureLaterCheck ⟨150, by norm_num⟩ ⟨92, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 150 vanishes on every later zero tuple. -/
lemma off_150 (i : Fin N) (hji : ⟨150, by norm_num [N]⟩ < i) :
    psi ⟨150, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_150
  have hval : evalTerms (psiTerms ⟨150, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨92, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨150, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 151 has a zero factor on all later tuples. -/
lemma pureLater_151 : pureLaterCheck ⟨151, by norm_num⟩ ⟨99, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 151 vanishes on every later zero tuple. -/
lemma off_151 (i : Fin N) (hji : ⟨151, by norm_num [N]⟩ < i) :
    psi ⟨151, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_151
  have hval : evalTerms (psiTerms ⟨151, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨99, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨151, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 152 has a zero factor on all later tuples. -/
lemma pureLater_152 : pureLaterCheck ⟨152, by norm_num⟩ ⟨97, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 152 vanishes on every later zero tuple. -/
lemma off_152 (i : Fin N) (hji : ⟨152, by norm_num [N]⟩ < i) :
    psi ⟨152, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_152
  have hval : evalTerms (psiTerms ⟨152, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨97, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨152, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 153 has a zero factor on all later tuples. -/
lemma pureLater_153 : pureLaterCheck ⟨153, by norm_num⟩ ⟨103, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 153 vanishes on every later zero tuple. -/
lemma off_153 (i : Fin N) (hji : ⟨153, by norm_num [N]⟩ < i) :
    psi ⟨153, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_153
  have hval : evalTerms (psiTerms ⟨153, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨103, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨153, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 154 has a zero factor on all later tuples. -/
lemma pureLater_154 : pureLaterCheck ⟨154, by norm_num⟩ ⟨102, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 154 vanishes on every later zero tuple. -/
lemma off_154 (i : Fin N) (hji : ⟨154, by norm_num [N]⟩ < i) :
    psi ⟨154, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_154
  have hval : evalTerms (psiTerms ⟨154, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨102, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨154, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 155 has a zero factor on all later tuples. -/
lemma pureLater_155 : pureLaterCheck ⟨155, by norm_num⟩ ⟨101, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 155 vanishes on every later zero tuple. -/
lemma off_155 (i : Fin N) (hji : ⟨155, by norm_num [N]⟩ < i) :
    psi ⟨155, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_155
  have hval : evalTerms (psiTerms ⟨155, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨101, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨155, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 156 has a zero factor on all later tuples. -/
lemma pureLater_156 : pureLaterCheck ⟨156, by norm_num⟩ ⟨100, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 156 vanishes on every later zero tuple. -/
lemma off_156 (i : Fin N) (hji : ⟨156, by norm_num [N]⟩ < i) :
    psi ⟨156, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_156
  have hval : evalTerms (psiTerms ⟨156, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨100, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨156, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 157 has a zero factor on all later tuples. -/
lemma pureLater_157 : pureLaterCheck ⟨157, by norm_num⟩ ⟨106, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 157 vanishes on every later zero tuple. -/
lemma off_157 (i : Fin N) (hji : ⟨157, by norm_num [N]⟩ < i) :
    psi ⟨157, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_157
  have hval : evalTerms (psiTerms ⟨157, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨106, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨157, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 158 has a zero factor on all later tuples. -/
lemma pureLater_158 : pureLaterCheck ⟨158, by norm_num⟩ ⟨104, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 158 vanishes on every later zero tuple. -/
lemma off_158 (i : Fin N) (hji : ⟨158, by norm_num [N]⟩ < i) :
    psi ⟨158, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_158
  have hval : evalTerms (psiTerms ⟨158, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨104, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨158, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

/-- Singleton triangular form 159 has a zero factor on all later tuples. -/
lemma pureLater_159 : pureLaterCheck ⟨159, by norm_num⟩ ⟨110, by norm_num⟩ = true := by
  with_unfolding_all rfl

/-- Singleton triangular form 159 vanishes on every later zero tuple. -/
lemma off_159 (i : Fin N) (hji : ⟨159, by norm_num [N]⟩ < i) :
    psi ⟨159, by norm_num [N]⟩ (Ztuple i) = 0 := by
  have hz := coordZero_of_pureLater hji pureLater_159
  have hval : evalTerms (psiTerms ⟨159, by norm_num [N]⟩) (Zcodes i) = 0 := by
    change evalTerms [(⟨110, by norm_num⟩, 1)] (Zcodes i) = 0
    exact evalTerms_single_eq_zero_of_coordZero _ _ _ hz
  change formOfTerms (psiTerms ⟨159, by norm_num [N]⟩) (fun s => matOfVec (Zcodes i s)) = 0
  rw [formOfTerms_apply_coded, hval]
  rfl

end Zpd.FzpdM2.ExamplesF3.FDense
