import Research.Zpd.FzpdM2F2CensusTriBaseM10

open scoped BigOperators
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace Zpd.FZPDM2.F2CensusM10

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperBits
open Zpd.FZPDM2.OrbitDeg3

/-! Representative `6`: image rank 3, 61 triangular zero certificates. -/
def z0_1 : Fin 61 → Nat := ![
    1, 4, 2, 8, 3, 4, 2, 8, 1, 12, 2, 8,
    1, 12, 2, 8, 1, 4, 2, 8, 1, 4, 1, 4,
    10, 10, 2, 1, 4, 2, 8, 8, 1, 4, 2, 8,
    3, 12, 2, 8, 1, 6, 2, 8, 3, 4, 2, 8,
    1, 4, 2, 8, 1, 4, 1, 4, 10, 2, 1, 4,
    8
  ]

def z1_1 : Fin 61 → Nat := ![
    1, 5, 1, 1, 4, 4, 4, 4, 10, 2, 2, 2,
    8, 8, 8, 8, 1, 1, 1, 5, 4, 4, 2, 2,
    6, 12, 10, 8, 8, 8, 12, 4, 9, 1, 1, 1,
    4, 4, 4, 4, 2, 10, 2, 2, 8, 8, 8, 8,
    1, 1, 9, 1, 4, 4, 2, 2, 10, 2, 8, 8,
    8
  ]

def z2_1 : Fin 61 → Nat := ![
    1, 3, 1, 1, 5, 1, 1, 1, 3, 5, 1, 1,
    1, 5, 1, 1, 4, 4, 4, 12, 4, 4, 4, 4,
    12, 4, 12, 4, 4, 4, 12, 4, 2, 2, 2, 2,
    10, 10, 2, 2, 2, 10, 2, 2, 10, 2, 2, 2,
    8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
    8
  ]

def piv_1 : Fin 61 → Fin 64 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨17, by norm_num⟩, ⟨18, by norm_num⟩, ⟨19, by norm_num⟩, ⟨20, by norm_num⟩, ⟨21, by norm_num⟩, ⟨24, by norm_num⟩, ⟨25, by norm_num⟩, ⟨27, by norm_num⟩, ⟨22, by norm_num⟩, ⟨26, by norm_num⟩, ⟨28, by norm_num⟩, ⟨29, by norm_num⟩, ⟨30, by norm_num⟩, ⟨31, by norm_num⟩, ⟨23, by norm_num⟩, ⟨32, by norm_num⟩, ⟨33, by norm_num⟩, ⟨34, by norm_num⟩, ⟨35, by norm_num⟩, ⟨36, by norm_num⟩, ⟨37, by norm_num⟩, ⟨38, by norm_num⟩, ⟨39, by norm_num⟩, ⟨40, by norm_num⟩, ⟨41, by norm_num⟩, ⟨42, by norm_num⟩, ⟨43, by norm_num⟩, ⟨44, by norm_num⟩, ⟨45, by norm_num⟩, ⟨46, by norm_num⟩, ⟨47, by norm_num⟩, ⟨48, by norm_num⟩, ⟨49, by norm_num⟩, ⟨50, by norm_num⟩, ⟨51, by norm_num⟩, ⟨52, by norm_num⟩, ⟨53, by norm_num⟩, ⟨56, by norm_num⟩, ⟨57, by norm_num⟩, ⟨59, by norm_num⟩, ⟨58, by norm_num⟩, ⟨60, by norm_num⟩, ⟨61, by norm_num⟩, ⟨63, by norm_num⟩]

lemma zeroCheck_1_true : zeroCheckN coeff1 z0_1 z1_1 z2_1 = true := by rfl
lemma triCheck_1_true : triCheckN z0_1 z1_1 z2_1 piv_1 = true := by rfl

lemma coeff_ne_zero_1 {F : Type*} [Field F] [CharP F 2] :
    coeffOfBits (F := F) coeff1 ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  norm_num [coeffOfBits, bitF, coeff1] at h1

lemma rf_1 {F : Type*} [Field F] [CharP F 2] :
    Zpd.FZPDM2.rf (Zpd.FZPDM2.toML3
      (Zpd.FzpdM2.coeffP3 (coeffOfBits (F := F) coeff1))) = 3 := by
  apply (Zpd.FZPDM2.PaperDeg3.paper_lem_image_rank F _ (coeff_ne_zero_1 (F := F))).1
  constructor
  · norm_num [Cplus, coeffOfBits, bitF, coeff1]
  · norm_num [Cminus, coeffOfBits, bitF, coeff1] <;> reduce_mod_char!

/-- Positivity of positive representative `1`. -/
theorem positive_1 {F : Type*} [Field F] [CharP F 2] :
    IsFZPD3 (coeffOfBits (F := F) coeff1) := by
  have hspec := triangular_of_triCheckN (z0 := z0_1) (z1 := z1_1)
    (z2 := z2_1) (piv := piv_1) triCheck_1_true
  have hzero : ∀ j : Fin 61, evalBit3 coeff1
      (Zpd.FZPDM2.ExtensionCert.ZOfN z0_1 z1_1 z2_1 j) = zeroBit :=
    evalBit3_eq_zero_of_zeroCheckN zeroCheck_1_true
  apply certifiedPositiveTri (F := F) coeff1 z0_1 z1_1 z2_1 piv_1
    hzero hspec.2 hspec.1
  rw [rf_1]

end Zpd.FZPDM2.F2CensusM10
