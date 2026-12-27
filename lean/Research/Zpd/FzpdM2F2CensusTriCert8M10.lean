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

/-! Representative `31`: image rank 4, 60 triangular zero certificates. -/
def z0_8 : Fin 60 → Nat := ![
    1, 4, 2, 8, 1, 2, 12, 4, 1, 12, 2, 8,
    1, 4, 10, 8, 1, 2, 12, 4, 1, 4, 15, 6,
    10, 2, 5, 4, 10, 2, 8, 8, 1, 6, 2, 8,
    3, 10, 12, 4, 4, 2, 8, 4, 2, 9, 1, 1,
    15, 4, 3, 1, 8, 1, 4, 8, 2, 8, 1, 2
  ]

def z1_8 : Fin 60 → Nat := ![
    15, 1, 1, 1, 4, 12, 6, 4, 2, 10, 2, 2,
    8, 8, 8, 8, 9, 1, 1, 1, 4, 4, 10, 10,
    6, 2, 8, 8, 12, 4, 4, 8, 1, 15, 1, 9,
    6, 12, 6, 4, 2, 2, 2, 8, 8, 8, 10, 2,
    15, 9, 3, 1, 1, 4, 4, 4, 2, 2, 8, 8
  ]

def z2_8 : Fin 60 → Nat := ![
    15, 1, 9, 1, 1, 15, 5, 1, 1, 5, 1, 1,
    1, 9, 3, 1, 4, 4, 12, 4, 4, 4, 4, 12,
    12, 4, 12, 4, 6, 4, 4, 4, 2, 10, 2, 2,
    10, 10, 10, 2, 2, 2, 2, 2, 2, 2, 10, 2,
    8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8
  ]

def piv_8 : Fin 60 → Fin 64 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨5, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨19, by norm_num⟩, ⟨17, by norm_num⟩, ⟨20, by norm_num⟩, ⟨21, by norm_num⟩, ⟨24, by norm_num⟩, ⟨25, by norm_num⟩, ⟨27, by norm_num⟩, ⟨26, by norm_num⟩, ⟨28, by norm_num⟩, ⟨29, by norm_num⟩, ⟨30, by norm_num⟩, ⟨22, by norm_num⟩, ⟨23, by norm_num⟩, ⟨31, by norm_num⟩, ⟨32, by norm_num⟩, ⟨33, by norm_num⟩, ⟨34, by norm_num⟩, ⟨35, by norm_num⟩, ⟨36, by norm_num⟩, ⟨38, by norm_num⟩, ⟨39, by norm_num⟩, ⟨37, by norm_num⟩, ⟨41, by norm_num⟩, ⟨42, by norm_num⟩, ⟨43, by norm_num⟩, ⟨45, by norm_num⟩, ⟨46, by norm_num⟩, ⟨47, by norm_num⟩, ⟨44, by norm_num⟩, ⟨40, by norm_num⟩, ⟨54, by norm_num⟩, ⟨49, by norm_num⟩, ⟨50, by norm_num⟩, ⟨48, by norm_num⟩, ⟨51, by norm_num⟩, ⟨52, by norm_num⟩, ⟨53, by norm_num⟩, ⟨55, by norm_num⟩, ⟨58, by norm_num⟩, ⟨59, by norm_num⟩, ⟨60, by norm_num⟩, ⟨62, by norm_num⟩]

lemma zeroCheck_8_true : zeroCheckN coeff8 z0_8 z1_8 z2_8 = true := by rfl
lemma triCheck_8_true : triCheckN z0_8 z1_8 z2_8 piv_8 = true := by rfl

lemma coeff_ne_zero_8 {F : Type*} [Field F] [CharP F 2] :
    coeffOfBits (F := F) coeff8 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num [coeffOfBits, bitF, coeff8] at h0

lemma rf_8 {F : Type*} [Field F] [CharP F 2] :
    Zpd.FZPDM2.rf (Zpd.FZPDM2.toML3
      (Zpd.FzpdM2.coeffP3 (coeffOfBits (F := F) coeff8))) = 4 := by
  apply (Zpd.FZPDM2.PaperDeg3.paper_lem_image_rank F _ (coeff_ne_zero_8 (F := F))).2
  intro h
  have hp := h.1
  norm_num [Cplus, Cminus, coeffOfBits, bitF, coeff8] at hp <;> reduce_mod_char! at hp <;> exact one_ne_zero hp

/-- Positivity of positive representative `8`. -/
theorem positive_8 {F : Type*} [Field F] [CharP F 2] :
    IsFZPD3 (coeffOfBits (F := F) coeff8) := by
  have hspec := triangular_of_triCheckN (z0 := z0_8) (z1 := z1_8)
    (z2 := z2_8) (piv := piv_8) triCheck_8_true
  have hzero : ∀ j : Fin 60, evalBit3 coeff8
      (Zpd.FZPDM2.ExtensionCert.ZOfN z0_8 z1_8 z2_8 j) = zeroBit :=
    evalBit3_eq_zero_of_zeroCheckN zeroCheck_8_true
  apply certifiedPositiveTri (F := F) coeff8 z0_8 z1_8 z2_8 piv_8
    hzero hspec.2 hspec.1
  rw [rf_8]

end Zpd.FZPDM2.F2CensusM10
