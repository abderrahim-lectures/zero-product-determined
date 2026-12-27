import Research.Zpd.FzpdM2F2CensusTriBaseM10

/-!
# Negative-orbit witnesses for the binary degree-three census

This module certifies the negative forms in the corrected `F_2` census.
-/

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

def witnessMaskA : Nat := 343681269760
def witnessMaskB : Nat := 18014674528501824

lemma witnessCheckA_true : witnessCheck Zpd.FZPDM2.ExtensionCert.coeffA witnessMaskA = true := by rfl
lemma witnessCheckB_true : witnessCheck Zpd.FZPDM2.ExtensionCert.coeffB witnessMaskB = true := by rfl


end Zpd.FZPDM2.F2CensusM10
