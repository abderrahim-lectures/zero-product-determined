import Research.Zpd.FzpdM2ExamplesF4FpBlock0
import Research.Zpd.FzpdM2ExamplesF4FpBlock1
import Research.Zpd.FzpdM2ExamplesF4FpBlock2
import Research.Zpd.FzpdM2ExamplesF4FpBlock3
import Research.Zpd.FzpdM2ExamplesF4FpBlock4
import Research.Zpd.FzpdM2ExamplesF4FpBlock5
import Research.Zpd.FzpdM2ExamplesF4FpBlock6
import Research.Zpd.FzpdM2ExamplesF4FpBlock7
import Research.Zpd.FzpdM2ExamplesF4FpBlock8
import Research.Zpd.FzpdM2ExamplesF4FpBlock9
import Research.Zpd.FzpdM2ExamplesF4FpBlock10
import Research.Zpd.FzpdM2ExamplesF4FpBlock11
import Research.Zpd.FzpdM2ExamplesF4FpBlock12
import Research.Zpd.FzpdM2ExamplesF4FpBlock13
import Research.Zpd.FzpdM2ExamplesF4FpBlock14
import Research.Zpd.FzpdM2ExamplesF4FpBlock15

/-!
# Certificate tables for fS-prime

This module defines the certificate table for the fS-prime example.
-/

namespace Zpd.FzpdM2.ExamplesF4Code

open Zpd.FZPDM2.Bits4

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Every zero block is true. -/
lemma fpZeroBlock_true (b : Fin 16) : fpZeroBlock b = true := by
  fin_cases b
  · exact fpZeroBlock0_true
  · exact fpZeroBlock1_true
  · exact fpZeroBlock2_true
  · exact fpZeroBlock3_true
  · exact fpZeroBlock4_true
  · exact fpZeroBlock5_true
  · exact fpZeroBlock6_true
  · exact fpZeroBlock7_true
  · exact fpZeroBlock8_true
  · exact fpZeroBlock9_true
  · exact fpZeroBlock10_true
  · exact fpZeroBlock11_true
  · exact fpZeroBlock12_true
  · exact fpZeroBlock13_true
  · exact fpZeroBlock14_true
  · exact fpZeroBlock15_true

/-- Extract any zero row from its block by division and remainder. -/
lemma fpZeroCheck_true (i : Fin 251) : fpZeroRow i = true := by
  let b : Fin 16 := ⟨i.val / 16, Nat.div_lt_of_lt_mul (by linarith [i.isLt] : i.val < 16 * 16)⟩
  let k : Fin 16 := ⟨i.val % 16, Nat.mod_lt _ (by norm_num)⟩
  have hidx : b.val * 16 + k.val = i.val := by
    dsimp [b, k]
    simpa only [Nat.mul_comm] using Nat.div_add_mod i.val 16
  have hbound : b.val * 16 + k.val < 251 := hidx.symm ▸ i.isLt
  have h := allFin_spec (fpZeroBlock_true b) k
  rw [dif_pos hbound] at h
  have hi : (⟨b.val * 16 + k.val, hbound⟩ : Fin 251) = i := Fin.ext hidx
  rw [hi] at h
  exact h

/-- Every triangular block is true. -/
lemma fpTriBlock_true (b : Fin 16) : fpTriBlock b = true := by
  fin_cases b
  · exact fpTriBlock0_true
  · exact fpTriBlock1_true
  · exact fpTriBlock2_true
  · exact fpTriBlock3_true
  · exact fpTriBlock4_true
  · exact fpTriBlock5_true
  · exact fpTriBlock6_true
  · exact fpTriBlock7_true
  · exact fpTriBlock8_true
  · exact fpTriBlock9_true
  · exact fpTriBlock10_true
  · exact fpTriBlock11_true
  · exact fpTriBlock12_true
  · exact fpTriBlock13_true
  · exact fpTriBlock14_true
  · exact fpTriBlock15_true

/-- Extract any test row from its block by division and remainder. -/
lemma fpTriCheck_true (i : Fin 251) : fpTriRow i = true := by
  let b : Fin 16 := ⟨i.val / 16, Nat.div_lt_of_lt_mul (by linarith [i.isLt] : i.val < 16 * 16)⟩
  let k : Fin 16 := ⟨i.val % 16, Nat.mod_lt _ (by norm_num)⟩
  have hidx : b.val * 16 + k.val = i.val := by
    dsimp [b, k]
    simpa only [Nat.mul_comm] using Nat.div_add_mod i.val 16
  have hbound : b.val * 16 + k.val < 251 := hidx.symm ▸ i.isLt
  have h := allFin_spec (fpTriBlock_true b) k
  rw [dif_pos hbound] at h
  have hi : (⟨b.val * 16 + k.val, hbound⟩ : Fin 251) = i := Fin.ext hidx
  rw [hi] at h
  exact h

end Zpd.FzpdM2.ExamplesF4Code
