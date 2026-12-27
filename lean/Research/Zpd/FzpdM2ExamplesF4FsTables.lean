import Research.Zpd.FzpdM2ExamplesF4FsBlock0
import Research.Zpd.FzpdM2ExamplesF4FsBlock1
import Research.Zpd.FzpdM2ExamplesF4FsBlock2
import Research.Zpd.FzpdM2ExamplesF4FsBlock3
import Research.Zpd.FzpdM2ExamplesF4FsBlock4
import Research.Zpd.FzpdM2ExamplesF4FsBlock5
import Research.Zpd.FzpdM2ExamplesF4FsBlock6
import Research.Zpd.FzpdM2ExamplesF4FsBlock7
import Research.Zpd.FzpdM2ExamplesF4FsBlock8
import Research.Zpd.FzpdM2ExamplesF4FsBlock9
import Research.Zpd.FzpdM2ExamplesF4FsBlock10
import Research.Zpd.FzpdM2ExamplesF4FsBlock11
import Research.Zpd.FzpdM2ExamplesF4FsBlock12
import Research.Zpd.FzpdM2ExamplesF4FsBlock13
import Research.Zpd.FzpdM2ExamplesF4FsBlock14
import Research.Zpd.FzpdM2ExamplesF4FsBlock15

/-!
# Certificate tables for fS

This module defines the certificate table for the fS example.
-/

namespace Zpd.FzpdM2.ExamplesF4Code

open Zpd.FZPDM2.Bits4

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Every zero block is true. -/
lemma fsZeroBlock_true (b : Fin 16) : fsZeroBlock b = true := by
  fin_cases b
  · exact fsZeroBlock0_true
  · exact fsZeroBlock1_true
  · exact fsZeroBlock2_true
  · exact fsZeroBlock3_true
  · exact fsZeroBlock4_true
  · exact fsZeroBlock5_true
  · exact fsZeroBlock6_true
  · exact fsZeroBlock7_true
  · exact fsZeroBlock8_true
  · exact fsZeroBlock9_true
  · exact fsZeroBlock10_true
  · exact fsZeroBlock11_true
  · exact fsZeroBlock12_true
  · exact fsZeroBlock13_true
  · exact fsZeroBlock14_true
  · exact fsZeroBlock15_true

/-- Extract any zero row from its block by division and remainder. -/
lemma fsZeroCheck_true (i : Fin 251) : fsZeroRow i = true := by
  let b : Fin 16 := ⟨i.val / 16, Nat.div_lt_of_lt_mul (by linarith [i.isLt] : i.val < 16 * 16)⟩
  let k : Fin 16 := ⟨i.val % 16, Nat.mod_lt _ (by norm_num)⟩
  have hidx : b.val * 16 + k.val = i.val := by
    dsimp [b, k]
    simpa only [Nat.mul_comm] using Nat.div_add_mod i.val 16
  have hbound : b.val * 16 + k.val < 251 := hidx.symm ▸ i.isLt
  have h := allFin_spec (fsZeroBlock_true b) k
  rw [dif_pos hbound] at h
  have hi : (⟨b.val * 16 + k.val, hbound⟩ : Fin 251) = i := Fin.ext hidx
  rw [hi] at h
  exact h

/-- Every triangular block is true. -/
lemma fsTriBlock_true (b : Fin 16) : fsTriBlock b = true := by
  fin_cases b
  · exact fsTriBlock0_true
  · exact fsTriBlock1_true
  · exact fsTriBlock2_true
  · exact fsTriBlock3_true
  · exact fsTriBlock4_true
  · exact fsTriBlock5_true
  · exact fsTriBlock6_true
  · exact fsTriBlock7_true
  · exact fsTriBlock8_true
  · exact fsTriBlock9_true
  · exact fsTriBlock10_true
  · exact fsTriBlock11_true
  · exact fsTriBlock12_true
  · exact fsTriBlock13_true
  · exact fsTriBlock14_true
  · exact fsTriBlock15_true

/-- Extract any test row from its block by division and remainder. -/
lemma fsTriCheck_true (i : Fin 251) : fsTriRow i = true := by
  let b : Fin 16 := ⟨i.val / 16, Nat.div_lt_of_lt_mul (by linarith [i.isLt] : i.val < 16 * 16)⟩
  let k : Fin 16 := ⟨i.val % 16, Nat.mod_lt _ (by norm_num)⟩
  have hidx : b.val * 16 + k.val = i.val := by
    dsimp [b, k]
    simpa only [Nat.mul_comm] using Nat.div_add_mod i.val 16
  have hbound : b.val * 16 + k.val < 251 := hidx.symm ▸ i.isLt
  have h := allFin_spec (fsTriBlock_true b) k
  rw [dif_pos hbound] at h
  have hi : (⟨b.val * 16 + k.val, hbound⟩ : Fin 251) = i := Fin.ext hidx
  rw [hi] at h
  exact h

end Zpd.FzpdM2.ExamplesF4Code
