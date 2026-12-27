import Research.Zpd.FzpdM2ExamplesF4FsDefs

/-!
# Zero-quadruple block for the fS example

This module checks one block of the 251 zero quadruples by kernel reduction.
-/

namespace Zpd.FzpdM2.ExamplesF4Code

open Zpd.FZPDM2.Bits4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 1. -/
lemma fsZeroBlock1_true : fsZeroBlock 1 = true := by rfl

/-- Kernel verification of triangular block 1. -/
lemma fsTriBlock1_true : fsTriBlock 1 = true := by rfl

end Zpd.FzpdM2.ExamplesF4Code
