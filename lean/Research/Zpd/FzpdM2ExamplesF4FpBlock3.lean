import Research.Zpd.FzpdM2ExamplesF4FpDefs

/-!
# Zero-quadruple block for the fS-prime example

This module checks one block of the 251 zero quadruples by kernel reduction.
-/

namespace Zpd.FzpdM2.ExamplesF4Code

open Zpd.FZPDM2.Bits4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 3. -/
lemma fpZeroBlock3_true : fpZeroBlock 3 = true := by rfl

/-- Kernel verification of triangular block 3. -/
lemma fpTriBlock3_true : fpTriBlock 3 = true := by rfl

end Zpd.FzpdM2.ExamplesF4Code
