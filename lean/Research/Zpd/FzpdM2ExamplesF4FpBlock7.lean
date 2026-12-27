import Research.Zpd.FzpdM2ExamplesF4FpDefs

/-!
# Zero-quadruple block for the fS-prime example

This module checks one block of the 251 zero quadruples by kernel reduction.
-/

namespace Zpd.FzpdM2.ExamplesF4Code

open Zpd.FZPDM2.Bits4
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- Kernel verification of zero block 7. -/
lemma fpZeroBlock7_true : fpZeroBlock 7 = true := by rfl

/-- Kernel verification of triangular block 7. -/
lemma fpTriBlock7_true : fpTriBlock 7 = true := by rfl

end Zpd.FzpdM2.ExamplesF4Code
