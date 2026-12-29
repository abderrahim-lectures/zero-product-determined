import Research.Zpd.F2UniversalCoreMask7Data

/-! One independent nine-row slice of the mask-`0x7` inverse certificate. -/
open scoped BigOperators
open Matrix
set_option maxHeartbeats 400000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.F2UniversalCore.Mask7
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.CoreNotEnough
open Zpd.FzpdM2.F2UniversalCore
local notation "F2" => ZMod 2

/-- Kernel check of inverse row `18`. -/
theorem coreInverseCheckRow_18 : coreInverseCheckRow 18 = true := by
  rfl

/-- Kernel check of inverse row `19`. -/
theorem coreInverseCheckRow_19 : coreInverseCheckRow 19 = true := by
  rfl

/-- Kernel check of inverse row `20`. -/
theorem coreInverseCheckRow_20 : coreInverseCheckRow 20 = true := by
  rfl

/-- Kernel check of inverse row `21`. -/
theorem coreInverseCheckRow_21 : coreInverseCheckRow 21 = true := by
  rfl

/-- Kernel check of inverse row `22`. -/
theorem coreInverseCheckRow_22 : coreInverseCheckRow 22 = true := by
  rfl

/-- Kernel check of inverse row `23`. -/
theorem coreInverseCheckRow_23 : coreInverseCheckRow 23 = true := by
  rfl

/-- Kernel check of inverse row `24`. -/
theorem coreInverseCheckRow_24 : coreInverseCheckRow 24 = true := by
  rfl

/-- Kernel check of inverse row `25`. -/
theorem coreInverseCheckRow_25 : coreInverseCheckRow 25 = true := by
  rfl

/-- Kernel check of inverse row `26`. -/
theorem coreInverseCheckRow_26 : coreInverseCheckRow 26 = true := by
  rfl

end Zpd.FzpdM2.F2UniversalCore.Mask7
