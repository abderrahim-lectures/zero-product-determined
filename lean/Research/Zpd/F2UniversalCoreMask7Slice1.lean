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

/-- Kernel check of inverse row `9`. -/
theorem coreInverseCheckRow_9 : coreInverseCheckRow 9 = true := by
  rfl

/-- Kernel check of inverse row `10`. -/
theorem coreInverseCheckRow_10 : coreInverseCheckRow 10 = true := by
  rfl

/-- Kernel check of inverse row `11`. -/
theorem coreInverseCheckRow_11 : coreInverseCheckRow 11 = true := by
  rfl

/-- Kernel check of inverse row `12`. -/
theorem coreInverseCheckRow_12 : coreInverseCheckRow 12 = true := by
  rfl

/-- Kernel check of inverse row `13`. -/
theorem coreInverseCheckRow_13 : coreInverseCheckRow 13 = true := by
  rfl

/-- Kernel check of inverse row `14`. -/
theorem coreInverseCheckRow_14 : coreInverseCheckRow 14 = true := by
  rfl

/-- Kernel check of inverse row `15`. -/
theorem coreInverseCheckRow_15 : coreInverseCheckRow 15 = true := by
  rfl

/-- Kernel check of inverse row `16`. -/
theorem coreInverseCheckRow_16 : coreInverseCheckRow 16 = true := by
  rfl

/-- Kernel check of inverse row `17`. -/
theorem coreInverseCheckRow_17 : coreInverseCheckRow 17 = true := by
  rfl

end Zpd.FzpdM2.F2UniversalCore.Mask7
