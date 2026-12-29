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

/-- Kernel check of inverse row `0`. -/
theorem coreInverseCheckRow_0 : coreInverseCheckRow 0 = true := by
  rfl

/-- Kernel check of inverse row `1`. -/
theorem coreInverseCheckRow_1 : coreInverseCheckRow 1 = true := by
  rfl

/-- Kernel check of inverse row `2`. -/
theorem coreInverseCheckRow_2 : coreInverseCheckRow 2 = true := by
  rfl

/-- Kernel check of inverse row `3`. -/
theorem coreInverseCheckRow_3 : coreInverseCheckRow 3 = true := by
  rfl

/-- Kernel check of inverse row `4`. -/
theorem coreInverseCheckRow_4 : coreInverseCheckRow 4 = true := by
  rfl

/-- Kernel check of inverse row `5`. -/
theorem coreInverseCheckRow_5 : coreInverseCheckRow 5 = true := by
  rfl

/-- Kernel check of inverse row `6`. -/
theorem coreInverseCheckRow_6 : coreInverseCheckRow 6 = true := by
  rfl

/-- Kernel check of inverse row `7`. -/
theorem coreInverseCheckRow_7 : coreInverseCheckRow 7 = true := by
  rfl

/-- Kernel check of inverse row `8`. -/
theorem coreInverseCheckRow_8 : coreInverseCheckRow 8 = true := by
  rfl

end Zpd.FzpdM2.F2UniversalCore.Mask7
