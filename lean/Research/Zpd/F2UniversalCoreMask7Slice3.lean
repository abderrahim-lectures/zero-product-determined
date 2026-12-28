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

/-- Kernel check of inverse row `27`. -/
theorem coreInverseCheckRow_27 : coreInverseCheckRow 27 = true := by
  rfl

/-- Kernel check of inverse row `28`. -/
theorem coreInverseCheckRow_28 : coreInverseCheckRow 28 = true := by
  rfl

/-- Kernel check of inverse row `29`. -/
theorem coreInverseCheckRow_29 : coreInverseCheckRow 29 = true := by
  rfl

/-- Kernel check of inverse row `30`. -/
theorem coreInverseCheckRow_30 : coreInverseCheckRow 30 = true := by
  rfl

/-- Kernel check of inverse row `31`. -/
theorem coreInverseCheckRow_31 : coreInverseCheckRow 31 = true := by
  rfl

/-- Kernel check of inverse row `32`. -/
theorem coreInverseCheckRow_32 : coreInverseCheckRow 32 = true := by
  rfl

/-- Kernel check of inverse row `33`. -/
theorem coreInverseCheckRow_33 : coreInverseCheckRow 33 = true := by
  rfl

/-- Kernel check of inverse row `34`. -/
theorem coreInverseCheckRow_34 : coreInverseCheckRow 34 = true := by
  rfl

/-- Kernel check of inverse row `35`. -/
theorem coreInverseCheckRow_35 : coreInverseCheckRow 35 = true := by
  rfl

end Zpd.FzpdM2.F2UniversalCore.Mask7
