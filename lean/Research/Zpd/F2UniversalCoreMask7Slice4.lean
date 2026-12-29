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

/-- Kernel check of inverse row `36`. -/
theorem coreInverseCheckRow_36 : coreInverseCheckRow 36 = true := by
  rfl

/-- Kernel check of inverse row `37`. -/
theorem coreInverseCheckRow_37 : coreInverseCheckRow 37 = true := by
  rfl

/-- Kernel check of inverse row `38`. -/
theorem coreInverseCheckRow_38 : coreInverseCheckRow 38 = true := by
  rfl

/-- Kernel check of inverse row `39`. -/
theorem coreInverseCheckRow_39 : coreInverseCheckRow 39 = true := by
  rfl

/-- Kernel check of inverse row `40`. -/
theorem coreInverseCheckRow_40 : coreInverseCheckRow 40 = true := by
  rfl

/-- Kernel check of inverse row `41`. -/
theorem coreInverseCheckRow_41 : coreInverseCheckRow 41 = true := by
  rfl

/-- Kernel check of inverse row `42`. -/
theorem coreInverseCheckRow_42 : coreInverseCheckRow 42 = true := by
  rfl

/-- Kernel check of inverse row `43`. -/
theorem coreInverseCheckRow_43 : coreInverseCheckRow 43 = true := by
  rfl

/-- Kernel check of inverse row `44`. -/
theorem coreInverseCheckRow_44 : coreInverseCheckRow 44 = true := by
  rfl

end Zpd.FzpdM2.F2UniversalCore.Mask7
