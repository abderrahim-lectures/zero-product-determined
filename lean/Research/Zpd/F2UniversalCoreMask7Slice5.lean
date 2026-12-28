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

/-- Kernel check of inverse row `45`. -/
theorem coreInverseCheckRow_45 : coreInverseCheckRow 45 = true := by
  rfl

/-- Kernel check of inverse row `46`. -/
theorem coreInverseCheckRow_46 : coreInverseCheckRow 46 = true := by
  rfl

/-- Kernel check of inverse row `47`. -/
theorem coreInverseCheckRow_47 : coreInverseCheckRow 47 = true := by
  rfl

/-- Kernel check of inverse row `48`. -/
theorem coreInverseCheckRow_48 : coreInverseCheckRow 48 = true := by
  rfl

/-- Kernel check of inverse row `49`. -/
theorem coreInverseCheckRow_49 : coreInverseCheckRow 49 = true := by
  rfl

/-- Kernel check of inverse row `50`. -/
theorem coreInverseCheckRow_50 : coreInverseCheckRow 50 = true := by
  rfl

/-- Kernel check of inverse row `51`. -/
theorem coreInverseCheckRow_51 : coreInverseCheckRow 51 = true := by
  rfl

/-- Kernel check of inverse row `52`. -/
theorem coreInverseCheckRow_52 : coreInverseCheckRow 52 = true := by
  rfl

/-- Kernel check of inverse row `53`. -/
theorem coreInverseCheckRow_53 : coreInverseCheckRow 53 = true := by
  rfl

end Zpd.FzpdM2.F2UniversalCore.Mask7
