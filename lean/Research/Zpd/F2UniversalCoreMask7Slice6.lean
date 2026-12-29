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

/-- Kernel check of inverse row `54`. -/
theorem coreInverseCheckRow_54 : coreInverseCheckRow 54 = true := by
  rfl

/-- Kernel check of inverse row `55`. -/
theorem coreInverseCheckRow_55 : coreInverseCheckRow 55 = true := by
  rfl

/-- Kernel check of inverse row `56`. -/
theorem coreInverseCheckRow_56 : coreInverseCheckRow 56 = true := by
  rfl

/-- Kernel check of inverse row `57`. -/
theorem coreInverseCheckRow_57 : coreInverseCheckRow 57 = true := by
  rfl

/-- Kernel check of inverse row `58`. -/
theorem coreInverseCheckRow_58 : coreInverseCheckRow 58 = true := by
  rfl

/-- Kernel check of inverse row `59`. -/
theorem coreInverseCheckRow_59 : coreInverseCheckRow 59 = true := by
  rfl

/-- Kernel check of inverse row `60`. -/
theorem coreInverseCheckRow_60 : coreInverseCheckRow 60 = true := by
  rfl

/-- Kernel check of inverse row `61`. -/
theorem coreInverseCheckRow_61 : coreInverseCheckRow 61 = true := by
  rfl

/-- Kernel check of inverse row `62`. -/
theorem coreInverseCheckRow_62 : coreInverseCheckRow 62 = true := by
  rfl

end Zpd.FzpdM2.F2UniversalCore.Mask7
