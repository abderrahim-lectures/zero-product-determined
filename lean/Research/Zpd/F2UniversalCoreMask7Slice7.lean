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

/-- Kernel check of inverse row `63`. -/
theorem coreInverseCheckRow_63 : coreInverseCheckRow 63 = true := by
  rfl

/-- Kernel check of inverse row `64`. -/
theorem coreInverseCheckRow_64 : coreInverseCheckRow 64 = true := by
  rfl

/-- Kernel check of inverse row `65`. -/
theorem coreInverseCheckRow_65 : coreInverseCheckRow 65 = true := by
  rfl

/-- Kernel check of inverse row `66`. -/
theorem coreInverseCheckRow_66 : coreInverseCheckRow 66 = true := by
  rfl

/-- Kernel check of inverse row `67`. -/
theorem coreInverseCheckRow_67 : coreInverseCheckRow 67 = true := by
  rfl

/-- Kernel check of inverse row `68`. -/
theorem coreInverseCheckRow_68 : coreInverseCheckRow 68 = true := by
  rfl

/-- Kernel check of inverse row `69`. -/
theorem coreInverseCheckRow_69 : coreInverseCheckRow 69 = true := by
  rfl

/-- Kernel check of inverse row `70`. -/
theorem coreInverseCheckRow_70 : coreInverseCheckRow 70 = true := by
  rfl

/-- Kernel check of inverse row `71`. -/
theorem coreInverseCheckRow_71 : coreInverseCheckRow 71 = true := by
  rfl

end Zpd.FzpdM2.F2UniversalCore.Mask7
