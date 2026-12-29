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

/-- Kernel check of inverse row `72`. -/
theorem coreInverseCheckRow_72 : coreInverseCheckRow 72 = true := by
  rfl

/-- Kernel check of inverse row `73`. -/
theorem coreInverseCheckRow_73 : coreInverseCheckRow 73 = true := by
  rfl

/-- Kernel check of inverse row `74`. -/
theorem coreInverseCheckRow_74 : coreInverseCheckRow 74 = true := by
  rfl

/-- Kernel check of inverse row `75`. -/
theorem coreInverseCheckRow_75 : coreInverseCheckRow 75 = true := by
  rfl

/-- Kernel check of inverse row `76`. -/
theorem coreInverseCheckRow_76 : coreInverseCheckRow 76 = true := by
  rfl

/-- Kernel check of inverse row `77`. -/
theorem coreInverseCheckRow_77 : coreInverseCheckRow 77 = true := by
  rfl

/-- Kernel check of inverse row `78`. -/
theorem coreInverseCheckRow_78 : coreInverseCheckRow 78 = true := by
  rfl

/-- Kernel check of inverse row `79`. -/
theorem coreInverseCheckRow_79 : coreInverseCheckRow 79 = true := by
  rfl

/-- Kernel check of inverse row `80`. -/
theorem coreInverseCheckRow_80 : coreInverseCheckRow 80 = true := by
  rfl

end Zpd.FzpdM2.F2UniversalCore.Mask7
