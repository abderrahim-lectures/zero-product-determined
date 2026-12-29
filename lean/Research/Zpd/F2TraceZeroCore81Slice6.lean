import Research.Zpd.F2TraceZeroCore81Data

/-! Independent kernel checks for certificate rows 54 through 62. -/
open scoped BigOperators
open Matrix
set_option maxHeartbeats 400000
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.FzpdM2.F2TraceZeroCore
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.CoreNotEnough
open Zpd.FzpdM2.F2UniversalCore
local notation "F2" => ZMod 2

theorem zeroCheck_54 : zeroCheckRow 54 = true := by
  rfl

theorem minorSpecCheck_54 : minorSpecCheckRow 54 = true := by
  rfl

theorem inverseCheck_54 : inverseCheckRow 54 = true := by
  rfl

theorem zeroCheck_55 : zeroCheckRow 55 = true := by
  rfl

theorem minorSpecCheck_55 : minorSpecCheckRow 55 = true := by
  rfl

theorem inverseCheck_55 : inverseCheckRow 55 = true := by
  rfl

theorem zeroCheck_56 : zeroCheckRow 56 = true := by
  rfl

theorem minorSpecCheck_56 : minorSpecCheckRow 56 = true := by
  rfl

theorem inverseCheck_56 : inverseCheckRow 56 = true := by
  rfl

theorem zeroCheck_57 : zeroCheckRow 57 = true := by
  rfl

theorem minorSpecCheck_57 : minorSpecCheckRow 57 = true := by
  rfl

theorem inverseCheck_57 : inverseCheckRow 57 = true := by
  rfl

theorem zeroCheck_58 : zeroCheckRow 58 = true := by
  rfl

theorem minorSpecCheck_58 : minorSpecCheckRow 58 = true := by
  rfl

theorem inverseCheck_58 : inverseCheckRow 58 = true := by
  rfl

theorem zeroCheck_59 : zeroCheckRow 59 = true := by
  rfl

theorem minorSpecCheck_59 : minorSpecCheckRow 59 = true := by
  rfl

theorem inverseCheck_59 : inverseCheckRow 59 = true := by
  rfl

theorem zeroCheck_60 : zeroCheckRow 60 = true := by
  rfl

theorem minorSpecCheck_60 : minorSpecCheckRow 60 = true := by
  rfl

theorem inverseCheck_60 : inverseCheckRow 60 = true := by
  rfl

theorem zeroCheck_61 : zeroCheckRow 61 = true := by
  rfl

theorem minorSpecCheck_61 : minorSpecCheckRow 61 = true := by
  rfl

theorem inverseCheck_61 : inverseCheckRow 61 = true := by
  rfl

theorem zeroCheck_62 : zeroCheckRow 62 = true := by
  rfl

theorem minorSpecCheck_62 : minorSpecCheckRow 62 = true := by
  rfl

theorem inverseCheck_62 : inverseCheckRow 62 = true := by
  rfl

end Zpd.FzpdM2.F2TraceZeroCore
