import Research.Zpd.F2TraceZeroCore81Data

/-! Independent kernel checks for certificate rows 0 through 8. -/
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

theorem zeroCheck_0 : zeroCheckRow 0 = true := by
  rfl

theorem minorSpecCheck_0 : minorSpecCheckRow 0 = true := by
  rfl

theorem inverseCheck_0 : inverseCheckRow 0 = true := by
  rfl

theorem zeroCheck_1 : zeroCheckRow 1 = true := by
  rfl

theorem minorSpecCheck_1 : minorSpecCheckRow 1 = true := by
  rfl

theorem inverseCheck_1 : inverseCheckRow 1 = true := by
  rfl

theorem zeroCheck_2 : zeroCheckRow 2 = true := by
  rfl

theorem minorSpecCheck_2 : minorSpecCheckRow 2 = true := by
  rfl

theorem inverseCheck_2 : inverseCheckRow 2 = true := by
  rfl

theorem zeroCheck_3 : zeroCheckRow 3 = true := by
  rfl

theorem minorSpecCheck_3 : minorSpecCheckRow 3 = true := by
  rfl

theorem inverseCheck_3 : inverseCheckRow 3 = true := by
  rfl

theorem zeroCheck_4 : zeroCheckRow 4 = true := by
  rfl

theorem minorSpecCheck_4 : minorSpecCheckRow 4 = true := by
  rfl

theorem inverseCheck_4 : inverseCheckRow 4 = true := by
  rfl

theorem zeroCheck_5 : zeroCheckRow 5 = true := by
  rfl

theorem minorSpecCheck_5 : minorSpecCheckRow 5 = true := by
  rfl

theorem inverseCheck_5 : inverseCheckRow 5 = true := by
  rfl

theorem zeroCheck_6 : zeroCheckRow 6 = true := by
  rfl

theorem minorSpecCheck_6 : minorSpecCheckRow 6 = true := by
  rfl

theorem inverseCheck_6 : inverseCheckRow 6 = true := by
  rfl

theorem zeroCheck_7 : zeroCheckRow 7 = true := by
  rfl

theorem minorSpecCheck_7 : minorSpecCheckRow 7 = true := by
  rfl

theorem inverseCheck_7 : inverseCheckRow 7 = true := by
  rfl

theorem zeroCheck_8 : zeroCheckRow 8 = true := by
  rfl

theorem minorSpecCheck_8 : minorSpecCheckRow 8 = true := by
  rfl

theorem inverseCheck_8 : inverseCheckRow 8 = true := by
  rfl

end Zpd.FzpdM2.F2TraceZeroCore
