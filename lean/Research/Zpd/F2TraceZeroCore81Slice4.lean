import Research.Zpd.F2TraceZeroCore81Data

/-! Independent kernel checks for certificate rows 36 through 44. -/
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

theorem zeroCheck_36 : zeroCheckRow 36 = true := by
  rfl

theorem minorSpecCheck_36 : minorSpecCheckRow 36 = true := by
  rfl

theorem inverseCheck_36 : inverseCheckRow 36 = true := by
  rfl

theorem zeroCheck_37 : zeroCheckRow 37 = true := by
  rfl

theorem minorSpecCheck_37 : minorSpecCheckRow 37 = true := by
  rfl

theorem inverseCheck_37 : inverseCheckRow 37 = true := by
  rfl

theorem zeroCheck_38 : zeroCheckRow 38 = true := by
  rfl

theorem minorSpecCheck_38 : minorSpecCheckRow 38 = true := by
  rfl

theorem inverseCheck_38 : inverseCheckRow 38 = true := by
  rfl

theorem zeroCheck_39 : zeroCheckRow 39 = true := by
  rfl

theorem minorSpecCheck_39 : minorSpecCheckRow 39 = true := by
  rfl

theorem inverseCheck_39 : inverseCheckRow 39 = true := by
  rfl

theorem zeroCheck_40 : zeroCheckRow 40 = true := by
  rfl

theorem minorSpecCheck_40 : minorSpecCheckRow 40 = true := by
  rfl

theorem inverseCheck_40 : inverseCheckRow 40 = true := by
  rfl

theorem zeroCheck_41 : zeroCheckRow 41 = true := by
  rfl

theorem minorSpecCheck_41 : minorSpecCheckRow 41 = true := by
  rfl

theorem inverseCheck_41 : inverseCheckRow 41 = true := by
  rfl

theorem zeroCheck_42 : zeroCheckRow 42 = true := by
  rfl

theorem minorSpecCheck_42 : minorSpecCheckRow 42 = true := by
  rfl

theorem inverseCheck_42 : inverseCheckRow 42 = true := by
  rfl

theorem zeroCheck_43 : zeroCheckRow 43 = true := by
  rfl

theorem minorSpecCheck_43 : minorSpecCheckRow 43 = true := by
  rfl

theorem inverseCheck_43 : inverseCheckRow 43 = true := by
  rfl

theorem zeroCheck_44 : zeroCheckRow 44 = true := by
  rfl

theorem minorSpecCheck_44 : minorSpecCheckRow 44 = true := by
  rfl

theorem inverseCheck_44 : inverseCheckRow 44 = true := by
  rfl

end Zpd.FzpdM2.F2TraceZeroCore
