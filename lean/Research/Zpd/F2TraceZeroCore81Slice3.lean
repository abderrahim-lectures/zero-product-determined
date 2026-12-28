import Research.Zpd.F2TraceZeroCore81Data

/-! Independent kernel checks for certificate rows 27 through 35. -/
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

theorem zeroCheck_27 : zeroCheckRow 27 = true := by
  rfl

theorem minorSpecCheck_27 : minorSpecCheckRow 27 = true := by
  rfl

theorem inverseCheck_27 : inverseCheckRow 27 = true := by
  rfl

theorem zeroCheck_28 : zeroCheckRow 28 = true := by
  rfl

theorem minorSpecCheck_28 : minorSpecCheckRow 28 = true := by
  rfl

theorem inverseCheck_28 : inverseCheckRow 28 = true := by
  rfl

theorem zeroCheck_29 : zeroCheckRow 29 = true := by
  rfl

theorem minorSpecCheck_29 : minorSpecCheckRow 29 = true := by
  rfl

theorem inverseCheck_29 : inverseCheckRow 29 = true := by
  rfl

theorem zeroCheck_30 : zeroCheckRow 30 = true := by
  rfl

theorem minorSpecCheck_30 : minorSpecCheckRow 30 = true := by
  rfl

theorem inverseCheck_30 : inverseCheckRow 30 = true := by
  rfl

theorem zeroCheck_31 : zeroCheckRow 31 = true := by
  rfl

theorem minorSpecCheck_31 : minorSpecCheckRow 31 = true := by
  rfl

theorem inverseCheck_31 : inverseCheckRow 31 = true := by
  rfl

theorem zeroCheck_32 : zeroCheckRow 32 = true := by
  rfl

theorem minorSpecCheck_32 : minorSpecCheckRow 32 = true := by
  rfl

theorem inverseCheck_32 : inverseCheckRow 32 = true := by
  rfl

theorem zeroCheck_33 : zeroCheckRow 33 = true := by
  rfl

theorem minorSpecCheck_33 : minorSpecCheckRow 33 = true := by
  rfl

theorem inverseCheck_33 : inverseCheckRow 33 = true := by
  rfl

theorem zeroCheck_34 : zeroCheckRow 34 = true := by
  rfl

theorem minorSpecCheck_34 : minorSpecCheckRow 34 = true := by
  rfl

theorem inverseCheck_34 : inverseCheckRow 34 = true := by
  rfl

theorem zeroCheck_35 : zeroCheckRow 35 = true := by
  rfl

theorem minorSpecCheck_35 : minorSpecCheckRow 35 = true := by
  rfl

theorem inverseCheck_35 : inverseCheckRow 35 = true := by
  rfl

end Zpd.FzpdM2.F2TraceZeroCore
