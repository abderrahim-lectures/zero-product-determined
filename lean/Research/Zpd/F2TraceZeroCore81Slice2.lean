import Research.Zpd.F2TraceZeroCore81Data

/-! Independent kernel checks for certificate rows 18 through 26. -/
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

theorem zeroCheck_18 : zeroCheckRow 18 = true := by
  rfl

theorem minorSpecCheck_18 : minorSpecCheckRow 18 = true := by
  rfl

theorem inverseCheck_18 : inverseCheckRow 18 = true := by
  rfl

theorem zeroCheck_19 : zeroCheckRow 19 = true := by
  rfl

theorem minorSpecCheck_19 : minorSpecCheckRow 19 = true := by
  rfl

theorem inverseCheck_19 : inverseCheckRow 19 = true := by
  rfl

theorem zeroCheck_20 : zeroCheckRow 20 = true := by
  rfl

theorem minorSpecCheck_20 : minorSpecCheckRow 20 = true := by
  rfl

theorem inverseCheck_20 : inverseCheckRow 20 = true := by
  rfl

theorem zeroCheck_21 : zeroCheckRow 21 = true := by
  rfl

theorem minorSpecCheck_21 : minorSpecCheckRow 21 = true := by
  rfl

theorem inverseCheck_21 : inverseCheckRow 21 = true := by
  rfl

theorem zeroCheck_22 : zeroCheckRow 22 = true := by
  rfl

theorem minorSpecCheck_22 : minorSpecCheckRow 22 = true := by
  rfl

theorem inverseCheck_22 : inverseCheckRow 22 = true := by
  rfl

theorem zeroCheck_23 : zeroCheckRow 23 = true := by
  rfl

theorem minorSpecCheck_23 : minorSpecCheckRow 23 = true := by
  rfl

theorem inverseCheck_23 : inverseCheckRow 23 = true := by
  rfl

theorem zeroCheck_24 : zeroCheckRow 24 = true := by
  rfl

theorem minorSpecCheck_24 : minorSpecCheckRow 24 = true := by
  rfl

theorem inverseCheck_24 : inverseCheckRow 24 = true := by
  rfl

theorem zeroCheck_25 : zeroCheckRow 25 = true := by
  rfl

theorem minorSpecCheck_25 : minorSpecCheckRow 25 = true := by
  rfl

theorem inverseCheck_25 : inverseCheckRow 25 = true := by
  rfl

theorem zeroCheck_26 : zeroCheckRow 26 = true := by
  rfl

theorem minorSpecCheck_26 : minorSpecCheckRow 26 = true := by
  rfl

theorem inverseCheck_26 : inverseCheckRow 26 = true := by
  rfl

end Zpd.FzpdM2.F2TraceZeroCore
