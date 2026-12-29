import Research.Zpd.F2TraceZeroCore81Data

/-! Independent kernel checks for certificate rows 9 through 17. -/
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

theorem zeroCheck_9 : zeroCheckRow 9 = true := by
  rfl

theorem minorSpecCheck_9 : minorSpecCheckRow 9 = true := by
  rfl

theorem inverseCheck_9 : inverseCheckRow 9 = true := by
  rfl

theorem zeroCheck_10 : zeroCheckRow 10 = true := by
  rfl

theorem minorSpecCheck_10 : minorSpecCheckRow 10 = true := by
  rfl

theorem inverseCheck_10 : inverseCheckRow 10 = true := by
  rfl

theorem zeroCheck_11 : zeroCheckRow 11 = true := by
  rfl

theorem minorSpecCheck_11 : minorSpecCheckRow 11 = true := by
  rfl

theorem inverseCheck_11 : inverseCheckRow 11 = true := by
  rfl

theorem zeroCheck_12 : zeroCheckRow 12 = true := by
  rfl

theorem minorSpecCheck_12 : minorSpecCheckRow 12 = true := by
  rfl

theorem inverseCheck_12 : inverseCheckRow 12 = true := by
  rfl

theorem zeroCheck_13 : zeroCheckRow 13 = true := by
  rfl

theorem minorSpecCheck_13 : minorSpecCheckRow 13 = true := by
  rfl

theorem inverseCheck_13 : inverseCheckRow 13 = true := by
  rfl

theorem zeroCheck_14 : zeroCheckRow 14 = true := by
  rfl

theorem minorSpecCheck_14 : minorSpecCheckRow 14 = true := by
  rfl

theorem inverseCheck_14 : inverseCheckRow 14 = true := by
  rfl

theorem zeroCheck_15 : zeroCheckRow 15 = true := by
  rfl

theorem minorSpecCheck_15 : minorSpecCheckRow 15 = true := by
  rfl

theorem inverseCheck_15 : inverseCheckRow 15 = true := by
  rfl

theorem zeroCheck_16 : zeroCheckRow 16 = true := by
  rfl

theorem minorSpecCheck_16 : minorSpecCheckRow 16 = true := by
  rfl

theorem inverseCheck_16 : inverseCheckRow 16 = true := by
  rfl

theorem zeroCheck_17 : zeroCheckRow 17 = true := by
  rfl

theorem minorSpecCheck_17 : minorSpecCheckRow 17 = true := by
  rfl

theorem inverseCheck_17 : inverseCheckRow 17 = true := by
  rfl

end Zpd.FzpdM2.F2TraceZeroCore
