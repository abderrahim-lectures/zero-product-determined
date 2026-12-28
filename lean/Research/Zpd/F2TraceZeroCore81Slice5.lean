import Research.Zpd.F2TraceZeroCore81Data

/-! Independent kernel checks for certificate rows 45 through 53. -/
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

theorem zeroCheck_45 : zeroCheckRow 45 = true := by
  rfl

theorem minorSpecCheck_45 : minorSpecCheckRow 45 = true := by
  rfl

theorem inverseCheck_45 : inverseCheckRow 45 = true := by
  rfl

theorem zeroCheck_46 : zeroCheckRow 46 = true := by
  rfl

theorem minorSpecCheck_46 : minorSpecCheckRow 46 = true := by
  rfl

theorem inverseCheck_46 : inverseCheckRow 46 = true := by
  rfl

theorem zeroCheck_47 : zeroCheckRow 47 = true := by
  rfl

theorem minorSpecCheck_47 : minorSpecCheckRow 47 = true := by
  rfl

theorem inverseCheck_47 : inverseCheckRow 47 = true := by
  rfl

theorem zeroCheck_48 : zeroCheckRow 48 = true := by
  rfl

theorem minorSpecCheck_48 : minorSpecCheckRow 48 = true := by
  rfl

theorem inverseCheck_48 : inverseCheckRow 48 = true := by
  rfl

theorem zeroCheck_49 : zeroCheckRow 49 = true := by
  rfl

theorem minorSpecCheck_49 : minorSpecCheckRow 49 = true := by
  rfl

theorem inverseCheck_49 : inverseCheckRow 49 = true := by
  rfl

theorem zeroCheck_50 : zeroCheckRow 50 = true := by
  rfl

theorem minorSpecCheck_50 : minorSpecCheckRow 50 = true := by
  rfl

theorem inverseCheck_50 : inverseCheckRow 50 = true := by
  rfl

theorem zeroCheck_51 : zeroCheckRow 51 = true := by
  rfl

theorem minorSpecCheck_51 : minorSpecCheckRow 51 = true := by
  rfl

theorem inverseCheck_51 : inverseCheckRow 51 = true := by
  rfl

theorem zeroCheck_52 : zeroCheckRow 52 = true := by
  rfl

theorem minorSpecCheck_52 : minorSpecCheckRow 52 = true := by
  rfl

theorem inverseCheck_52 : inverseCheckRow 52 = true := by
  rfl

theorem zeroCheck_53 : zeroCheckRow 53 = true := by
  rfl

theorem minorSpecCheck_53 : minorSpecCheckRow 53 = true := by
  rfl

theorem inverseCheck_53 : inverseCheckRow 53 = true := by
  rfl

end Zpd.FzpdM2.F2TraceZeroCore
