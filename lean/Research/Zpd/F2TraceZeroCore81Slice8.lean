import Research.Zpd.F2TraceZeroCore81Data

/-! Independent kernel checks for certificate rows 72 through 80. -/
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

theorem zeroCheck_72 : zeroCheckRow 72 = true := by
  rfl

theorem minorSpecCheck_72 : minorSpecCheckRow 72 = true := by
  rfl

theorem inverseCheck_72 : inverseCheckRow 72 = true := by
  rfl

theorem zeroCheck_73 : zeroCheckRow 73 = true := by
  rfl

theorem minorSpecCheck_73 : minorSpecCheckRow 73 = true := by
  rfl

theorem inverseCheck_73 : inverseCheckRow 73 = true := by
  rfl

theorem zeroCheck_74 : zeroCheckRow 74 = true := by
  rfl

theorem minorSpecCheck_74 : minorSpecCheckRow 74 = true := by
  rfl

theorem inverseCheck_74 : inverseCheckRow 74 = true := by
  rfl

theorem zeroCheck_75 : zeroCheckRow 75 = true := by
  rfl

theorem minorSpecCheck_75 : minorSpecCheckRow 75 = true := by
  rfl

theorem inverseCheck_75 : inverseCheckRow 75 = true := by
  rfl

theorem zeroCheck_76 : zeroCheckRow 76 = true := by
  rfl

theorem minorSpecCheck_76 : minorSpecCheckRow 76 = true := by
  rfl

theorem inverseCheck_76 : inverseCheckRow 76 = true := by
  rfl

theorem zeroCheck_77 : zeroCheckRow 77 = true := by
  rfl

theorem minorSpecCheck_77 : minorSpecCheckRow 77 = true := by
  rfl

theorem inverseCheck_77 : inverseCheckRow 77 = true := by
  rfl

theorem zeroCheck_78 : zeroCheckRow 78 = true := by
  rfl

theorem minorSpecCheck_78 : minorSpecCheckRow 78 = true := by
  rfl

theorem inverseCheck_78 : inverseCheckRow 78 = true := by
  rfl

theorem zeroCheck_79 : zeroCheckRow 79 = true := by
  rfl

theorem minorSpecCheck_79 : minorSpecCheckRow 79 = true := by
  rfl

theorem inverseCheck_79 : inverseCheckRow 79 = true := by
  rfl

theorem zeroCheck_80 : zeroCheckRow 80 = true := by
  rfl

theorem minorSpecCheck_80 : minorSpecCheckRow 80 = true := by
  rfl

theorem inverseCheck_80 : inverseCheckRow 80 = true := by
  rfl

end Zpd.FzpdM2.F2TraceZeroCore
