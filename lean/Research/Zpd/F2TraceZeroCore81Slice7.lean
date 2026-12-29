import Research.Zpd.F2TraceZeroCore81Data

/-! Independent kernel checks for certificate rows 63 through 71. -/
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

theorem zeroCheck_63 : zeroCheckRow 63 = true := by
  rfl

theorem minorSpecCheck_63 : minorSpecCheckRow 63 = true := by
  rfl

theorem inverseCheck_63 : inverseCheckRow 63 = true := by
  rfl

theorem zeroCheck_64 : zeroCheckRow 64 = true := by
  rfl

theorem minorSpecCheck_64 : minorSpecCheckRow 64 = true := by
  rfl

theorem inverseCheck_64 : inverseCheckRow 64 = true := by
  rfl

theorem zeroCheck_65 : zeroCheckRow 65 = true := by
  rfl

theorem minorSpecCheck_65 : minorSpecCheckRow 65 = true := by
  rfl

theorem inverseCheck_65 : inverseCheckRow 65 = true := by
  rfl

theorem zeroCheck_66 : zeroCheckRow 66 = true := by
  rfl

theorem minorSpecCheck_66 : minorSpecCheckRow 66 = true := by
  rfl

theorem inverseCheck_66 : inverseCheckRow 66 = true := by
  rfl

theorem zeroCheck_67 : zeroCheckRow 67 = true := by
  rfl

theorem minorSpecCheck_67 : minorSpecCheckRow 67 = true := by
  rfl

theorem inverseCheck_67 : inverseCheckRow 67 = true := by
  rfl

theorem zeroCheck_68 : zeroCheckRow 68 = true := by
  rfl

theorem minorSpecCheck_68 : minorSpecCheckRow 68 = true := by
  rfl

theorem inverseCheck_68 : inverseCheckRow 68 = true := by
  rfl

theorem zeroCheck_69 : zeroCheckRow 69 = true := by
  rfl

theorem minorSpecCheck_69 : minorSpecCheckRow 69 = true := by
  rfl

theorem inverseCheck_69 : inverseCheckRow 69 = true := by
  rfl

theorem zeroCheck_70 : zeroCheckRow 70 = true := by
  rfl

theorem minorSpecCheck_70 : minorSpecCheckRow 70 = true := by
  rfl

theorem inverseCheck_70 : inverseCheckRow 70 = true := by
  rfl

theorem zeroCheck_71 : zeroCheckRow 71 = true := by
  rfl

theorem minorSpecCheck_71 : minorSpecCheckRow 71 = true := by
  rfl

theorem inverseCheck_71 : inverseCheckRow 71 = true := by
  rfl

end Zpd.FzpdM2.F2TraceZeroCore
