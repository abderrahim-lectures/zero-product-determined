import M11FS3Data

open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.Bits4
open Module
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Zpd.FzpdM2.ExamplesF3.FS3
open Zpd.FzpdM2.ExamplesF3
local notation "F3" => ZMod 3
local notation "α" => fs3coeff (ZMod 3)

/-- Numeric position of a normalized representative in the 41-entry table. -/
def normCode0 : NormRep → Nat
  | .zero => 0
  | .slot0 a b c => 1 + a.val * 9 + b.val * 3 + c.val
  | .slot1 a b => 28 + a.val * 3 + b.val
  | .slot2 a => 37 + a.val
  | .slot3 => 40

end Zpd.FzpdM2.ExamplesF3.FS3
