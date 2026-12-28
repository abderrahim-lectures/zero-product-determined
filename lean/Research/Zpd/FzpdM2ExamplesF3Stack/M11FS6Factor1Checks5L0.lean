import M11FS6Factor1
import M11FS6FastFactor1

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
namespace Zpd.FzpdM2.ExamplesF3.FS6
open Zpd.FzpdM2.ExamplesF3
local notation "F3" => ZMod 3
local notation "α" => fs6coeff (ZMod 3)

/-- Kernel checks for one block of fixed first normalized matrices. -/
lemma factor1_check_25 : factorCheckOuter1 (.slot0 2 2 0) = true := by
  rw [factorCheckOuter1_eq_fast]
  with_unfolding_all rfl

end Zpd.FzpdM2.ExamplesF3.FS6
