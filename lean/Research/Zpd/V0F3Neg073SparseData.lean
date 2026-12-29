import Research.Zpd.V0F3Neg073Data


open scoped BigOperators
open Matrix
open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3
open Zpd.FzpdM2.Squarefree4
open Zpd.FZPDM2.V0Dim
open Module

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073

local notation "F3" => ZMod 3

/-- Exactly the nonzero tensor entries, grouped by output coordinate. -/
def sparseEntries : Fin 4 → List ((Fin 4 → Fin 4) × Nat) :=
  ![[(![1,1,2,2],1),(![1,2,1,2],2),(![2,1,2,1],2),(![2,1,3,3],2),(![2,2,1,1],1),(![2,3,1,3],1),(![3,1,2,3],1),(![3,2,1,3],2),(![3,2,3,1],1),(![3,3,2,1],2)],[(![1,1,2,3],2),(![1,1,3,2],1),(![1,2,1,3],1),(![1,2,3,1],1),(![1,3,1,2],2),(![1,3,2,1],2),(![2,1,3,1],1),(![2,3,1,1],2),(![3,1,2,1],2),(![3,2,1,1],1)],[(![1,2,3,2],2),(![1,3,2,2],1),(![2,1,2,3],2),(![2,1,3,2],2),(![2,2,1,3],1),(![2,2,3,1],2),(![2,3,1,2],1),(![2,3,2,1],1),(![3,1,2,2],2),(![3,2,1,2],1)],[(![1,1,2,2],1),(![1,2,1,2],2),(![1,2,3,3],2),(![1,3,2,3],1),(![2,1,2,1],2),(![2,2,1,1],1),(![3,1,2,3],2),(![3,1,3,2],1),(![3,2,1,3],1),(![3,3,1,2],2)]]

/-- The sparse view is definitionally the canonical coordinate-entry list. -/
lemma sparseEntries_spec : ∀ out, sparseEntries out = canonicalCoordEntries tensor out :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert073
