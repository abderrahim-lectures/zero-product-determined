import Research.Zpd.V0F3Neg068Data
import Research.Zpd.V0F3SparseCore

open Zpd Zpd.FzpdM2
open Zpd.FzpdM2.ExamplesF3

set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068

/-- Exactly the nonzero entries of `tensor`, generated from its canonical table. -/
def sparseEntries : Fin 4 → List ((Fin 4 → Fin 4) × Nat) :=
  ![[(![1,1,2,2],1),(![1,2,1,2],1),(![1,2,2,1],1),(![2,1,1,2],1),(![2,1,2,1],1),(![2,1,3,3],2),(![2,2,1,1],1),(![2,3,1,3],2),(![2,3,3,1],2),(![3,1,2,3],1),(![3,2,1,3],1),(![3,2,3,1],2),(![3,3,2,1],2)],[(![1,1,2,3],2),(![1,1,3,2],1),(![1,2,1,3],2),(![1,3,1,2],1),(![2,1,1,3],2),(![2,1,3,1],2),(![2,3,1,1],2),(![3,1,1,2],1),(![3,1,2,1],1),(![3,2,1,1],1)],[(![1,2,2,3],1),(![1,2,3,2],1),(![1,3,2,2],1),(![2,1,2,3],1),(![2,2,1,3],1),(![2,2,3,1],2),(![2,3,2,1],2),(![3,1,2,2],2),(![3,2,1,2],2),(![3,2,2,1],2)],[(![1,1,2,2],1),(![1,2,1,2],1),(![1,2,2,1],1),(![1,2,3,3],2),(![1,3,2,3],2),(![1,3,3,2],2),(![2,1,1,2],1),(![2,1,2,1],1),(![2,2,1,1],1),(![3,1,2,3],1),(![3,1,3,2],2),(![3,2,1,3],1),(![3,3,1,2],2)]]

/-- Declaration `sparseEntries_spec` for the sparse V0/F3 representative-68 certificate. -/
lemma sparseEntries_spec : ∀ out, sparseEntries out = canonicalCoordEntries tensor out :=
  of_decide_eq_true rfl

end Zpd.FzpdM2.ExamplesF3.V0Negative.Cert068
