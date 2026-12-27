import Research.Zpd.FzpdM2WordSpaceDecomp

/-!
# Unconditional Theorem B and its consequence

The word-space lemma is now proved in `WordSpaceDecomp`, so the earlier
conditional reductions specialize to the exact paper statements with no
remaining hypotheses.
-/

namespace Zpd.FzpdM2.TheoremB

open Zpd.FzpdM2
open Zpd.FzpdM2.WordSpace

universe u

/-- Unconditional `thm:theoremB` in the exact ledger formulation. -/
theorem paper_theoremB : Statement_theoremB.{u} :=
  paper_theoremB_of_word_space paper_word_space

/-- Unconditional `cor:theoremB-consequence` in the exact ledger formulation. -/
theorem paper_theoremB_consequence : Statement_theoremB_consequence.{u} :=
  paper_theoremB_consequence_of_theoremB paper_theoremB

end Zpd.FzpdM2.TheoremB

#print axioms Zpd.FzpdM2.TheoremB.paper_theoremB
#print axioms Zpd.FzpdM2.TheoremB.paper_theoremB_consequence
