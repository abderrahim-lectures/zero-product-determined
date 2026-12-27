import Research.Zpd.FzpdM2Char2All
import Research.Zpd.FzpdM2Char2InvFinal

/-! Unconditional `prop:char2-all` from the accepted conjugation invariant. -/

namespace Zpd.FzpdM2.Char2All

universe u

/-- **Proposition `prop:char2-all`**.  The conditional slice assembly is
discharged by the accepted theorem `paper_char2_invariant`; no additional
finite-field or characteristic hypothesis remains. -/
theorem paper_prop_char2_all : Statement_char2_all.{u} := by
  exact paper_prop_char2_all_of_invariant
    Zpd.FzpdM2.Char2Invariant.paper_char2_invariant

end Zpd.FzpdM2.Char2All
