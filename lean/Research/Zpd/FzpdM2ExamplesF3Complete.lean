import M11ExamplesF3Assembly

/-!
# Canonical entry point for `prop:examples-f3`

The auxiliary normalized-factor and lower-rank certificates live under
`lean/Research/Zpd/FzpdM2ExamplesF3Stack/`.  This module exposes the
assembled unconditional theorem for the four explicit negative quartic
forms over `Z_3`.
-/

namespace Zpd.FzpdM2.ExamplesF3

/-- Unconditional `prop:examples-f3` for the four explicit forms `fC`, `fs3`,
`fs6` and `fdense` over `ZMod 3`. -/
theorem paper_prop_examples_f3_canonical :
    Zpd.FzpdM2.Statement_examples_f3 :=
  paper_prop_examples_f3

end Zpd.FzpdM2.ExamplesF3
