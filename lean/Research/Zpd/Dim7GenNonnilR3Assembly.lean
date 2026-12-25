import Research.Zpd.Dim7GenNonnilR3b
import Research.Zpd.Dim7GenNonnilR3a


/-!
# Complete `r = 3` case split for `thm:nonnilpotent`

Combines the three dimension triples `(2,1,1)`, `(1,1,2)`, `(1,2,1)` of
`dim C = 3` into a single disjunction of isomorphisms to `R3a`, `R3b`,
`R3c`, or `R3d`.
-/

open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

/-- Every non-nilpotent decomposition-class algebra with a nonzero idempotent
`e` whose Peirce corner `C = (1-e)A(1-e)` has dimension `3` is isomorphic to
one of `R3a`, `R3b`, `R3c`, `R3d`. -/
theorem r3_classification (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 3) :
    IsIso A (R3a (K := K)) ∨ IsIso A (R3b (K := K)) ∨
      IsIso A (R3c (K := K)) ∨ IsIso A (R3d (K := K)) := by
  rcases dimC_eq_three_dims A e he hne hA hr with
    ⟨hS, hX, hY⟩ | ⟨hS, hX, hY⟩ | ⟨hS, hX, hY⟩
  · rcases isIso_R3a_or_R3d_of_211 A e he hne hA hS hX hY hr with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inl (isIso_R3b_of_112 A e he hne hA hS hX hY hr))
  · exact Or.inr (Or.inr (Or.inl (isIso_R3c_of_121 A e he hne hA hS hX hY hr)))

end ZpdGenNonnil
