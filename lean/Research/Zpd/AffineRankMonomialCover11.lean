import Research.Zpd.AffineRankMonomialCover11Span
import Research.Zpd.AffineRankMonomialCover11Dim

/-!
# The eleven-subspace covering lemma `lem:cover11`

This module combines the spanning half `cover11_span_eq_top` and the
dimension half `cover11_from_span` into the paper's statement
`Cover11Statement K`: for every nonzero functional `σ` on `K_S` killing
`K^{(1)}`, the unit slice `S_σ` spans `K_S` and `dim D_1(σ) = 43`.
-/

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false

namespace ZpdAffineRank
namespace Monomial

variable {K : Type*} [Field K] [CharP K 2]

/-- Lemma `lem:cover11` over every field of characteristic two. -/
theorem cover11_statement : Cover11Statement K :=
  cover11_from_span (K := K)
    (fun σ hσne hσKOne => cover11_span_eq_top σ hσne hσKOne)

end Monomial
end ZpdAffineRank
