import Research.Zpd.AffineRankA4K4S0
import Research.Zpd.AffineRankA4A4F2
import Research.Zpd.AffineRankA4FieldTransport

/-!
# `thm:a4-s0` over every field

Assembly of `Statement_thm_a4_s0` from the two field branches proved in
`AffineRankA4K4S0.lean` (fields with an element `c ≠ 0, 1`, i.e. all fields
except `𝔽₂`) and `AffineRankA4A4F2.lean` (the characteristic-two field
`ZMod 2`, by the incidence argument), using the ring-equivalence transport
and field dichotomy of `AffineRankA4FieldTransport.lean`.
-/

namespace ZpdPaperAudit

/-- Theorem `thm:a4-s0`: every affine codimension-three subspace of `K_4`
meets rank at most two, over every field. -/
theorem paper_thm_a4_s0 {K : Type*} [Field K] :
    Statement_thm_a4_s0 (K := K) := by
  apply ZpdAssembly.statement_thm_a4_s0_fieldSplit (K := K)
  · intro K _ hcard
    exact ZpdA4S0.statement_thm_a4_s0_of_card (K := K) hcard
  · exact F2A4.statement_thm_a4_s0_F2

end ZpdPaperAudit
