import Research.Zpd.PaperAffineRankMonomial
import Research.Zpd.AffineRankMonomialCodim2Proof

/-!
# Paper-level links for `lem:codim2` and `thm:upper41`

This module records what is proved of `lem:codim2` in
`AffineRankMonomialCodim2Proof`:
- the backward implication holds over every field;
- the forward implication holds over fields with two elements (in particular
  `F₂`) and over any field satisfying the explicit slice-constancy property
  `SliceConstOnZ K`;
- the paper's forward argument for general fields is not valid as written,
  because `lam z ≠ b1` for all `z ∈ Z_σ` does not force `lam` to be constant on
  `Z_σ` over a field with more than two elements.
The module also derives `thm:upper41` over `F₂` and over fields satisfying
`SliceConstOnZ`.
-/

namespace ZpdAffineRank
namespace Monomial

/-- The backward implication of Item 7 (`lem:codim2`) over every field. -/
theorem paper_codim2_backward (K : Type*) [Field K] :
    ExistsGoodSigma K → HasAvoidingDim42 K :=
  lem_codim2_backward K

/-- The forward implication of Item 7 (`lem:codim2`) given the explicit
slice-constancy property. -/
theorem paper_codim2_forward_of_slice (K : Type*) [Field K]
    (hslice : SliceConstOnZ K) :
    HasAvoidingDim42 K → ExistsGoodSigma K :=
  lem_codim2_forward_of_slice K hslice

/-- Item 7 (`lem:codim2`) over any field satisfying `SliceConstOnZ`. -/
theorem paper_codim2_of_slice (K : Type*) [Field K]
    (hslice : SliceConstOnZ K) : PaperCodim2Statement K :=
  lem_codim2_of_slice K hslice

/-- Item 7 (`lem:codim2`) over any field in which every element is `0` or `1`. -/
theorem paper_codim2_of_field_two (K : Type*) [Field K]
    (hK : ∀ x : K, x = 0 ∨ x = 1) : PaperCodim2Statement K :=
  lem_codim2_of_field_two K hK

/-- Item 7 (`lem:codim2`) over `F₂`, unconditionally. -/
theorem paper_codim2_f2 : PaperCodim2Statement F2 :=
  lem_codim2_f2

/-- Item 9 (`thm:upper41`) over fields satisfying `SliceConstOnZ`. -/
theorem paper_upper41_of_slice (K : Type*) [Field K] [CharP K 2]
    (hslice : SliceConstOnZ K) : PaperUpper41Statement K :=
  paper_upper41_of_codim2 K (paper_codim2_of_slice K hslice)

/-- Item 9 (`thm:upper41`) over `F₂`, unconditionally (using the proof of
Item 8 `lem:cover11` and Item 7 over `F₂`). -/
theorem paper_upper41_f2 : PaperUpper41Statement F2 :=
  paper_upper41_of_codim2 F2 paper_codim2_f2

end Monomial
end ZpdAffineRank
