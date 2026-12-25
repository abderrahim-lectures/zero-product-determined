import Research.Zpd.AffineRankMonomialS0Verify

/-!
# Summary of the verified finite good-set certificates
-/

set_option linter.unusedVariables false

namespace ZpdAffineRank
namespace Monomial
namespace S0Finite

/-- For every nonzero twenty-bit code `s` there is a valid five-group certificate
`c` such that no pair `x, s ^^^ x` of distinct nondegenerate codes can cover all
five `W_⊥`-systems of `c`. -/
theorem finite_good_certificate (s : Nat) (hs : s ≠ 0) (hslt : s < 2^20) :
    ∃ c ∈ certList, ValidCert c ∧
      ∀ x : Nat, x < 2^20 →
        (∀ t < c.ws.length,
          allNot x (c.ws.getD t []) = true ∨
            allNot (s ^^^ x) (c.ws.getD t []) = true) →
        x = 0 ∨ x = s := by
  obtain ⟨c, hcmem, hgood⟩ := exists_good_cert s hslt
  refine ⟨c, hcmem, certList_valid c hcmem, ?_⟩
  intro x hxlt hcover
  exact goodNat_pair_sound c (certList_valid c hcmem) s x hs hslt hxlt hgood hcover

end S0Finite
end Monomial
end ZpdAffineRank
