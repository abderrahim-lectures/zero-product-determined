import Research.Zpd.Dim7GenNonnilLowRank

/-!
# Idempotents and corner-dimension cases for `Alg7Gen`

The unitization/idempotent-lifting argument is already generic in
`Dim7Idempotent`; this module only specializes it to the `Alg7Gen` carrier and
connects its power span with `Zpd.Dim7Gen.apow`.
-/

open Zpd.Dim7

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

/-- The `(n+1)`-st power span in the generic carrier. -/
noncomputable def algPowGen (A : Alg7Gen K) : ℕ → Submodule K (V7 K) :=
  fun n => ZpdDim7Idem.powSubG (K := K) (AlgCarrier A) n

lemma algPowGen_succ (A : Alg7Gen K) (n : ℕ) :
    algPowGen A (n + 1) = powStep A (algPowGen A n) := by
  rfl

lemma algPowGen_eq_apow (A : Alg7Gen K) : ∀ n : ℕ, algPowGen A n = apow A n
  | 0 => rfl
  | n + 1 => by
      rw [algPowGen_succ, algPowGen_eq_apow A n]
      rfl

/-- Every nonnilpotent `Alg7Gen` has a nonzero idempotent. -/
theorem exists_nonzero_idempotent_of_not_nilpotent (A : Alg7Gen K)
    (h : ¬ IsNilpotentAlg A) :
    ∃ e : V7 K, e ≠ 0 ∧ A.mul e e = e := by
  have hpow : ¬ ∃ m : ℕ, ZpdDim7Idem.powSubG (K := K) (AlgCarrier A) m = ⊥ := by
    intro hex
    apply h
    rcases hex with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h1 : algPowGen A m = ⊥ := hm
    rw [algPowGen_eq_apow A m] at h1
    exact h1
  obtain ⟨e, he_ne, he_idem⟩ :=
    ZpdDim7Idem.exists_nonzero_idempotent_generic (K := K) (B := AlgCarrier A) hpow
  refine ⟨(show V7 K from e), ?_, ?_⟩
  · exact he_ne
  · change e * e = e
    exact he_idem

/-- Carrier form of nonzero-idempotent existence. -/
lemma exists_nonzero_idempotent_carrier_gen (A : Alg7Gen K)
    (hnon : IsNonNilpotentAlg A) :
    ∃ e : AlgCarrier A, e ≠ 0 ∧ e * e = e := by
  obtain ⟨e, hne, he⟩ := exists_nonzero_idempotent_of_not_nilpotent A hnon
  refine ⟨show AlgCarrier A from e, ?_, ?_⟩
  · exact hne
  · change A.mul e e = e
    exact he

/-- For a nonnilpotent decomposition-class `Alg7Gen`, some nonzero idempotent
has corner dimension two, three, four, or six. -/
theorem dimC_cases_nonNilpotent_gen (A : Alg7Gen K)
    (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A) :
    ∃ e : AlgCarrier A, e ≠ 0 ∧ e * e = e ∧
      (Module.finrank K (ZpdPeirce.C (K := K) e) = 2 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 3 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 4 ∨
       Module.finrank K (ZpdPeirce.C (K := K) e) = 6) := by
  obtain ⟨e, hne, he⟩ := exists_nonzero_idempotent_carrier_gen A hnon
  refine ⟨e, hne, he, ?_⟩
  have hc := dimC_cases A e he hne hA
  have h5 := finrank_C_ne_five A e he hne hA
  rcases hc with h2 | h3 | h4 | h5' | h6
  · exact Or.inl h2
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr (Or.inl h4))
  · exact absurd h5' h5
  · exact Or.inr (Or.inr (Or.inr h6))

/-- If the idempotent supplied by the preceding dimension split does not have
corner dimension six, the seven low-rank models suffice. -/
theorem nonnilpotent_disjunction_of_dimC_ne_six (A : Alg7Gen K)
    (hnon : IsNonNilpotentAlg A) (hA : InDecompClass A)
    (h6 : ¬ ∃ e : AlgCarrier A, e ≠ 0 ∧ e * e = e ∧
      Module.finrank K (ZpdPeirce.C (K := K) e) = 6) :
    Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR2 (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3a (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3b (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3c (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR3d (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR4i (K := K)) ∨
      Zpd.Dim7Gen.IsIso A (Zpd.Dim7Gen.mR4p (K := K)) := by
  obtain ⟨e, hne, he, h2 | h3 | h4 | h6'⟩ := dimC_cases_nonNilpotent_gen A hnon hA
  · exact nonnilpotent_disjunction_of_exists_dimC_le_four A hA
      ⟨e, hne, he, Or.inl h2⟩
  · exact nonnilpotent_disjunction_of_exists_dimC_le_four A hA
      ⟨e, hne, he, Or.inr (Or.inl h3)⟩
  · exact nonnilpotent_disjunction_of_exists_dimC_le_four A hA
      ⟨e, hne, he, Or.inr (Or.inr h4)⟩
  · exact absurd ⟨e, hne, he, h6'⟩ h6

end ZpdGenNonnil
