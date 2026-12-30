import Research.Zpd.PaperNullstellensatzM2PairedNearHalfGap

/- Named natural-number certificates end with `done` for the strict audit. -/
set_option linter.unusedTactic false

/-!
# Universal near-half purification of a paired residual

P150 constructs one near-half minimal set in the residual at a minimum-rank
lower witness `A`.  The same argument in fact applies to *every* minimal set
of that residual.  Such a set is source-minimal, has rank between `A.card`
and `q`, satisfies the near-half inequality, and carries a scalar different
from the scalar at `A`.  The residual block sum has the corresponding exact
scalar-gap formula.

Complement detection then supplies a second disjoint residual-minimal set,
and the universal theorem purifies that partner as well.  Their disjoint
union is outside the allowed partition range.  This is a new normal form for
a hypothetical non-proportional pair, not a proof of proportionality.  No
reverse `PartitionProp` is available: near-half and strict-lower overlap, and
the purification supplies neither a strict-lower nor a no-lower hypothesis.

Source anchors: `papers/zpd-nullstellensatz-m2.tex`, item `thm:source`, and
`sources/BajukBresarFagundesIoppolo2024.md`, Theorem 4.5.  The theorem below
only refines the canonical partition-pair normal form used in that proof.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ResidualNearHalfPurification

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.NearHalfMinimalAssembly

universe u

variable {F : Type u} [Field F]

/-- Every minimal detected set of the residual at a minimum-rank lower
witness lies in the near-half band and has the expected scalar gap.  The
minimum-rank hypothesis is universally quantified over all lower source-
minimal sets; no chosen residual witness or hidden existence premise occurs. -/
theorem residualMinimal_band_and_scalarGap_of_minimumLower
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A D : Finset (Fin (2 * q))}
    {lamA : F} (hAmin : MinimalDetected α A) (hAcard : A.card < q)
    (hAleast : ∀ T : Finset (Fin (2 * q)), MinimalDetected α T →
      T.card < q → A.card ≤ T.card)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hDmin : MinimalDetected (residual α β lamA) D) :
    ∃ lamD : F,
      MinimalDetected α D ∧ A.card ≤ D.card ∧ D.card ≤ q ∧
      q + 2 ≤ 2 * D.card ∧
      (∀ σ, partSum β D σ = lamD * partSum α D σ) ∧ lamD ≠ lamA ∧
      lamD - lamA ≠ 0 ∧
      (∀ σ, partSum (residual α β lamA) D σ =
        (lamD - lamA) * partSum α D σ) ∧
      q + 2 ≤ (A ∪ D).card ∧
      q + 2 + (A ∩ D).card ≤ A.card + D.card := by
  -- Minimal detected sets at even length have at most half the labels.
  have hDhalf : D.card ≤ q :=
    Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even hDmin
  have hDallowed : D.card < q + 2 := by omega; done
  -- The forward residual relation descends residual-minimality to the source.
  have hPres : PartitionProp α (residual α β lamA) (q + 2) :=
    partitionProp_residual hP lamA
  have hDsource : MinimalDetected α D :=
    Zpd.PaperM2.ScalarCocycle.minimalDetected_source_of_target
      hPres hDallowed hDmin
  obtain ⟨lamD, hD⟩ := hP D hDallowed
  -- Residual detection is exactly separation from the subtracted scalar.
  have hDne : lamD ≠ lamA :=
    (detected_residual_iff_scalar_ne hDsource.1 hD).mp hDmin.1
  have hDscalarGap : lamD - lamA ≠ 0 := sub_ne_zero.mpr hDne
  have hDgap : q + 2 ≤ (A ∪ D).card :=
    union_card_ge_of_detected_residual hP hAmin.1 hA hDmin.1
  -- A smaller source-minimal `D` would contradict the choice of `A`.
  have hADcard : A.card ≤ D.card := by
    by_contra hnot
    have hDlt : D.card < A.card := Nat.lt_of_not_ge hnot
    have hDlower : D.card < q := lt_trans hDlt hAcard
    exact hnot (hAleast D hDsource hDlower)
  -- If `D` were below the near-half band, the union gap would make it
  -- strictly smaller than `A`, again contradicting minimum rank.
  have hDnear : q + 2 ≤ 2 * D.card := by
    by_contra hnot
    have hDsmall : 2 * D.card < q + 2 := Nat.lt_of_not_ge hnot
    have hsum : q + 2 ≤ A.card + D.card :=
      hDgap.trans (Finset.card_union_le A D)
    have hDlt : D.card < A.card := by omega; done
    have hDlower : D.card < q := lt_trans hDlt hAcard
    have hAge := hAleast D hDsource hDlower
    exact (Nat.not_le_of_gt hDlt) hAge
  have hresFormula : ∀ σ, partSum (residual α β lamA) D σ =
      (lamD - lamA) * partSum α D σ := by
    intro σ
    calc
      partSum (residual α β lamA) D σ =
          partSum β D σ - lamA * partSum α D σ :=
        partSum_residual α β lamA D σ
      _ = lamD * partSum α D σ - lamA * partSum α D σ := by rw [hD σ]
      _ = (lamD - lamA) * partSum α D σ := by ring
  have hinter : q + 2 + (A ∩ D).card ≤ A.card + D.card := by
    have hid := Finset.card_union_add_card_inter A D
    omega; done
  exact ⟨lamD, hDsource, hADcard, hDhalf, hDnear, hD, hDne,
    hDscalarGap, hresFormula, hDgap, hinter⟩

/-- Zero-total non-proportionality supplies two disjoint residual-minimal
sets, both in the near-half band and both source-minimal.  Their source
scalars differ from the scalar at the minimum-rank lower witness `A`, their
residual scalar-gap formulas are explicit, and their disjoint union is
necessarily outside the allowed partition range.  No reverse partition
relation is used. -/
theorem exists_disjoint_nearHalf_residual_zeroTotal_of_not_exists_smul
    {q : ℕ} (hq : 1 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2))
    (hsumα : (∑ σ, α σ) = 0) (hsumβ : (∑ σ, β σ) = 0)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ (A C D : Finset (Fin (2 * q))) (lamA lamC lamD : F),
      MinimalDetected α A ∧ A.card < q ∧
      (∀ T : Finset (Fin (2 * q)), MinimalDetected α T →
        T.card < q → A.card ≤ T.card) ∧
      MinimalDetected (residual α β lamA) C ∧
      MinimalDetected (residual α β lamA) D ∧
      MinimalDetected α C ∧ MinimalDetected α D ∧ Disjoint C D ∧
      A.card ≤ C.card ∧ A.card ≤ D.card ∧ C.card ≤ q ∧ D.card ≤ q ∧
      q + 2 ≤ 2 * C.card ∧ q + 2 ≤ 2 * D.card ∧
      (∀ σ, partSum β A σ = lamA * partSum α A σ) ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      (∀ σ, partSum β D σ = lamD * partSum α D σ) ∧
      lamC ≠ lamA ∧ lamD ≠ lamA ∧
      lamC - lamA ≠ 0 ∧ lamD - lamA ≠ 0 ∧
      (∀ σ, partSum (residual α β lamA) C σ =
        (lamC - lamA) * partSum α C σ) ∧
      (∀ σ, partSum (residual α β lamA) D σ =
        (lamD - lamA) * partSum α D σ) ∧
      q + 2 ≤ (A ∪ C).card ∧ q + 2 ≤ (A ∪ D).card ∧
      q + 2 + (A ∩ C).card ≤ A.card + C.card ∧
      q + 2 + (A ∩ D).card ≤ A.card + D.card ∧
      (C ∪ D).card = C.card + D.card ∧ q + 2 ≤ (C ∪ D).card ∧
      (∑ σ, residual α β lamA σ) = 0 := by
  -- P150 chooses `A` with minimum rank and one residual-minimal partner `C`.
  obtain ⟨A, C, lamA, lamC, hAmin, hAcard, hAleast, hCminRes,
    hCmin, hChalf, hACcard, hCnear, hA, hC, hCne, hCgap, hCinter⟩ :=
    Zpd.PaperM2.PairedNearHalfGap.exists_lower_nearHalf_scalarGap_of_not_exists_smul
      hq hP hnot
  -- Complement detection supplies a second residual-minimal partner disjoint
  -- from `C`; no proportionality in the reverse direction is needed.
  obtain ⟨D, hDminRes, hCD, _hDhalf0⟩ :=
    Zpd.PaperM2.MinimalComplement.exists_disjoint_minimalDetected_of_MinimalDetected_even
      hCminRes
  obtain ⟨lamD, hDmin, hADcard, hDhalf, hDnear, hD, hDne,
    hDscalarGap, hDformula, hDgap, hDinter⟩ :=
    residualMinimal_band_and_scalarGap_of_minimumLower
      hP hAmin hAcard hAleast hA hDminRes
  have hCscalarGap : lamC - lamA ≠ 0 := sub_ne_zero.mpr hCne
  have hCformula : ∀ σ, partSum (residual α β lamA) C σ =
      (lamC - lamA) * partSum α C σ := by
    intro σ
    calc
      partSum (residual α β lamA) C σ =
          partSum β C σ - lamA * partSum α C σ :=
        partSum_residual α β lamA C σ
      _ = lamC * partSum α C σ - lamA * partSum α C σ := by rw [hC σ]
      _ = (lamC - lamA) * partSum α C σ := by ring
  -- Disjointness makes the union cardinality exact; the two near-half bounds
  -- then force the union outside the allowed range independently of scalars.
  have hCDcard : (C ∪ D).card = C.card + D.card :=
    Finset.card_union_of_disjoint hCD
  have hCDgap : q + 2 ≤ (C ∪ D).card := by omega; done
  -- Both original totals vanish, so subtracting a scalar multiple preserves
  -- the zero-total condition on the residual.
  have hsumRes : (∑ σ, residual α β lamA σ) = 0 := by
    unfold PartitionKernel.residual
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumα, hsumβ]
    ring
  exact ⟨A, C, D, lamA, lamC, lamD, hAmin, hAcard, hAleast,
    hCminRes, hDminRes, hCmin, hDmin, hCD, hACcard, hADcard,
    hChalf, hDhalf, hCnear, hDnear, hA, hC, hD, hCne, hDne,
    hCscalarGap, hDscalarGap, hCformula, hDformula,
    hCgap, hDgap, hCinter, hDinter,
    hCDcard, hCDgap, hsumRes⟩

/-- The purification cannot be strengthened to absence of lower witnesses.
For every `q ≥ 4`, `n = q - 1` is simultaneously near-half and strict-lower. -/
theorem nearHalf_and_strictLower_overlap {q : ℕ} (hq : 4 ≤ q) :
    ∃ n : ℕ, q + 2 ≤ 2 * n ∧ n < q := by
  refine ⟨q - 1, ?_, ?_⟩
  · omega; done
  · omega; done

end Zpd.PaperM2.ResidualNearHalfPurification
