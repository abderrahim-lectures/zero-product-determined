import Research.Zpd.PaperNullstellensatzM2NearHalfMinimalAssembly
import Research.Zpd.PaperNullstellensatzM2ScalarCocycle
import Research.Zpd.PaperNullstellensatzM2LowBoundary

/- Named arithmetic certificates end with `done`, as required by the strict
proof-block audit; suppress the corresponding linter's false-positive warning
when `omega` has already closed the certificate. -/
set_option linter.unusedTactic false

/-!
# Paired lower and near-half minimal witnesses at the even boundary

P149 obtains a lower minimal detected set and a near-half minimal detected set
from two independent closures.  This module links the two witnesses through a
residual.  Subtract the local scalar at a minimum-rank lower witness `A`.  A
minimal detected set `C` of that nonzero residual is also source-minimal, its
source scalar differs from the scalar at `A`, and the residual union gap gives
`q + 2 ≤ (A ∪ C).card`.

The minimum-rank choice is essential.  If `C` failed the near-half bound, the
union gap and the elementary union-cardinality estimate would imply
`C.card < A.card`, making `C` a smaller lower witness.  Thus the same `C` is
near-half and has rank at least `A`.  The conclusion is a paired scalar-gap
normal form, not a proof that the remaining configuration is impossible.

Source anchors: `papers/zpd-nullstellensatz-m2.tex`, item `thm:source`, and
`sources/BajukBresarFagundesIoppolo2024.md`, Theorem 4.5.  The partition and
minimal-detected machinery is the canonical formal implementation of the
proportionality step in that proof; no declaration here modifies the recalled
source statement.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PairedNearHalfGap

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.DepthThreeLower
open Zpd.PaperM2.NearHalfMinimalAssembly

universe u

variable {F : Type u} [Field F]

/-- Refine a nonzero residual formed at a source-minimal set `A`.  The
resulting residual-minimal set `C` is source-minimal, has a different local
scalar, and satisfies the residual union gap with `A`.  The half-rank bound
makes every displayed partition allowed at depth `q + 2`. -/
theorem exists_residualMinimal_sourceMinimal_scalarGap
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A : Finset (Fin (2 * q))}
    (hAmin : MinimalDetected α A) (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ (C : Finset (Fin (2 * q))) (lamA lamC : F),
      (∀ σ, partSum β A σ = lamA * partSum α A σ) ∧
      MinimalDetected (residual α β lamA) C ∧ MinimalDetected α C ∧
      C.card ≤ q ∧ (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      lamC ≠ lamA ∧ q + 2 ≤ (A ∪ C).card := by
  have hAhalf : A.card ≤ q :=
    Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even hAmin
  have hAallowed : A.card < q + 2 := by omega; done
  obtain ⟨lamA, hA⟩ := hP A hAallowed
  have hresne : residual α β lamA ≠ 0 := by
    intro hzero
    apply hnot
    refine ⟨lamA, ?_⟩
    funext σ
    have hσ := congrFun hzero σ
    change β σ - lamA * α σ = 0 at hσ
    change β σ = lamA * α σ
    exact sub_eq_zero.mp hσ
  have huniv : Detected (residual α β lamA) Finset.univ :=
    Zpd.PaperM2.LowBoundary.detected_univ_of_ne_zero hresne
  obtain ⟨C, _hCuniv, hCminRes⟩ := exists_minimalDetected_subset huniv
  have hChalf : C.card ≤ q :=
    Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even hCminRes
  have hCallowed : C.card < q + 2 := by omega; done
  have hPres : PartitionProp α (residual α β lamA) (q + 2) :=
    partitionProp_residual hP lamA
  have hCmin : MinimalDetected α C :=
    Zpd.PaperM2.ScalarCocycle.minimalDetected_source_of_target
      hPres hCallowed hCminRes
  obtain ⟨lamC, hC⟩ := hP C hCallowed
  have hne : lamC ≠ lamA :=
    (detected_residual_iff_scalar_ne hCmin.1 hC).mp hCminRes.1
  have hgap : q + 2 ≤ (A ∪ C).card :=
    union_card_ge_of_detected_residual hP hAmin.1 hA hCminRes.1
  exact ⟨C, lamA, lamC, hA, hCminRes, hCmin, hChalf, hC, hne, hgap⟩

/-- Link a lower witness to a near-half witness with a different scalar.  The
lower set is selected with minimum cardinality among all lower minimal
sets.  The output also records that minimality property, the residual
minimality of the near-half set, rank order, and the exact union and
intersection gaps. -/
theorem exists_lower_nearHalf_scalarGap
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2))
    (hlower : HasLowerMinimalDetected (q := q) α)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ (A C : Finset (Fin (2 * q))) (lamA lamC : F),
      MinimalDetected α A ∧ A.card < q ∧
      (∀ T : Finset (Fin (2 * q)), MinimalDetected α T → T.card < q →
        A.card ≤ T.card) ∧
      MinimalDetected (residual α β lamA) C ∧ MinimalDetected α C ∧
      C.card ≤ q ∧ A.card ≤ C.card ∧ q + 2 ≤ 2 * C.card ∧
      (∀ σ, partSum β A σ = lamA * partSum α A σ) ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      lamC ≠ lamA ∧ q + 2 ≤ (A ∪ C).card ∧
      q + 2 + (A ∩ C).card ≤ A.card + C.card := by
  let lowers : Finset (Finset (Fin (2 * q))) :=
    Finset.univ.filter (fun T => MinimalDetected α T ∧ T.card < q)
  have hnonempty : lowers.Nonempty := by
    obtain ⟨T, hTmin, hTcard⟩ := hlower
    exact ⟨T, Finset.mem_filter.mpr
      ⟨Finset.mem_univ T, hTmin, hTcard⟩⟩
  obtain ⟨A, hAmem, hAleast⟩ :=
    lowers.exists_min_image (fun T => T.card) hnonempty
  have hAdata : MinimalDetected α A ∧ A.card < q :=
    (Finset.mem_filter.mp hAmem).2
  have hAmin : MinimalDetected α A := hAdata.1
  have hAcard : A.card < q := hAdata.2
  have hAleast' : ∀ T : Finset (Fin (2 * q)), MinimalDetected α T →
      T.card < q → A.card ≤ T.card := by
    intro T hTmin hTcard
    exact hAleast T (Finset.mem_filter.mpr
      ⟨Finset.mem_univ T, hTmin, hTcard⟩)
  obtain ⟨C, lamA, lamC, hA, hCminRes, hCmin, hChalf, hC, hne, hgap⟩ :=
    exists_residualMinimal_sourceMinimal_scalarGap hP hAmin hnot
  have hsum : q + 2 ≤ A.card + C.card := by
    have hule := Finset.card_union_le A C
    omega; done
  have hACcard : A.card ≤ C.card := by
    by_contra hnotle
    have hClt : C.card < A.card := Nat.lt_of_not_ge hnotle
    have hClower : C.card < q := lt_trans hClt hAcard
    exact hnotle (hAleast' C hCmin hClower)
  have hCnear : q + 2 ≤ 2 * C.card := by
    by_contra hnotnear
    have hCsmall : 2 * C.card < q + 2 := Nat.lt_of_not_ge hnotnear
    have hClt : C.card < A.card := by omega; done
    have hClower : C.card < q := lt_trans hClt hAcard
    have hAge := hAleast' C hCmin hClower
    exact (Nat.not_le_of_gt hClt) hAge
  have hinter : q + 2 + (A ∩ C).card ≤ A.card + C.card := by
    have hid := Finset.card_union_add_card_inter A C
    omega; done
  exact ⟨A, C, lamA, lamC, hAmin, hAcard, hAleast', hCminRes, hCmin,
    hChalf, hACcard, hCnear, hA, hC, hne, hgap, hinter⟩

/-- A minimal four-set has a differently scaled partner in a narrow top band.
The inequality `q + 2 ≤ 4 + C.card` is the non-truncated form of
`q - 2 ≤ C.card`.  In particular, for `q ≥ 8` this is strictly stronger than
the generic near-half bound `q + 2 ≤ 2 * C.card`. -/
theorem exists_topBand_scalarGap_of_minimalDetected_four
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A : Finset (Fin (2 * q))}
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ (C : Finset (Fin (2 * q))) (lamA lamC : F),
      MinimalDetected (residual α β lamA) C ∧ MinimalDetected α C ∧
      C.card ≤ q ∧ q + 2 ≤ 4 + C.card ∧
      (∀ σ, partSum β A σ = lamA * partSum α A σ) ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      lamC ≠ lamA ∧ q + 2 ≤ (A ∪ C).card := by
  obtain ⟨C, lamA, lamC, hA, hCminRes, hCmin, hChalf, hC, hne, hgap⟩ :=
    exists_residualMinimal_sourceMinimal_scalarGap hP hAmin hnot
  have hsum : q + 2 ≤ A.card + C.card := by
    have hule := Finset.card_union_le A C
    omega; done
  have htop : q + 2 ≤ 4 + C.card := by
    rw [← hAcard]
    exact hsum
  exact ⟨C, lamA, lamC, hCminRes, hCmin, hChalf, htop, hA, hC, hne, hgap⟩

/-- Non-proportionality alone supplies the lower premise through P149.  The
result is therefore an unconditional normal form for every counterexample to
`DepthFourPartitionProperty`, with all remaining geometric content retained
in the paired witnesses. -/
theorem exists_lower_nearHalf_scalarGap_of_not_exists_smul
    {q : ℕ} (hq : 1 ≤ q) {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ (A C : Finset (Fin (2 * q))) (lamA lamC : F),
      MinimalDetected α A ∧ A.card < q ∧
      (∀ T : Finset (Fin (2 * q)), MinimalDetected α T → T.card < q →
        A.card ≤ T.card) ∧
      MinimalDetected (residual α β lamA) C ∧ MinimalDetected α C ∧
      C.card ≤ q ∧ A.card ≤ C.card ∧ q + 2 ≤ 2 * C.card ∧
      (∀ σ, partSum β A σ = lamA * partSum α A σ) ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      lamC ≠ lamA ∧ q + 2 ≤ (A ∪ C).card ∧
      q + 2 + (A ∩ C).card ≤ A.card + C.card := by
  have hlower : HasLowerMinimalDetected (q := q) α :=
    (hasLower_and_nearHalf_of_not_exists_smul hq hP hnot).1
  exact exists_lower_nearHalf_scalarGap hP hlower hnot

end Zpd.PaperM2.PairedNearHalfGap
