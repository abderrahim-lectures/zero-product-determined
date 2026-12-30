import Research.Zpd.PaperNullstellensatzM2PairedResidualScalarDichotomy
import Research.Zpd.PaperNullstellensatzM2Q6EqualityGeometry

/-!
# Refinement of the deficiency-two paired-residual alternative

If the two deficiency-two partners have the same original scalar, subtract
that common scalar.  The four-set `A` is minimal for this residual, so its
complement `C ∪ D` is residual-detected.  A residual-minimal subset `E` is
also source-minimal.  Its scalar differs from the common partner scalar, and
the two scalar-gap inequalities therefore give

* `4 + (E ∩ C).card ≤ E.card`;
* `4 + (E ∩ D).card ≤ E.card`.

Since `C,D` are disjoint and cover `E`, these bounds imply `8 ≤ E.card`.
The even-boundary minimal-set bound gives `E.card ≤ q`.  In particular, the
equal-scalar deficiency-two subcase is impossible for `q < 8`.

This is a coefficient-level refinement of the P152 dichotomy.  It does not
exclude the unequal-scalar subcase, handle `q ≥ 8`, or prove `thm:source`.
-/

/- Named natural-number certificates end with `done` for the strict audit. -/
set_option linter.unusedTactic false

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PairedResidualDeficiencyRefinement

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F]

/-- **Large residual witness in the equal-scalar deficiency-two branch.**
The witness is minimal for both the source and the residual at the common
partner scalar.  It differs from both original partners and has at least
eight labels.  The displayed intersection bounds are the sharp coefficient
input to that lower bound. -/
theorem exists_large_residual_witness_of_deficiencyTwo_tripartition_of_lam_eq
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A C D : Finset (Fin (2 * q))}
    {lamA lamC lamD : F} (hq : 6 ≤ q)
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hCD : Disjoint C D)
    (hCdef : C.card + 2 = q) (hDdef : D.card + 2 = q)
    (hAeq : A = (C ∪ D)ᶜ)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamD * partSum α D σ)
    (hCne : lamC ≠ lamA) (heq : lamC = lamD) :
    8 ≤ q ∧
      ∃ (E : Finset (Fin (2 * q))) (lamE : F),
        E ⊆ C ∪ D ∧
        MinimalDetected (residual α β lamC) E ∧
        MinimalDetected α E ∧
        (∀ σ, partSum β E σ = lamE * partSum α E σ) ∧
        lamE ≠ lamC ∧ E ≠ C ∧ E ≠ D ∧
        8 ≤ E.card ∧ E.card ≤ q ∧
        4 + (E ∩ C).card ≤ E.card ∧
        4 + (E ∩ D).card ≤ E.card := by
  -- Subtracting the common scalar makes `A` residual-minimal.
  have hAallowed : A.card < q + 2 := by
    rw [hAcard]
    omega; done
  have hAne : lamA ≠ lamC := Ne.symm hCne
  have hAres : MinimalDetected (residual α β lamC) A :=
    Zpd.PaperM2.Q6EqualityGeometry.minimalDetected_residual_of_scalar_ne_general
      hP hAmin hAallowed hA hAne
  have hAcomplDet : Detected (residual α β lamC) Aᶜ :=
    Zpd.PaperM2.ComplementBoundary.detected_compl_of_MinimalDetected hAres
  obtain ⟨E, hEsubA, hEminRes⟩ := exists_minimalDetected_subset hAcomplDet
  have hEsub : E ⊆ C ∪ D := by
    rw [hAeq, compl_compl] at hEsubA
    exact hEsubA
  -- Allowed residual-minimal sets descend to source-minimal sets.
  have hEle : E.card ≤ q :=
    Zpd.PaperM2.MinimalComplement.card_le_half_of_minimalDetected_even hEminRes
  have hEallowed : E.card < q + 2 := by omega; done
  have hPres : PartitionProp α (residual α β lamC) (q + 2) :=
    partitionProp_residual hP lamC
  have hEmin : MinimalDetected α E :=
    Zpd.PaperM2.ScalarCocycle.minimalDetected_source_of_target
      hPres hEallowed hEminRes
  obtain ⟨lamE, hE⟩ := hP E hEallowed
  have hEne : lamE ≠ lamC :=
    (detected_residual_iff_scalar_ne hEmin.1 hE).mp hEminRes.1
  have hEneD : lamE ≠ lamD := by
    intro hED
    exact hEne (hED.trans heq.symm)
  -- Different scalars give one sharp intersection bound for each partner.
  have hECraw := card_inter_add_le_of_scalars_ne
    hP hEmin.1 hCmin.1 hE hC hEne
  have hECgap : 4 + (E ∩ C).card ≤ E.card := by omega; done
  have hEDraw := card_inter_add_le_of_scalars_ne
    hP hEmin.1 hDmin.1 hE hD hEneD
  have hEDgap : 4 + (E ∩ D).card ≤ E.card := by omega; done
  -- The two intersections partition `E`, because `E ⊆ C ∪ D` and `C ∩ D = ∅`.
  have hEcov : E = (E ∩ C) ∪ (E ∩ D) := by
    apply Finset.Subset.antisymm
    · intro x hxE
      rcases Finset.mem_union.mp (hEsub hxE) with hxC | hxD
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxE, hxC⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxE, hxD⟩))
    · intro x hx
      rcases Finset.mem_union.mp hx with hxC | hxD
      · exact (Finset.mem_inter.mp hxC).1
      · exact (Finset.mem_inter.mp hxD).1
  have hEdisj : Disjoint (E ∩ C) (E ∩ D) := by
    apply Finset.disjoint_left.mpr
    intro x hxEC hxED
    exact (Finset.disjoint_left.mp hCD (Finset.mem_inter.mp hxEC).2)
      (Finset.mem_inter.mp hxED).2
  have hEcard : E.card = (E ∩ C).card + (E ∩ D).card := by
    calc
      E.card = ((E ∩ C) ∪ (E ∩ D)).card := congrArg Finset.card hEcov
      _ = (E ∩ C).card + (E ∩ D).card := Finset.card_union_of_disjoint hEdisj
  have hElarge : 8 ≤ E.card := by omega; done
  -- Neither original partner is detected after subtracting its own scalar.
  have hCnotres : ¬ Detected (residual α β lamC) C := by
    intro hCres
    have hfalse : lamC ≠ lamC :=
      (detected_residual_iff_scalar_ne hCmin.1 hC).mp hCres
    exact hfalse rfl
  have hDnotres : ¬ Detected (residual α β lamC) D := by
    intro hDres
    have hfalse : lamD ≠ lamC :=
      (detected_residual_iff_scalar_ne hDmin.1 hD).mp hDres
    exact hfalse heq.symm
  have hEC : E ≠ C := by
    intro hECeq
    apply hCnotres
    rw [← hECeq]
    exact hEminRes.1
  have hED : E ≠ D := by
    intro hEDeq
    apply hDnotres
    rw [← hEDeq]
    exact hEminRes.1
  have hq8 : 8 ≤ q := hElarge.trans hEle
  exact ⟨hq8, E, lamE, hEsub, hEminRes, hEmin, hE, hEne, hEC, hED,
    hElarge, hEle, hECgap, hEDgap⟩

/-- The equal-scalar and deficiency-two alternatives cannot both occur below
`q = 8`.  Equivalently, every deficiency-two tripartition at `q = 6` or `q = 7`
has unequal partner scalars. -/
theorem lam_ne_of_deficiencyTwo_tripartition_of_q_lt_eight
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A C D : Finset (Fin (2 * q))}
    {lamA lamC lamD : F} (hq : 6 ≤ q) (hqlt : q < 8)
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hCD : Disjoint C D)
    (hCdef : C.card + 2 = q) (hDdef : D.card + 2 = q)
    (hAeq : A = (C ∪ D)ᶜ)
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamD * partSum α D σ)
    (hCne : lamC ≠ lamA) :
    lamC ≠ lamD := by
  intro heq
  obtain ⟨hq8, _⟩ :=
    exists_large_residual_witness_of_deficiencyTwo_tripartition_of_lam_eq
      hP hq hAmin hAcard hCmin hDmin hCD hCdef hDdef hAeq hA hC hD hCne heq
  exact (Nat.not_le_of_lt hqlt) hq8

/-- **Refined P152 existential dichotomy.**  All the original paired-residual
normal-form data are retained.  In the deficiency-two alternative, unequal
partner scalars are possible from `q = 6` onwards, whereas equal partner
scalars now force `q ≥ 8`. -/
theorem exists_disjoint_topBand_residual_pair_refined_scalar_dichotomy_of_minimalDetected_four
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp α β (q + 2)) {A : Finset (Fin (2 * q))}
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hnot : ¬ ∃ lam : F, β = lam • α) :
    ∃ (C D : Finset (Fin (2 * q))) (lamA lamC lamD : F),
      MinimalDetected (residual α β lamA) C ∧
      MinimalDetected (residual α β lamA) D ∧
      MinimalDetected α C ∧ MinimalDetected α D ∧ Disjoint C D ∧
      C.card ≤ q ∧ D.card ≤ q ∧
      q + 2 ≤ 4 + C.card ∧ q + 2 ≤ 4 + D.card ∧
      (∀ σ, partSum β A σ = lamA * partSum α A σ) ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      (∀ σ, partSum β D σ = lamD * partSum α D σ) ∧
      lamC ≠ lamA ∧ lamD ≠ lamA ∧
      (C ∪ D)ᶜ ⊆ A ∧ A ∪ C ∪ D = Finset.univ ∧
      q + 2 + (A ∩ C).card = 4 + C.card ∧
      q + 2 + (A ∩ D).card = 4 + D.card ∧
      (lamC = lamD ∨
        (6 ≤ q ∧ C.card + 2 = q ∧ D.card + 2 = q ∧
          Disjoint A C ∧ Disjoint A D ∧ A = (C ∪ D)ᶜ ∧
          Cᶜ.card = q + 2 ∧ Dᶜ.card = q + 2 ∧
          (lamC ≠ lamD ∨ 8 ≤ q))) := by
  obtain ⟨C, D, lamA, lamC, lamD, hCminRes, hDminRes, hCmin, hDmin,
    hCD, hCcard, hDcard, hCtop, hDtop, hA, hC, hD, hCne, hDne,
    hWsub, hcover, hCinter, hDinter, hdich⟩ :=
    Zpd.PaperM2.PairedResidualScalarDichotomy.exists_disjoint_topBand_residual_pair_scalar_dichotomy_of_minimalDetected_four
      hP hAmin hAcard hnot
  have hdichSharp : lamC = lamD ∨
      (6 ≤ q ∧ C.card + 2 = q ∧ D.card + 2 = q ∧
        Disjoint A C ∧ Disjoint A D ∧ A = (C ∪ D)ᶜ ∧
        Cᶜ.card = q + 2 ∧ Dᶜ.card = q + 2 ∧
        (lamC ≠ lamD ∨ 8 ≤ q)) := by
    rcases hdich with heq | hdef
    · exact Or.inl heq
    · rcases hdef with ⟨hq, hCdef, hDdef, hACdisj, hADdisj, hAeq,
        hCcompl, hDcompl⟩
      by_cases heq : lamC = lamD
      · obtain ⟨hq8, _⟩ :=
          exists_large_residual_witness_of_deficiencyTwo_tripartition_of_lam_eq
            hP hq hAmin hAcard hCmin hDmin hCD hCdef hDdef hAeq hA hC hD hCne heq
        exact Or.inr ⟨hq, hCdef, hDdef, hACdisj, hADdisj, hAeq,
          hCcompl, hDcompl, Or.inr hq8⟩
      · exact Or.inr ⟨hq, hCdef, hDdef, hACdisj, hADdisj, hAeq,
          hCcompl, hDcompl, Or.inl heq⟩
  exact ⟨C, D, lamA, lamC, lamD, hCminRes, hDminRes, hCmin, hDmin,
    hCD, hCcard, hDcard, hCtop, hDtop, hA, hC, hD, hCne, hDne,
    hWsub, hcover, hCinter, hDinter, hdichSharp⟩

end Zpd.PaperM2.PairedResidualDeficiencyRefinement
