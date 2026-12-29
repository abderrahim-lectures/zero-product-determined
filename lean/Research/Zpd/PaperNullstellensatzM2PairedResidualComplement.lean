import Research.Zpd.PaperNullstellensatzM2PairedNearHalfGap

/- Named natural-number certificates end with `done` for the strict audit. -/
set_option linter.unusedTactic false

/-!
# Complement-sharp paired residual geometry at a minimal four-set

P150 obtains one differently scaled, residual-minimal top-band partner `C` of
an inclusion-minimal detected four-set `A`.  Since `C` is minimal for the
residual, the canonical complement theorem detects `Cᶜ` for that same
residual.  We refine it to a second residual-minimal set `D` disjoint from
`C`.  Partition transport makes `D` source-minimal with scalar different from
the scalar at `A`.

The two scalar gaps have a sharp common refinement.  If
`W = (C ∪ D)ᶜ`, then

* `q + 2 + |A ∩ C| = 4 + |C|`;
* `q + 2 + |A ∩ D| = 4 + |D|`;
* `W ⊆ A`, and hence `A ∪ C ∪ D = Finset.univ`.

These are exact cover and intersection identities, not another rank bound.
No exclusion, detection-union rule, or global proportionality claim is made.
The remaining residual configurations therefore retain their full obstruction.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PairedResidualComplement

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel

universe u

variable {F : Type u} [Field F]

/-- Two residual union gaps around a four-set determine the intersections
with two disjoint partners and cover every label outside their union.  This
finite-set lemma isolates the arithmetic from the coefficient argument. -/
theorem compl_union_subset_and_inter_eq_of_four_of_disjoint_of_union_gaps
    {q : ℕ} {A C D : Finset (Fin (2 * q))}
    (hAcard : A.card = 4) (hCD : Disjoint C D)
    (hCcard : C.card ≤ q) (hDcard : D.card ≤ q)
    (hCgap : q + 2 ≤ (A ∪ C).card)
    (hDgap : q + 2 ≤ (A ∪ D).card) :
    (C ∪ D)ᶜ ⊆ A ∧ A ∪ C ∪ D = Finset.univ ∧
      q + 2 + (A ∩ C).card = 4 + C.card ∧
      q + 2 + (A ∩ D).card = 4 + D.card := by
  have hCDcard : (C ∪ D).card = C.card + D.card :=
    Finset.card_union_of_disjoint hCD
  have hCDle : C.card + D.card ≤ 2 * q := by omega; done
  have hWcard : (C ∪ D)ᶜ.card + C.card + D.card = 2 * q := by
    rw [Finset.card_compl, hCDcard]
    simp only [Fintype.card_fin]
    omega; done
  have hCinterLe : q + 2 + (A ∩ C).card ≤ 4 + C.card := by
    have hid := Finset.card_union_add_card_inter A C
    omega; done
  have hDinterLe : q + 2 + (A ∩ D).card ≤ 4 + D.card := by
    have hid := Finset.card_union_add_card_inter A D
    omega; done
  have hinterUnion : A ∩ (C ∪ D) = (A ∩ C) ∪ (A ∩ D) :=
    Finset.inter_union_distrib_left A C D
  have hinterDisj : Disjoint (A ∩ C) (A ∩ D) := by
    apply Finset.disjoint_left.mpr
    intro x hxC hxD
    have hxCmem : x ∈ C := (Finset.mem_inter.mp hxC).2
    have hxDmem : x ∈ D := (Finset.mem_inter.mp hxD).2
    exact (Finset.disjoint_left.mp hCD hxCmem) hxDmem
  have hinterCard : (A ∩ (C ∪ D)).card =
      (A ∩ C).card + (A ∩ D).card := by
    rw [hinterUnion]
    exact Finset.card_union_of_disjoint hinterDisj
  have hsplit := Finset.card_sdiff_add_card_inter A (C ∪ D)
  have houtSubset : A \ (C ∪ D) ⊆ (C ∪ D)ᶜ := by
    intro x hx
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  have houtLe : (A \ (C ∪ D)).card ≤ (C ∪ D)ᶜ.card :=
    Finset.card_le_card houtSubset
  have htotal : (A ∩ C).card + (A ∩ D).card + (C ∪ D)ᶜ.card = 4 := by
    omega; done
  have hCinter : q + 2 + (A ∩ C).card = 4 + C.card := by
    omega; done
  have hDinter : q + 2 + (A ∩ D).card = 4 + D.card := by
    omega; done
  have houtCard : (A \ (C ∪ D)).card = (C ∪ D)ᶜ.card := by
    omega; done
  have houtEq : A \ (C ∪ D) = (C ∪ D)ᶜ :=
    Finset.eq_of_subset_of_card_le houtSubset (Nat.le_of_eq houtCard.symm)
  have hWsub : (C ∪ D)ᶜ ⊆ A := by
    intro x hx
    have hxout : x ∈ A \ (C ∪ D) := by
      rw [houtEq]
      exact hx
    exact (Finset.mem_sdiff.mp hxout).1
  have hcover : A ∪ C ∪ D = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hx : x ∈ C ∪ D
    · rcases Finset.mem_union.mp hx with hxC | hxD
      · exact Or.inl (Or.inr hxC)
      · exact Or.inr hxD
    · have hxW : x ∈ (C ∪ D)ᶜ := Finset.mem_compl.mpr hx
      exact Or.inl (Or.inl (hWsub hxW))
  exact ⟨hWsub, hcover, hCinter, hDinter⟩

/-- The top band has exactly three geometric types.  A balanced partner has
split-two intersection with `A`; deficiency one has one common label;
deficiency two is disjoint from `A`. -/
theorem inter_two_or_one_or_disjoint_of_topBand
    {q : ℕ} {A C : Finset (Fin (2 * q))}
    (hCcard : C.card ≤ q) (hCtop : q + 2 ≤ 4 + C.card)
    (hinter : q + 2 + (A ∩ C).card = 4 + C.card) :
    (C.card = q ∧ (A ∩ C).card = 2) ∨
      (C.card + 1 = q ∧ (A ∩ C).card = 1) ∨
      (C.card + 2 = q ∧ Disjoint A C) := by
  by_cases hbalanced : C.card = q
  · have htwo : (A ∩ C).card = 2 := by omega; done
    exact Or.inl ⟨hbalanced, htwo⟩
  by_cases hone : C.card + 1 = q
  · have hinterOne : (A ∩ C).card = 1 := by omega; done
    exact Or.inr (Or.inl ⟨hone, hinterOne⟩)
  have htwoDef : C.card + 2 = q := by omega; done
  have hinterZero : (A ∩ C).card = 0 := by omega; done
  have hempty : A ∩ C = ∅ := Finset.card_eq_zero.mp hinterZero
  have hdisjoint : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxC
    have hx : x ∈ A ∩ C := Finset.mem_inter.mpr ⟨hxA, hxC⟩
    rw [hempty] at hx
    exact Finset.notMem_empty x hx
  exact Or.inr (Or.inr ⟨htwoDef, hdisjoint⟩)

/-- **Complement-sharp paired residual normal form.**  A non-proportional
partition pair with a source-minimal four-set has two disjoint residual-
minimal partners.  Both are source-minimal, have the P150 top-band rank,
and carry a scalar different from the four-set scalar.  Their intersections
with the four-set and their uncovered labels satisfy the exact identities
proved above. -/
theorem exists_disjoint_topBand_residual_pair_of_minimalDetected_four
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
      q + 2 + (A ∩ D).card = 4 + D.card := by
  obtain ⟨C, lamA, lamC, hCminRes, hCmin, hCcard, hCtop,
    hA, hC, hCne, hCgap⟩ :=
    Zpd.PaperM2.PairedNearHalfGap.exists_topBand_scalarGap_of_minimalDetected_four
      hP hAmin hAcard hnot
  obtain ⟨D, hDminRes, hCD, hDcard⟩ :=
    Zpd.PaperM2.MinimalComplement.exists_disjoint_minimalDetected_of_MinimalDetected_even
      hCminRes
  have hDallowed : D.card < q + 2 := by omega; done
  have hPres : PartitionProp α (residual α β lamA) (q + 2) :=
    partitionProp_residual hP lamA
  have hDmin : MinimalDetected α D :=
    Zpd.PaperM2.ScalarCocycle.minimalDetected_source_of_target
      hPres hDallowed hDminRes
  obtain ⟨lamD, hD⟩ := hP D hDallowed
  have hDne : lamD ≠ lamA :=
    (detected_residual_iff_scalar_ne hDmin.1 hD).mp hDminRes.1
  have hDgap : q + 2 ≤ (A ∪ D).card :=
    union_card_ge_of_detected_residual hP hAmin.1 hA hDminRes.1
  have hDtop : q + 2 ≤ 4 + D.card := by
    have hule := Finset.card_union_le A D
    omega; done
  obtain ⟨hWsub, hcover, hCinter, hDinter⟩ :=
    compl_union_subset_and_inter_eq_of_four_of_disjoint_of_union_gaps
      hAcard hCD hCcard hDcard hCgap hDgap
  exact ⟨C, D, lamA, lamC, lamD, hCminRes, hDminRes, hCmin, hDmin,
    hCD, hCcard, hDcard, hCtop, hDtop, hA, hC, hD, hCne, hDne,
    hWsub, hcover, hCinter, hDinter⟩

end Zpd.PaperM2.PairedResidualComplement
