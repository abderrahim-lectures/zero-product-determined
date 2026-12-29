import Research.Zpd.PaperNullstellensatzM2TargetFourStratum

/-!
# Arbitrary-label third-scalar obstruction in the target-four residual

This module proves the label-invariant form of the finite third-class
obstruction.  The argument is a double count over an arbitrary four-set, so it
does not transport the canonical sets and does not enumerate permutations.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TargetFourThirdScalar

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.MixedRankScalar

universe u

/-- Expand the cardinality of an intersection as an indicator sum over the
right-hand finite set.  This is the only double-counting interface used below. -/
lemma card_inter_eq_sum_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S E : Finset ι) :
    (S ∩ E).card = ∑ x ∈ E, if x ∈ S then 1 else 0 := by
  rw [Finset.card_eq_sum_ite Finset.inter_subset_right]
  apply Finset.sum_congr rfl
  intro x hx
  have hmem : x ∈ S ∩ E ↔ x ∈ S := by
    constructor
    · intro h
      exact (Finset.mem_inter.mp h).1
    · intro h
      exact Finset.mem_inter.mpr ⟨h, hx⟩
  by_cases hxS : x ∈ S
  · have hxSE : x ∈ S ∩ E := hmem.mpr hxS
    rw [if_pos hxSE, if_pos hxS]
  · have hxSE : x ∉ S ∩ E := fun h => hxS (hmem.mp h)
    rw [if_neg hxSE, if_neg hxS]

/-- The unique label of `A` which avoids both `C` and `D`.  The hypotheses
say that `A` meets the disjoint sets `C` and `D` in one and two labels. -/
lemma card_private_left_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C D : Finset ι} (hAcard : A.card = 4)
    (hAC : (A ∩ C).card = 1) (hAD : (A ∩ D).card = 2)
    (hDC : D ⊆ Cᶜ) : (A \ (C ∪ D)).card = 1 := by
  have hinterUnion : A ∩ (C ∪ D) = (A ∩ C) ∪ (A ∩ D) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxA, hxCD⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_union.mp hxCD with hxC | hxD
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxA, hxC⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxA, hxD⟩))
    · intro hx
      rcases Finset.mem_union.mp hx with hxC | hxD
      · obtain ⟨hxA, hxC⟩ := Finset.mem_inter.mp hxC
        exact Finset.mem_inter.mpr ⟨hxA, Finset.mem_union.mpr (Or.inl hxC)⟩
      · obtain ⟨hxA, hxD⟩ := Finset.mem_inter.mp hxD
        exact Finset.mem_inter.mpr ⟨hxA, Finset.mem_union.mpr (Or.inr hxD)⟩
  have hdisj : Disjoint (A ∩ C) (A ∩ D) := by
    apply Finset.disjoint_left.mpr
    intro x hxC hxD
    have hxCmem : x ∈ C := (Finset.mem_inter.mp hxC).2
    have hxDmem : x ∈ D := (Finset.mem_inter.mp hxD).2
    exact (Finset.mem_compl.mp (hDC hxDmem)) hxCmem
  have hcardUnion : (A ∩ (C ∪ D)).card = 3 := by
    calc
      (A ∩ (C ∪ D)).card = ((A ∩ C) ∪ (A ∩ D)).card := by rw [hinterUnion]
      _ = (A ∩ C).card + (A ∩ D).card := Finset.card_union_of_disjoint hdisj
      _ = 3 := by rw [hAC, hAD]
  have hsum := Finset.card_sdiff_add_card_inter A (C ∪ D)
  rw [hAcard, hcardUnion] at hsum
  have hfinal : (A \ (C ∪ D)).card = 1 := by omega; done
  exact hfinal

/-- The unique label of `C` which avoids both `A` and `B`.  This is the
left/right symmetric form of `card_private_left_eq_one`. -/
lemma card_private_right_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C : Finset ι} (hCcard : C.card = 4)
    (hAC : (A ∩ C).card = 1) (hCB : (C ∩ B).card = 2)
    (hBA : B ⊆ Aᶜ) : (C \ (A ∪ B)).card = 1 := by
  have hCA : (C ∩ A).card = 1 := by
    rw [Finset.inter_comm]
    exact hAC
  have hinterUnion : C ∩ (A ∪ B) = (C ∩ A) ∪ (C ∩ B) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxC, hxAB⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxC, hxA⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxC, hxB⟩))
    · intro hx
      rcases Finset.mem_union.mp hx with hxA | hxB
      · obtain ⟨hxC, hxA⟩ := Finset.mem_inter.mp hxA
        exact Finset.mem_inter.mpr ⟨hxC, Finset.mem_union.mpr (Or.inl hxA)⟩
      · obtain ⟨hxC, hxB⟩ := Finset.mem_inter.mp hxB
        exact Finset.mem_inter.mpr ⟨hxC, Finset.mem_union.mpr (Or.inr hxB)⟩
  have hdisj : Disjoint (C ∩ A) (C ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    have hxAmem : x ∈ A := (Finset.mem_inter.mp hxA).2
    have hxBmem : x ∈ B := (Finset.mem_inter.mp hxB).2
    exact (Finset.mem_compl.mp (hBA hxBmem)) hxAmem
  have hcardUnion : (C ∩ (A ∪ B)).card = 3 := by
    calc
      (C ∩ (A ∪ B)).card = ((C ∩ A) ∪ (C ∩ B)).card := by rw [hinterUnion]
      _ = (C ∩ A).card + (C ∩ B).card := Finset.card_union_of_disjoint hdisj
      _ = 3 := by rw [hCA, hCB]
  have hsum := Finset.card_sdiff_add_card_inter C (A ∪ B)
  rw [hCcard, hcardUnion] at hsum
  have hfinal : (C \ (A ∪ B)).card = 1 := by omega; done
  exact hfinal

/-- Indicator form of the six-region partition.  Every label occurs twice
among `A,B,C,D` and the two private sets: an ordinary region is counted twice,
while either private region is counted once in each role. -/
lemma indicator_cover_eq_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C D : Finset ι} (hBA : B ⊆ Aᶜ) (hDC : D ⊆ Cᶜ)
    (hBD : B ∩ D = (A ∪ C)ᶜ) (x : ι) :
    (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) +
      (if x ∈ C then 1 else 0) + (if x ∈ D then 1 else 0) +
      (if x ∈ A \ (C ∪ D) then 1 else 0) +
      (if x ∈ C \ (A ∪ B) then 1 else 0) = 2 := by
  by_cases hxA : x ∈ A
  · have hxB : x ∉ B := by
      intro h
      exact (Finset.mem_compl.mp (hBA h)) hxA
    have hxQ : x ∉ C \ (A ∪ B) := by
      intro h
      exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union.mpr (Or.inl hxA))
    by_cases hxC : x ∈ C
    · have hxD : x ∉ D := by
        intro h
        exact (Finset.mem_compl.mp (hDC h)) hxC
      have hxP : x ∉ A \ (C ∪ D) := by
        intro h
        exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union.mpr (Or.inl hxC))
      simp only [hxA, hxB, hxC, hxD, hxP, hxQ, ite_true, ite_false] <;> rfl
    · by_cases hxD : x ∈ D
      · have hxP : x ∉ A \ (C ∪ D) := by
          intro h
          exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union.mpr (Or.inr hxD))
        simp only [hxA, hxB, hxC, hxD, hxP, hxQ, ite_true, ite_false] <;> rfl
      · have hxP : x ∈ A \ (C ∪ D) := by
          apply Finset.mem_sdiff.mpr
          refine ⟨hxA, ?_⟩
          intro h
          rcases Finset.mem_union.mp h with hC | hD
          · exact hxC hC
          · exact hxD hD
        simp only [hxA, hxB, hxC, hxD, hxP, hxQ, ite_true, ite_false] <;> rfl
  · by_cases hxC : x ∈ C
    · have hxD : x ∉ D := by
        intro h
        exact (Finset.mem_compl.mp (hDC h)) hxC
      have hxP : x ∉ A \ (C ∪ D) := by
        intro h
        exact hxA (Finset.mem_sdiff.mp h).1
      by_cases hxB : x ∈ B
      · have hxQ : x ∉ C \ (A ∪ B) := by
          intro h
          exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union.mpr (Or.inr hxB))
        simp only [hxA, hxB, hxC, hxD, hxP, hxQ, ite_true, ite_false] <;> rfl
      · have hxQ : x ∈ C \ (A ∪ B) := by
          apply Finset.mem_sdiff.mpr
          refine ⟨hxC, ?_⟩
          intro h
          rcases Finset.mem_union.mp h with hA | hB
          · exact hxA hA
          · exact hxB hB
        simp only [hxA, hxB, hxC, hxD, hxP, hxQ, ite_true, ite_false] <;> rfl
    · have hxR : x ∈ (A ∪ C)ᶜ := by
        apply Finset.mem_compl.mpr
        intro h
        rcases Finset.mem_union.mp h with hA | hC
        · exact hxA hA
        · exact hxC hC
      rw [← hBD] at hxR
      have hxB : x ∈ B := (Finset.mem_inter.mp hxR).1
      have hxD : x ∈ D := (Finset.mem_inter.mp hxR).2
      have hxP : x ∉ A \ (C ∪ D) := by
        intro h
        exact hxA (Finset.mem_sdiff.mp h).1
      have hxQ : x ∉ C \ (A ∪ B) := by
        intro h
        exact hxC (Finset.mem_sdiff.mp h).1
      simp only [hxA, hxB, hxC, hxD, hxP, hxQ, ite_true, ite_false] <;> rfl

/-- Double counting on `E` forces both private labels to occur.  The first
four intersection cardinalities sum to six, while the six-region indicator
identity gives two counts for each of the four elements of `E`. -/
lemma card_private_inter_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C D E : Finset ι} (hBA : B ⊆ Aᶜ) (hDC : D ⊆ Cᶜ)
    (hBD : B ∩ D = (A ∪ C)ᶜ) (hEcard : E.card = 4)
    (hPcard : (A \ (C ∪ D)).card = 1)
    (hQcard : (C \ (A ∪ B)).card = 1)
    (hAE : (A ∩ E).card = 1) (hBE : (B ∩ E).card = 2)
    (hCE : (C ∩ E).card = 1) (hDE : (D ∩ E).card = 2) :
    (A \ (C ∪ D) ∩ E).card = 1 ∧ (C \ (A ∪ B) ∩ E).card = 1 := by
  have hweighted :
      (A ∩ E).card + (B ∩ E).card + (C ∩ E).card + (D ∩ E).card +
        (A \ (C ∪ D) ∩ E).card + (C \ (A ∪ B) ∩ E).card = 2 * E.card := by
    rw [card_inter_eq_sum_indicator, card_inter_eq_sum_indicator,
      card_inter_eq_sum_indicator, card_inter_eq_sum_indicator,
      card_inter_eq_sum_indicator, card_inter_eq_sum_indicator]
    repeat rw [← Finset.sum_add_distrib]
    calc
      (∑ x ∈ E, ((if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) +
          (if x ∈ C then 1 else 0) + (if x ∈ D then 1 else 0) +
          (if x ∈ A \ (C ∪ D) then 1 else 0) +
          (if x ∈ C \ (A ∪ B) then 1 else 0))) = ∑ _x ∈ E, 2 := by
        apply Finset.sum_congr rfl
        intro x _hx
        exact indicator_cover_eq_two hBA hDC hBD x
      _ = 2 * E.card := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  rw [hAE, hBE, hCE, hDE, hEcard] at hweighted
  have hPle : (A \ (C ∪ D) ∩ E).card ≤ 1 := by
    rw [← hPcard]
    exact Finset.card_le_card Finset.inter_subset_left
  have hQle : (C \ (A ∪ B) ∩ E).card ≤ 1 := by
    rw [← hQcard]
    exact Finset.card_le_card Finset.inter_subset_left
  have hP : (A \ (C ∪ D) ∩ E).card = 1 := by omega; done
  have hQ : (C \ (A ∪ B) ∩ E).card = 1 := by omega; done
  exact ⟨hP, hQ⟩

/-- A finite set meets `E` in every element as soon as the set and the
intersection have the same cardinality. -/
lemma subset_of_card_inter_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S E : Finset ι} {n : ℕ} (hScard : S.card = n)
    (hinter : (S ∩ E).card = n) : S ⊆ E := by
  have heq : S ∩ E = S := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [hScard, hinter]
  intro x hx
  have hxInter : x ∈ S ∩ E := by
    rw [heq]
    exact hx
  exact (Finset.mem_inter.mp hxInter).2

/-- The exact finite separator for the third scalar class: any two sets with
the four displayed intersection profiles share both private labels. -/
lemma two_le_card_inter_of_third_geometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C D E G : Finset ι}
    (hAcard : A.card = 4) (hCcard : C.card = 4)
    (hAC : (A ∩ C).card = 1) (hCB : (C ∩ B).card = 2)
    (hAD : (A ∩ D).card = 2) (hBA : B ⊆ Aᶜ) (hDC : D ⊆ Cᶜ)
    (hBD : B ∩ D = (A ∪ C)ᶜ)
    (hEcard : E.card = 4) (hGcard : G.card = 4)
    (hAE : (A ∩ E).card = 1) (hBE : (B ∩ E).card = 2)
    (hCE : (C ∩ E).card = 1) (hDE : (D ∩ E).card = 2)
    (hAG : (A ∩ G).card = 1) (hBG : (B ∩ G).card = 2)
    (hCG : (C ∩ G).card = 1) (hDG : (D ∩ G).card = 2) :
    2 ≤ (E ∩ G).card := by
  have hPcard : (A \ (C ∪ D)).card = 1 :=
    card_private_left_eq_one hAcard hAC hAD hDC
  have hQcard : (C \ (A ∪ B)).card = 1 :=
    card_private_right_eq_one hCcard hAC hCB hBA
  obtain ⟨hPE, hQE⟩ := card_private_inter_eq_one hBA hDC hBD hEcard
    hPcard hQcard hAE hBE hCE hDE
  obtain ⟨hPG, hQG⟩ := card_private_inter_eq_one hBA hDC hBD hGcard
    hPcard hQcard hAG hBG hCG hDG
  have hPEsub : A \ (C ∪ D) ⊆ E := subset_of_card_inter_eq hPcard hPE
  have hQEsub : C \ (A ∪ B) ⊆ E := subset_of_card_inter_eq hQcard hQE
  have hPGsub : A \ (C ∪ D) ⊆ G := subset_of_card_inter_eq hPcard hPG
  have hQGsub : C \ (A ∪ B) ⊆ G := subset_of_card_inter_eq hQcard hQG
  have hsub : (A \ (C ∪ D)) ∪ (C \ (A ∪ B)) ⊆ E ∩ G := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxP | hxQ
    · exact Finset.mem_inter.mpr ⟨hPEsub hxP, hPGsub hxP⟩
    · exact Finset.mem_inter.mpr ⟨hQEsub hxQ, hQGsub hxQ⟩
  have hdisj : Disjoint (A \ (C ∪ D)) (C \ (A ∪ B)) := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxQ
    have hxC : x ∈ C := (Finset.mem_sdiff.mp hxQ).1
    have hxNotC : x ∉ C := by
      intro h
      exact (Finset.mem_sdiff.mp hxP).2 (Finset.mem_union.mpr (Or.inl h))
    exact hxNotC hxC
  have hcardUnion : ((A \ (C ∪ D)) ∪ (C \ (A ∪ B))).card = 2 := by
    calc
      ((A \ (C ∪ D)) ∪ (C \ (A ∪ B))).card =
          (A \ (C ∪ D)).card + (C \ (A ∪ B)).card :=
        Finset.card_union_of_disjoint hdisj
      _ = 2 := by rw [hPcard, hQcard]
  have hle := Finset.card_le_card hsub
  rw [hcardUnion] at hle
  exact hle

/-- **Arbitrary-label third-scalar obstruction.**  Besides the zero class on
`A` and the distinguished nonzero class on `C`, at most one scalar class can
occur on source-minimal detected four-sets.  Unlike the canonical P143 census,
this theorem needs no normalization of the ten labels. -/
theorem scalar_eq_of_thirdClass_geometry {F : Type u} [Field F]
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A B C D E G : Finset (Fin 10)} {lamC lamE lamG : F}
    (hAmin : MinimalDetected α A) (hBmin : MinimalDetected α B)
    (hCmin : MinimalDetected α C) (hDmin : MinimalDetected α D)
    (hEmin : MinimalDetected α E) (hGmin : MinimalDetected α G)
    (hAcard : A.card = 4) (hBcard : B.card = 5)
    (hCcard : C.card = 4) (hDcard : D.card = 5)
    (hEcard : E.card = 4) (hGcard : G.card = 4)
    (hAC : (A ∩ C).card = 1) (hCB : (C ∩ B).card = 2)
    (hAD : (A ∩ D).card = 2) (hBA : B ⊆ Aᶜ) (hDC : D ⊆ Cᶜ)
    (hBD : B ∩ D = (A ∪ C)ᶜ)
    (hA : ∀ σ, partSum β A σ = 0 * partSum α A σ)
    (hB : ∀ σ, partSum β B σ = 0 * partSum α B σ)
    (hC : ∀ σ, partSum β C σ = lamC * partSum α C σ)
    (hD : ∀ σ, partSum β D σ = lamC * partSum α D σ)
    (hE : ∀ σ, partSum β E σ = lamE * partSum α E σ)
    (hG : ∀ σ, partSum β G σ = lamG * partSum α G σ)
    (hE0 : lamE ≠ 0) (hEC : lamE ≠ lamC)
    (hG0 : lamG ≠ 0) (hGC : lamG ≠ lamC) : lamE = lamG := by
  have hAE : (A ∩ E).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hAcard hEcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hAmin hEmin hnear hA hE
    exact hE0 heq.symm
  have hCE : (C ∩ E).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hCcard hEcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hCmin hEmin hnear hC hE
    exact hEC heq.symm
  have hEB : (E ∩ B).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hEmin hBmin
      hEcard hBcard hne hE hB
    exact hE0 heq
  have hED : (E ∩ D).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hEmin hDmin
      hEcard hDcard hne hE hD
    exact hEC heq
  have hBE : (B ∩ E).card = 2 := by
    rw [Finset.inter_comm]
    exact hEB
  have hDE : (D ∩ E).card = 2 := by
    rw [Finset.inter_comm]
    exact hED
  have hAG : (A ∩ G).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hAcard hGcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hAmin hGmin hnear hA hG
    exact hG0 heq.symm
  have hCG : (C ∩ G).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hCcard hGcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hCmin hGmin hnear hC hG
    exact hGC heq.symm
  have hGB : (G ∩ B).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hGmin hBmin
      hGcard hBcard hne hG hB
    exact hG0 heq
  have hGD : (G ∩ D).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hGmin hDmin
      hGcard hDcard hne hG hD
    exact hGC heq
  have hBG : (B ∩ G).card = 2 := by
    rw [Finset.inter_comm]
    exact hGB
  have hDG : (D ∩ G).card = 2 := by
    rw [Finset.inter_comm]
    exact hGD
  by_contra hscalar
  have hEGone : (E ∩ G).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hEcard hGcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hEmin hGmin hnear hE hG
    exact hscalar heq
  have hEGtwo : 2 ≤ (E ∩ G).card := two_le_card_inter_of_third_geometry
    hAcard hCcard hAC hCB hAD hBA hDC hBD hEcard hGcard
    hAE hBE hCE hDE hAG hBG hCG hDG
  have hfinal : False := by omega; done
  exact hfinal.elim

/-- **Target-four residual form.**  The canonical normalized hypotheses give
the distinguished nonzero scalar `lamC` and prove that all further nonzero,
non-`lamC` four-set scalars coincide.  This is an exact finite obstruction to
any source-range model with four distinct minimal-four scalar classes. -/
theorem exists_unique_third_scalar_of_target_minimalDetected_four
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4) :
    ∃ lamC : F, lamC ≠ 0 ∧ MinimalDetected α C ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      ∀ {E G : Finset (Fin 10)} {lamE lamG : F},
        MinimalDetected α E → E.card = 4 →
        MinimalDetected α G → G.card = 4 →
        (∀ σ, partSum β E σ = lamE * partSum α E σ) →
        (∀ σ, partSum β G σ = lamG * partSum α G σ) →
        lamE ≠ 0 → lamE ≠ lamC → lamG ≠ 0 → lamG ≠ lamC →
        lamE = lamG := by
  have hconfig0 := hconfig
  obtain ⟨hAmin, hAcard, _hTmin, _hTcard, hAzero, _hT, _hmu, _hinter⟩ := hconfig
  obtain ⟨B, D, lamC, hBA, hDC, hBmin, hDmin, hBcard, hDcard,
    hB, hD, hCmin, hC, hlamC, _hBDcard, hBD⟩ :=
    Zpd.PaperM2.SeparatorAssembly.exists_selfDual_complement_blocks_of_target_minimalDetected_four
      hP hK hconfig0 hCminβ hCcard
  have hA : ∀ σ, partSum β A σ = 0 * partSum α A σ := by
    intro σ
    rw [hAzero σ, zero_mul]
  have hAC : (A ∩ C).card = 1 := by
    apply card_inter_eq_one_of_not_nearOrDisjoint hAcard hCcard
    intro hnear
    have heq := scalar_eq_of_shortLink hP hK hAmin hCmin hnear hA hC
    exact hlamC heq.symm
  have hCB : (C ∩ B).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hCmin hBmin
      hCcard hBcard hne hC hB
    exact hlamC heq
  have hAD : (A ∩ D).card = 2 := by
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hAmin hDmin
      hAcard hDcard hne hA hD
    exact hlamC heq.symm
  refine ⟨lamC, hlamC, hCmin, hC, ?_⟩
  intro E G lamE lamG hEmin hEcard hGmin hGcard hE hG hE0 hEC hG0 hGC
  exact scalar_eq_of_thirdClass_geometry hP hK hAmin hBmin hCmin hDmin
    hEmin hGmin hAcard hBcard hCcard hDcard hEcard hGcard
    hAC hCB hAD hBA hDC hBD hA hB hC hD hE hG hE0 hEC hG0 hGC

end Zpd.PaperM2.TargetFourThirdScalar
