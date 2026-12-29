import Research.Zpd.PaperNullstellensatzM2TargetFourThirdScalar

/-!
# Saturated third classes and five-set scalars at `(7,10)`

This module adds a label-invariant finite refinement of the target-four
geometry.  A third-profile four-set consists of the two private labels and a
two-subset of the three-label region outside `A ∪ C`.  Consequently three
distinct third-profile sets exhaust those two-subsets.  Their simultaneous
split-two intersections with a five-set are incompatible with the split-two
intersections with `A` and `C`.

The scalar theorem uses this only when three distinct representatives of the
third four-set class are supplied.  It does not infer saturation, five-set
synchronization, or exclusion from third-scalar uniqueness alone.
-/

open scoped BigOperators
open Classical

set_option maxRecDepth 100000

namespace Zpd.PaperM2.TargetFourFiveScalar

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.MixedRankScalar
open Zpd.PaperM2.TargetFourThirdScalar
open Zpd.PaperM2.TargetFourStratum

universe u

/-- The label-invariant self-dual geometry used by the third-class theorem. -/
def TargetFourGeometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D : Finset ι) : Prop :=
  A.card = 4 ∧ C.card = 4 ∧ (A ∩ C).card = 1 ∧ (C ∩ B).card = 2 ∧
    (A ∩ D).card = 2 ∧ B ⊆ Aᶜ ∧ D ⊆ Cᶜ ∧ B ∩ D = (A ∪ C)ᶜ

/-- The four intersection equations defining a further scalar-class block. -/
def ThirdProfile {ι : Type*} [DecidableEq ι]
    (A B C D E : Finset ι) : Prop :=
  E.card = 4 ∧ (A ∩ E).card = 1 ∧ (C ∩ E).card = 1 ∧
    (E ∩ B).card = 2 ∧ (E ∩ D).card = 2

attribute [-instance] Classical.propDecidable

/-- Computational evidence for the finite geometry is decidable without
classical proposition decidability. -/
instance decidableTargetFourGeometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D : Finset ι) : Decidable (TargetFourGeometry A B C D) := by
  unfold TargetFourGeometry
  infer_instance

/-- The third-profile intersection equations are computationally decidable. -/
instance decidableThirdProfile {ι : Type*} [DecidableEq ι]
    (A B C D E : Finset ι) : Decidable (ThirdProfile A B C D E) := by
  unfold ThirdProfile
  infer_instance

attribute [instance] Classical.propDecidable

/-- Both private labels occur in every third-profile block. -/
lemma thirdProfile_private_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C D E : Finset ι}
    (hgeom : TargetFourGeometry A B C D)
    (hE : ThirdProfile A B C D E) :
    (A \ (C ∪ D)).card = 1 ∧ (C \ (A ∪ B)).card = 1 ∧
      A \ (C ∪ D) ⊆ E ∧ C \ (A ∪ B) ⊆ E := by
  obtain ⟨hAcard, hCcard, hAC, hCB, hAD, hBA, hDC, hBD⟩ := hgeom
  obtain ⟨hEcard, hAE, hCE, hEB, hED⟩ := hE
  have hBE : (B ∩ E).card = 2 := by
    rw [Finset.inter_comm]
    exact hEB
  have hDE : (D ∩ E).card = 2 := by
    rw [Finset.inter_comm]
    exact hED
  have hPcard : (A \ (C ∪ D)).card = 1 :=
    card_private_left_eq_one hAcard hAC hAD hDC
  have hQcard : (C \ (A ∪ B)).card = 1 :=
    card_private_right_eq_one hCcard hAC hCB hBA
  obtain ⟨hPEcard, hQEcard⟩ := card_private_inter_eq_one hBA hDC hBD hEcard
    hPcard hQcard hAE hBE hCE hDE
  have hPE : A \ (C ∪ D) ⊆ E := subset_of_card_inter_eq hPcard hPEcard
  have hQE : C \ (A ∪ B) ⊆ E := subset_of_card_inter_eq hQcard hQEcard
  exact ⟨hPcard, hQcard, hPE, hQE⟩

/-- Normal form of a third-profile block: two private singleton labels and a
two-subset of `R = (A ∪ C)ᶜ`. -/
lemma thirdProfile_normal_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C D E : Finset ι}
    (hgeom : TargetFourGeometry A B C D)
    (hE : ThirdProfile A B C D E) :
    ∃ p q : ι,
      A \ (C ∪ D) = {p} ∧ C \ (A ∪ B) = {q} ∧
        (E ∩ (A ∪ C)ᶜ).card = 2 ∧ E = {p, q} ∪ (E ∩ (A ∪ C)ᶜ) := by
  have hgeom0 := hgeom
  have hE0 := hE
  obtain ⟨hAcard, hCcard, hAC, hCB, hAD, hBA, hDC, hBD⟩ := hgeom
  obtain ⟨hEcard, hAE, hCE, hEB, hED⟩ := hE
  obtain ⟨hPcard, hQcard, hPE, hQE⟩ := thirdProfile_private_data hgeom0 hE0
  have hPsub : A \ (C ∪ D) ⊆ A ∩ E := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨Finset.sdiff_subset hx, hPE hx⟩
  have hQsub : C \ (A ∪ B) ⊆ C ∩ E := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨Finset.sdiff_subset hx, hQE hx⟩
  have hAeq : A ∩ E = A \ (C ∪ D) := by
    symm
    apply Finset.eq_of_subset_of_card_le hPsub
    rw [hPcard, hAE]
  have hCeq : C ∩ E = C \ (A ∪ B) := by
    symm
    apply Finset.eq_of_subset_of_card_le hQsub
    rw [hQcard, hCE]
  have hdisj : Disjoint (A \ (C ∪ D)) (C \ (A ∪ B)) := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxQ
    have hxC : x ∈ C := (Finset.mem_sdiff.mp hxQ).1
    have hxNotC : x ∉ C := by
      intro h
      exact (Finset.mem_sdiff.mp hxP).2 (Finset.mem_union.mpr (Or.inl h))
    exact hxNotC hxC
  have hPQcard : ((A \ (C ∪ D)) ∪ (C \ (A ∪ B))).card = 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hPcard, hQcard]
  have hEunion : E ∩ (A ∪ C) = (A \ (C ∪ D)) ∪ (C \ (A ∪ B)) := by
    rw [Finset.inter_union_distrib_left, ← Finset.inter_comm A E, hAeq,
      ← Finset.inter_comm C E, hCeq]
  have hRcard : (E ∩ (A ∪ C)ᶜ).card = 2 := by
    have hcard := Finset.card_sdiff_add_card_inter E (A ∪ C)
    rw [Finset.sdiff_eq_inter_compl, hEunion, hPQcard, hEcard] at hcard
    omega; done
  obtain ⟨p, hP⟩ := Finset.card_eq_one.mp hPcard
  obtain ⟨q, hQ⟩ := Finset.card_eq_one.mp hQcard
  refine ⟨p, q, hP, hQ, hRcard, ?_⟩
  ext x
  constructor
  · intro hxE
    by_cases hxR : x ∈ (A ∪ C)ᶜ
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxE, hxR⟩))
    · have hxUnion : x ∈ A ∪ C := by
        by_contra hnot
        exact hxR (Finset.mem_compl.mpr hnot)
      have hxPQ : x ∈ E ∩ (A ∪ C) := Finset.mem_inter.mpr ⟨hxE, hxUnion⟩
      rw [hEunion, hP, hQ] at hxPQ
      exact Finset.mem_union.mpr (Or.inl hxPQ)
  · intro hx
    rcases Finset.mem_union.mp hx with hxPQ | hxER
    · have hxUnion : x ∈ (A \ (C ∪ D)) ∪ (C \ (A ∪ B)) := by
        rw [hP, hQ]
        exact hxPQ
      rw [← hEunion] at hxUnion
      exact (Finset.mem_inter.mp hxUnion).1
    · exact (Finset.mem_inter.mp hxER).1

/-- Three distinct two-subsets of a three-set contain each of its labels
exactly twice.  This is the only finite saturation fact used below. -/
lemma indicator_sum_eq_two_of_three_distinct_two_subsets
    {ι : Type*} [DecidableEq ι] {R S T U : Finset ι}
    (hR : R.card = 3) (hS : S ⊆ R) (hT : T ⊆ R) (hU : U ⊆ R)
    (hScard : S.card = 2) (hTcard : T.card = 2) (hUcard : U.card = 2)
    (hST : S ≠ T) (hSU : S ≠ U) (hTU : T ≠ U) {x : ι} (hx : x ∈ R) :
    (if x ∈ S then 1 else 0) + (if x ∈ T then 1 else 0) +
      (if x ∈ U then 1 else 0) = 2 := by
  obtain ⟨a, b, c, hab, hac, hbc, hRabc⟩ := Finset.card_eq_three.mp hR
  have classify : ∀ S' : Finset ι, S' ⊆ {a, b, c} → S'.card = 2 →
      S' = {a, b} ∨ S' = {a, c} ∨ S' = {b, c} := by
    intro S' hS' hcard
    obtain ⟨y, z, hyz, hS'eq⟩ := Finset.card_eq_two.mp hcard
    have hy := hS' (by rw [hS'eq]; exact Finset.mem_insert_self y {z})
    have hz := hS' (by rw [hS'eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
    subst R
    rw [hS'eq]
    rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
      simp_all [Finset.pair_comm]
    done
  subst R
  have hS' := classify S hS hScard
  have hT' := classify T hT hTcard
  have hU' := classify U hU hUcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;>
    rcases hS' with rfl | rfl | rfl <;>
    rcases hT' with rfl | rfl | rfl <;>
    rcases hU' with rfl | rfl | rfl <;> simp_all [eq_comm]
  done

/-- Incidence form of saturation for three third-profile blocks. -/
lemma thirdProfile_three_indicator_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C D E F G : Finset ι}
    (hgeom : TargetFourGeometry A B C D)
    (hE : ThirdProfile A B C D E) (hF : ThirdProfile A B C D F)
    (hG : ThirdProfile A B C D G) (hR : ((A ∪ C)ᶜ).card = 3)
    (hEF : E ≠ F) (hEG : E ≠ G) (hFG : F ≠ G) (x : ι) :
    (if x ∈ E then 1 else 0) + (if x ∈ F then 1 else 0) +
        (if x ∈ G then 1 else 0) =
      3 * ((if x ∈ A \ (C ∪ D) then 1 else 0) +
        (if x ∈ C \ (A ∪ B) then 1 else 0)) +
        2 * (if x ∈ (A ∪ C)ᶜ then 1 else 0) := by
  obtain ⟨p, q, hPE, hQE, hRE, hEnorm⟩ := thirdProfile_normal_form hgeom hE
  obtain ⟨p', q', hPF, hQF, hRF, hFnorm⟩ := thirdProfile_normal_form hgeom hF
  obtain ⟨p'', q'', hPG, hQG, hRG, hGnorm⟩ := thirdProfile_normal_form hgeom hG
  have hp : p' = p := by
    rw [hPE] at hPF
    exact (Finset.singleton_inj.mp hPF).symm
  have hq : q' = q := by
    rw [hQE] at hQF
    exact (Finset.singleton_inj.mp hQF).symm
  have hp'' : p'' = p := by
    rw [hPE] at hPG
    exact (Finset.singleton_inj.mp hPG).symm
  have hq'' : q'' = q := by
    rw [hQE] at hQG
    exact (Finset.singleton_inj.mp hQG).symm
  subst p'
  subst q'
  subst p''
  subst q''
  have hSE : E ∩ (A ∪ C)ᶜ ⊆ (A ∪ C)ᶜ := Finset.inter_subset_right
  have hSF : F ∩ (A ∪ C)ᶜ ⊆ (A ∪ C)ᶜ := Finset.inter_subset_right
  have hSG : G ∩ (A ∪ C)ᶜ ⊆ (A ∪ C)ᶜ := Finset.inter_subset_right
  have hSEF : E ∩ (A ∪ C)ᶜ ≠ F ∩ (A ∪ C)ᶜ := by
    intro heq
    apply hEF
    rw [hEnorm, hFnorm, heq]
  have hSEG : E ∩ (A ∪ C)ᶜ ≠ G ∩ (A ∪ C)ᶜ := by
    intro heq
    apply hEG
    rw [hEnorm, hGnorm, heq]
  have hSFG : F ∩ (A ∪ C)ᶜ ≠ G ∩ (A ∪ C)ᶜ := by
    intro heq
    apply hFG
    rw [hFnorm, hGnorm, heq]
  have hpq : p ≠ q := by
    have hpP : p ∈ A \ (C ∪ D) := by
      rw [hPE]
      exact Finset.mem_singleton_self p
    have hqQ : q ∈ C \ (A ∪ B) := by
      rw [hQE]
      exact Finset.mem_singleton_self q
    intro heq
    subst q
    exact (Finset.mem_sdiff.mp hpP).2
      (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hqQ).1))
  by_cases hxR : x ∈ (A ∪ C)ᶜ
  · have hxP : x ∉ A \ (C ∪ D) := by
      intro hx
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
      exact (Finset.mem_compl.mp hxR) (Finset.mem_union.mpr (Or.inl hxA))
    have hxQ : x ∉ C \ (A ∪ B) := by
      intro hx
      have hxC : x ∈ C := (Finset.mem_sdiff.mp hx).1
      exact (Finset.mem_compl.mp hxR) (Finset.mem_union.mpr (Or.inr hxC))
    have hpA : p ∈ A := by
      have hp : p ∈ A \ (C ∪ D) := by
        rw [hPE]
        exact Finset.mem_singleton_self p
      exact Finset.sdiff_subset hp
    have hqC : q ∈ C := by
      have hq : q ∈ C \ (A ∪ B) := by
        rw [hQE]
        exact Finset.mem_singleton_self q
      exact Finset.sdiff_subset hq
    have hpR : p ∉ (A ∪ C)ᶜ := by
      intro hp
      exact (Finset.mem_compl.mp hp) (Finset.mem_union.mpr (Or.inl hpA))
    have hqR : q ∉ (A ∪ C)ᶜ := by
      intro hq
      exact (Finset.mem_compl.mp hq) (Finset.mem_union.mpr (Or.inr hqC))
    have hcount := indicator_sum_eq_two_of_three_distinct_two_subsets
      hR hSE hSF hSG hRE hRF hRG hSEF hSEG hSFG hxR
    rw [hEnorm, hFnorm, hGnorm, hPE, hQE]
    clear hEnorm hFnorm hGnorm
    by_cases hxp : x = p <;> by_cases hxq : x = q <;>
      simp_all [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_inter, hcount]
    done
  · have hxE : x ∉ E ∩ (A ∪ C)ᶜ := fun h => hxR (Finset.mem_inter.mp h).2
    have hxF : x ∉ F ∩ (A ∪ C)ᶜ := fun h => hxR (Finset.mem_inter.mp h).2
    have hxG : x ∉ G ∩ (A ∪ C)ᶜ := fun h => hxR (Finset.mem_inter.mp h).2
    rw [hEnorm, hFnorm, hGnorm, hPE, hQE]
    clear hEnorm hFnorm hGnorm
    by_cases hxp : x = p <;> by_cases hxq : x = q <;>
      simp_all only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        hxE, hxF, hxG, hxR, hxp, hxq, hpq, eq_comm, ite_true, ite_false,
        false_or, or_false, true_or, or_true, Nat.mul_zero, Nat.mul_one,
        Nat.add_zero, Nat.zero_add] <;> rfl

/-- Weighted intersection identity for three distinct third-profile blocks. -/
lemma card_inter_sum_of_three_thirdProfiles {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C D E F G V : Finset ι}
    (hgeom : TargetFourGeometry A B C D)
    (hE : ThirdProfile A B C D E) (hF : ThirdProfile A B C D F)
    (hG : ThirdProfile A B C D G) (hR : ((A ∪ C)ᶜ).card = 3)
    (hEF : E ≠ F) (hEG : E ≠ G) (hFG : F ≠ G) :
    (E ∩ V).card + (F ∩ V).card + (G ∩ V).card =
      3 * ((A \ (C ∪ D) ∩ V).card + (C \ (A ∪ B) ∩ V).card) +
        2 * ((A ∪ C)ᶜ ∩ V).card := by
  rw [card_inter_eq_sum_indicator, card_inter_eq_sum_indicator,
    card_inter_eq_sum_indicator, card_inter_eq_sum_indicator,
    card_inter_eq_sum_indicator, card_inter_eq_sum_indicator]
  repeat rw [← Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum]
  repeat rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _hx
  exact thirdProfile_three_indicator_sum hgeom hE hF hG hR hEF hEG hFG x

/-- **Saturated third-profile obstruction.**  No five-set can meet `A`, `C`,
and all three distinct third-profile blocks in exactly two labels. -/
theorem not_fifthProfile_of_three_thirdProfiles
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = 10)
    {A B C D E F G V : Finset ι}
    (hgeom : TargetFourGeometry A B C D)
    (hE : ThirdProfile A B C D E) (hF : ThirdProfile A B C D F)
    (hG : ThirdProfile A B C D G)
    (hEF : E ≠ F) (hEG : E ≠ G) (hFG : F ≠ G)
    (hVcard : V.card = 5)
    (hAV : (A ∩ V).card = 2) (hCV : (C ∩ V).card = 2)
    (hEV : (E ∩ V).card = 2) (hFV : (F ∩ V).card = 2)
    (hGV : (G ∩ V).card = 2) : False := by
  have hgeom0 := hgeom
  obtain ⟨hAcard, hCcard, hAC, hCB, hAD, hBA, hDC, hBD⟩ := hgeom
  have hACunion : (A ∪ C).card = 7 := by
    have hc := Finset.card_union_add_card_inter A C
    rw [hAcard, hCcard, hAC] at hc
    omega; done
  have hR : ((A ∪ C)ᶜ).card = 3 := by
    rw [Finset.card_compl, hcard, hACunion]
  have hweighted := card_inter_sum_of_three_thirdProfiles hgeom0 hE hF hG
    hR hEF hEG hFG (V := V)
  rw [hEV, hFV, hGV] at hweighted
  have hRsplit : ((A ∪ C)ᶜ ∩ V).card + (V ∩ (A ∪ C)).card = 5 := by
    have hc := Finset.card_sdiff_add_card_inter V (A ∪ C)
    rw [Finset.sdiff_eq_inter_compl, hVcard] at hc
    rw [Finset.inter_comm]
    exact hc
  have hVA : (V ∩ A).card = 2 := by
    rw [Finset.inter_comm]
    exact hAV
  have hVC : (V ∩ C).card = 2 := by
    rw [Finset.inter_comm]
    exact hCV
  have hinter : (V ∩ A) ∩ (V ∩ C) = V ∩ A ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · intro hx
      exact ⟨⟨hx.1.1, hx.1.2⟩, hx.2.2⟩
    · intro hx
      exact ⟨⟨hx.1.1, hx.1.2⟩, hx.1.1, hx.2⟩
  have hACV : (V ∩ (A ∪ C)).card + (V ∩ A ∩ C).card = 4 := by
    have hc := Finset.card_union_add_card_inter (V ∩ A) (V ∩ C)
    rw [hVA, hVC, ← Finset.inter_union_distrib_left, hinter] at hc
    exact hc
  have hsmall : (V ∩ A ∩ C).card ≤ 1 := by
    have hsub : V ∩ A ∩ C ⊆ A ∩ C := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2,
        (Finset.mem_inter.mp hx).2⟩
    have hle := Finset.card_le_card hsub
    rw [hAC] at hle
    exact hle
  have hr : ((A ∪ C)ᶜ ∩ V).card = 1 ∨ ((A ∪ C)ᶜ ∩ V).card = 2 := by
    omega; done
  rcases hr with hr | hr <;> rw [hr] at hweighted <;> omega
  done

attribute [-instance] Classical.propDecidable

/-- The saturation hypothesis is nonvacuous as finite label geometry: the
canonical self-dual blocks have exactly the three displayed third profiles.
This is a finite model only, not a coefficient-level nonvacuity claim. -/
theorem canonical_saturated_third_geometry :
    TargetFourGeometry canonicalA canonicalB canonicalC canonicalD ∧
      ThirdProfile canonicalA canonicalB canonicalC canonicalD {3, 6, 7, 8} ∧
      ThirdProfile canonicalA canonicalB canonicalC canonicalD {3, 6, 7, 9} ∧
      ThirdProfile canonicalA canonicalB canonicalC canonicalD {3, 6, 8, 9} ∧
      ({3, 6, 7, 8} : Finset (Fin 10)) ≠ {3, 6, 7, 9} ∧
      ({3, 6, 7, 8} : Finset (Fin 10)) ≠ {3, 6, 8, 9} ∧
      ({3, 6, 7, 9} : Finset (Fin 10)) ≠ {3, 6, 8, 9} := of_decide_eq_true rfl

attribute [instance] Classical.propDecidable

/-- **Conditional five-set scalar synchronization.**  In the actual normalized
`(7,10)` configuration, assume that the third four-set scalar class has three
distinct label representatives.  Then every minimal detected five-set has one
of the three scalars `0`, `lamC`, or that common third scalar.  The proof uses
the new saturation obstruction above; uniqueness of a third four-set scalar by
itself would not suffice. -/
theorem exists_three_scalar_bound_on_minimal_five
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C : Finset (Fin 10)} {mu : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4) :
    ∃ lamC : F, lamC ≠ 0 ∧ MinimalDetected α C ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      ∀ {E G H V : Finset (Fin 10)} {lam3 lamV : F},
        MinimalDetected α E → MinimalDetected α G → MinimalDetected α H →
        MinimalDetected α V → E.card = 4 → G.card = 4 → H.card = 4 →
        V.card = 5 →
        (∀ σ, partSum β E σ = lam3 * partSum α E σ) →
        (∀ σ, partSum β G σ = lam3 * partSum α G σ) →
        (∀ σ, partSum β H σ = lam3 * partSum α H σ) →
        (∀ σ, partSum β V σ = lamV * partSum α V σ) →
        lam3 ≠ 0 → lam3 ≠ lamC → E ≠ G → E ≠ H → G ≠ H →
        lamV = 0 ∨ lamV = lamC ∨ lamV = lam3 := by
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
  have hgeom : TargetFourGeometry A B C D :=
    ⟨hAcard, hCcard, hAC, hCB, hAD, hBA, hDC, hBD⟩
  refine ⟨lamC, hlamC, hCmin, hC, ?_⟩
  intro E G H V lam3 lamV hEmin hGmin hHmin hVmin hEcard hGcard hHcard
    hVcard hE hG hH hV hlam30 hlam3C hEG hEH hGH
  have thirdProfile_of_scalar_ne : ∀ {S : Finset (Fin 10)} {lamS : F},
      MinimalDetected α S → S.card = 4 →
      (∀ σ, partSum β S σ = lamS * partSum α S σ) →
      lamS ≠ 0 → lamS ≠ lamC → ThirdProfile A B C D S := by
    intro S lamS hSmin hScard hS hS0 hSC
    have hAS : (A ∩ S).card = 1 := by
      apply card_inter_eq_one_of_not_nearOrDisjoint hAcard hScard
      intro hnear
      have heq := scalar_eq_of_shortLink hP hK hAmin hSmin hnear hA hS
      exact hS0 heq.symm
    have hCS : (C ∩ S).card = 1 := by
      apply card_inter_eq_one_of_not_nearOrDisjoint hCcard hScard
      intro hnear
      have heq := scalar_eq_of_shortLink hP hK hCmin hSmin hnear hC hS
      exact hSC heq.symm
    have hSB : (S ∩ B).card = 2 := by
      by_contra hne
      have heq := scalar_eq_of_card_inter_ne_two hP hSmin hBmin
        hScard hBcard hne hS hB
      exact hS0 heq
    have hSD : (S ∩ D).card = 2 := by
      by_contra hne
      have heq := scalar_eq_of_card_inter_ne_two hP hSmin hDmin
        hScard hDcard hne hS hD
      exact hSC heq
    exact ⟨hScard, hAS, hCS, hSB, hSD⟩
  have splitTwo_of_ne : ∀ {S : Finset (Fin 10)} {lamS : F},
      MinimalDetected α S → S.card = 4 →
      (∀ σ, partSum β S σ = lamS * partSum α S σ) → lamS ≠ lamV →
      (S ∩ V).card = 2 := by
    intro S lamS hSmin hScard hS hSne
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hSmin hVmin
      hScard hVcard hne hS hV
    exact hSne heq
  by_cases hV0 : lamV = 0
  · exact Or.inl hV0
  by_cases hVC : lamV = lamC
  · exact Or.inr (Or.inl hVC)
  by_cases hV3 : lamV = lam3
  · exact Or.inr (Or.inr hV3)
  exfalso
  have hAV : (A ∩ V).card = 2 := splitTwo_of_ne hAmin hAcard hA (Ne.symm hV0)
  have hCV : (C ∩ V).card = 2 := splitTwo_of_ne hCmin hCcard hC (Ne.symm hVC)
  have hEV : (E ∩ V).card = 2 := splitTwo_of_ne hEmin hEcard hE (Ne.symm hV3)
  have hGV : (G ∩ V).card = 2 := splitTwo_of_ne hGmin hGcard hG (Ne.symm hV3)
  have hHV : (H ∩ V).card = 2 := splitTwo_of_ne hHmin hHcard hH (Ne.symm hV3)
  have hEprofile : ThirdProfile A B C D E :=
    thirdProfile_of_scalar_ne hEmin hEcard hE hlam30 hlam3C
  have hGprofile : ThirdProfile A B C D G :=
    thirdProfile_of_scalar_ne hGmin hGcard hG hlam30 hlam3C
  have hHprofile : ThirdProfile A B C D H :=
    thirdProfile_of_scalar_ne hHmin hHcard hH hlam30 hlam3C
  exact not_fifthProfile_of_three_thirdProfiles (Fintype.card_fin 10) hgeom
    hEprofile hGprofile hHprofile hEG hEH hGH hVcard hAV hCV hEV hGV hHV

end Zpd.PaperM2.TargetFourFiveScalar
