import Research.Zpd.PaperNullstellensatzM2TargetFourComplementDescent

/-!
# Complementary new five-set scalars at `(7,10)`

A distinct-scalar pair of complementary minimal five-sets has intersection
cardinality two or three.  This file develops the corresponding arbitrary-label
geometry for two existing third-profile four-sets.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TwoProfileFiveScalar

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.ProperZeroSplit
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.MixedRankScalar
open Zpd.PaperM2.TargetFourFiveScalar
open Zpd.PaperM2.TargetFourComplementDescent
open Zpd.PaperM2.TargetFourThirdScalar

set_option linter.unusedTactic false

/-- Intersection with an explicit pair as a sum of membership indicators. -/
lemma card_inter_pair_eq_indicator
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} {S V : Finset ι}
    (hS : S = {a, b}) (hab : a ≠ b) :
    (S ∩ V).card = (if a ∈ V then 1 else 0) + (if b ∈ V then 1 else 0) := by
  rw [Finset.inter_comm, card_inter_eq_sum_indicator, hS]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, hab, not_false_eq_true]

/-- Intersection with an explicit triple as a sum of membership indicators. -/
lemma card_inter_triple_eq_indicator
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ι} {S V : Finset ι}
    (hS : S = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (S ∩ V).card = (if a ∈ V then 1 else 0) +
      ((if b ∈ V then 1 else 0) + (if c ∈ V then 1 else 0)) := by
  rw [Finset.inter_comm, card_inter_eq_sum_indicator, hS]
  have ha : a ∉ ({b, c} : Finset ι) := by simp [hab, hac]; done
  have hb : b ∉ ({c} : Finset ι) := by simp [hbc]; done
  rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]

/-- Intersection with an explicit four-element set as a sum of membership
indicators. -/
lemma card_inter_four_eq_indicator
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c d : ι} {S V : Finset ι}
    (hS : S = {a, b, c, d}) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (S ∩ V).card = (if a ∈ V then 1 else 0) + ((if b ∈ V then 1 else 0) +
      ((if c ∈ V then 1 else 0) + (if d ∈ V then 1 else 0))) := by
  rw [Finset.inter_comm, card_inter_eq_sum_indicator, hS]
  have ha : a ∉ ({b, c, d} : Finset ι) := by simp [hab, hac, had]; done
  have hb : b ∉ ({c, d} : Finset ι) := by simp [hbc, hbd]; done
  have hc : c ∉ ({d} : Finset ι) := by simp [hcd]; done
  rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc,
    Finset.sum_singleton]

/-- Cardinality of intersection with a set decomposed into an explicit pair
and a disjoint private part. -/
lemma card_union_pair_private_inter
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} {A S V : Finset ι}
    (hA : A = {a, b} ∪ S) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    (A ∩ V).card = (if a ∈ V then 1 else 0) +
      ((if b ∈ V then 1 else 0) + (S ∩ V).card) := by
  have hset : A ∩ V = ({a, b} ∩ V) ∪ (S ∩ V) := by
    calc
      A ∩ V = ({a, b} ∪ S) ∩ V := congrArg (fun T => T ∩ V) hA
      _ = ({a, b} ∩ V) ∪ (S ∩ V) := Finset.union_inter_distrib_right _ _ _
  have hdisj : Disjoint ({a, b} ∩ V) (S ∩ V) := by
    apply Finset.disjoint_left.mpr
    intro y hyp hys
    have hyS := (Finset.mem_inter.mp hys).1
    have hyab := (Finset.mem_inter.mp hyp).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyab
    exact hyab.elim (fun hya => ha (hya ▸ hyS)) (fun hyb => hb (hyb ▸ hyS))
  rw [hset, Finset.card_union_of_disjoint hdisj,
    card_inter_pair_eq_indicator (rfl : ({a, b} : Finset ι) = {a, b}) hab]
  exact Nat.add_assoc _ _ _

/-- Distinct complementary five-set scalar classes can meet only in two or
three labels.  This is the set-level form used by the geometric argument. -/
def SeparatedFive {ι : Type*} [DecidableEq ι]
    (V W : Finset ι) : Prop :=
  (V ∩ W).card = 2 ∨ (V ∩ W).card = 3

attribute [-instance] Classical.propDecidable

/-- Separation of explicit finite sets is kernel-decidable. -/
instance decidableSeparatedFive {ι : Type*} [DecidableEq ι]
    (V W : Finset ι) : Decidable (SeparatedFive V W) := by
  unfold SeparatedFive
  infer_instance

attribute [instance] Classical.propDecidable

/-- Complement and union bounds for two separated five-sets. -/
lemma separatedFive_of_not_nearOrDisjoint
    {V W : Finset (Fin 10)} (hVcard : V.card = 5) (hWcard : W.card = 5)
    (h : ¬ NearOrDisjoint V W) (hc : ¬ NearOrDisjoint V Wᶜ) :
    SeparatedFive V W := by
  have hWccard : Wᶜ.card = 5 := by
    rw [Finset.card_compl, Fintype.card_fin, hWcard]
  have hmain : 1 ≤ (V ∩ W).card ∧ (V ∩ W).card ≤ 3 := by
    have hdisj : ¬ Disjoint V W := by
      intro hd
      exact h (Or.inl hd)
    have hpos : 0 < (V ∩ W).card := by
      apply Finset.card_pos.mpr
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      exact hdisj (Finset.disjoint_iff_inter_eq_empty.mpr hempty)
    have hunion : 6 < (V ∪ W).card := by
      by_contra hnot
      exact h (Or.inr (Nat.le_of_not_gt hnot))
    have hcards := Finset.card_union_add_card_inter V W
    rw [hVcard, hWcard] at hcards
    have hupper : (V ∩ W).card ≤ 3 := by omega; done
    exact ⟨hpos, hupper⟩
  have hcompl : 1 ≤ (V ∩ Wᶜ).card ∧ (V ∩ Wᶜ).card ≤ 3 := by
    have hdisj : ¬ Disjoint V Wᶜ := by
      intro hd
      exact hc (Or.inl hd)
    have hpos : 0 < (V ∩ Wᶜ).card := by
      apply Finset.card_pos.mpr
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      exact hdisj (Finset.disjoint_iff_inter_eq_empty.mpr hempty)
    have hunion : 6 < (V ∪ Wᶜ).card := by
      by_contra hnot
      exact hc (Or.inr (Nat.le_of_not_gt hnot))
    have hcards := Finset.card_union_add_card_inter V Wᶜ
    rw [hVcard, hWccard] at hcards
    have hupper : (V ∩ Wᶜ).card ≤ 3 := by omega; done
    exact ⟨hpos, hupper⟩
  have hsplit : (V ∩ Wᶜ).card + (V ∩ W).card = 5 := by
    have hcards := Finset.card_sdiff_add_card_inter V W
    rw [Finset.sdiff_eq_inter_compl, hVcard] at hcards
    exact hcards
  unfold SeparatedFive
  omega; done

/-- Scalar separation for two minimal five-sets and the complement of the
second forces the two-or-three intersection alternative. -/
theorem separatedFive_of_complement_scalar_separation
    {F : Type*} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {V W : Finset (Fin 10)} {lamV lamW : F}
    (hVmin : MinimalDetected α V) (hWmin : MinimalDetected α W)
    (hWcmin : MinimalDetected α Wᶜ)
    (hVcard : V.card = 5) (hWcard : W.card = 5)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hW : ∀ σ, partSum β W σ = lamW * partSum α W σ)
    (hWc : ∀ σ, partSum β Wᶜ σ = lamW * partSum α Wᶜ σ)
    (hne : lamV ≠ lamW) : SeparatedFive V W := by
  apply separatedFive_of_not_nearOrDisjoint hVcard hWcard
  · intro hnear
    exact hne (scalar_eq_of_shortLink hP hK hVmin hWmin hnear hV hW)
  · intro hnear
    exact hne (scalar_eq_of_shortLink hP hK hVmin hWcmin hnear hV hWc)

/-- A two-element subset of an explicitly displayed three-element set is one
of its three displayed pairs. -/
lemma eq_pair_of_card_two_of_subset_triple
    {ι : Type*} [DecidableEq ι] {a b c : ι} {S : Finset ι}
    (hsub : S ⊆ {a, b, c}) (hcard : S.card = 2) :
    S = {a, b} ∨ S = {a, c} ∨ S = {b, c} := by
  obtain ⟨y, z, hyz, hSeq⟩ := Finset.card_eq_two.mp hcard
  have hy := hsub (by rw [hSeq]; exact Finset.mem_insert_self y {z})
  have hz := hsub (by
    rw [hSeq]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
  rw [hSeq]
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    simp_all [Finset.pair_comm]
  done

/-- Two distinct pairs in a three-set have a common label and one private
label apiece. -/
lemma exists_common_and_private_of_distinct_pairs
    {ι : Type*} [DecidableEq ι] {R S T : Finset ι}
    (hR : R.card = 3) (hSsub : S ⊆ R) (hTsub : T ⊆ R)
    (hScard : S.card = 2) (hTcard : T.card = 2) (hST : S ≠ T) :
    ∃ r e f : ι, R = {r, e, f} ∧ S = {r, f} ∧ T = {r, e} ∧
      r ≠ e ∧ r ≠ f ∧ e ≠ f := by
  obtain ⟨a, b, c, hab, hac, hbc, hRabc⟩ := Finset.card_eq_three.mp hR
  have hS := eq_pair_of_card_two_of_subset_triple (hRabc ▸ hSsub) hScard
  have hT := eq_pair_of_card_two_of_subset_triple (hRabc ▸ hTsub) hTcard
  subst R
  rcases hS with rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl
  · exact (hST rfl).elim
  · refine ⟨a, c, b, ?_, ?_, ?_, hac, hab, hbc.symm⟩ <;> ext x <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
    done
  · refine ⟨b, c, a, ?_, ?_, ?_, hbc, hab.symm, hac.symm⟩ <;> ext x <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
    done
  · refine ⟨a, b, c, ?_, ?_, ?_, hab, hac, hbc⟩ <;> ext x <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
    done
  · exact (hST rfl).elim
  · refine ⟨c, b, a, ?_, ?_, ?_, hbc.symm, hac.symm, hab.symm⟩ <;> ext x <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
    done
  · refine ⟨b, a, c, ?_, ?_, ?_, hab.symm, hbc, hac⟩ <;> ext x <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
    done
  · refine ⟨c, a, b, ?_, ?_, ?_, hac.symm, hbc.symm, hab⟩ <;> ext x <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
    done
  · exact (hST rfl).elim

/-- The two distinguished four-sets in the self-dual geometry decompose into
their common label, their private singleton, and a private pair. -/
lemma exists_distinguished_decompositions
    {A B C D : Finset (Fin 10)} (hgeom : TargetFourGeometry A B C D) :
    ∃ x p q : Fin 10, A ∩ C = {x} ∧
      A \ (C ∪ D) = {p} ∧ C \ (A ∪ B) = {q} ∧
      A = {x, p} ∪ (A ∩ D) ∧ C = {x, q} ∪ (C ∩ B) := by
  obtain ⟨hAcard, hCcard, hAC, hCB, hAD, hBA, hDC, hBD⟩ := hgeom
  have hPcard : (A \ (C ∪ D)).card = 1 :=
    Zpd.PaperM2.TargetFourThirdScalar.card_private_left_eq_one
      hAcard hAC hAD hDC
  have hQcard : (C \ (A ∪ B)).card = 1 :=
    Zpd.PaperM2.TargetFourThirdScalar.card_private_right_eq_one
      hCcard hAC hCB hBA
  obtain ⟨x, hX⟩ := Finset.card_eq_one.mp hAC
  obtain ⟨p, hP⟩ := Finset.card_eq_one.mp hPcard
  obtain ⟨q, hQ⟩ := Finset.card_eq_one.mp hQcard
  have hxA : x ∈ A := by
    have hx : x ∈ A ∩ C := by rw [hX]; exact Finset.mem_singleton_self x
    exact (Finset.mem_inter.mp hx).1
  have hxC : x ∈ C := by
    have hx : x ∈ A ∩ C := by rw [hX]; exact Finset.mem_singleton_self x
    exact (Finset.mem_inter.mp hx).2
  have hpA : p ∈ A := by
    have hp : p ∈ A \ (C ∪ D) := by rw [hP]; exact Finset.mem_singleton_self p
    exact (Finset.mem_sdiff.mp hp).1
  have hqC : q ∈ C := by
    have hq : q ∈ C \ (A ∪ B) := by rw [hQ]; exact Finset.mem_singleton_self q
    exact (Finset.mem_sdiff.mp hq).1
  refine ⟨x, p, q, hX, hP, hQ, ?_, ?_⟩
  · ext y
    constructor
    · intro hyA
      by_cases hyC : y ∈ C
      · have hyx : y = x := by
          have hy : y ∈ A ∩ C := Finset.mem_inter.mpr ⟨hyA, hyC⟩
          rw [hX, Finset.mem_singleton] at hy
          exact hy
        exact Finset.mem_union.mpr (Or.inl (by simp only [Finset.mem_insert,
          Finset.mem_singleton, hyx, true_or]))
      · by_cases hyD : y ∈ D
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hyA, hyD⟩))
        · have hyp : y = p := by
            have hy : y ∈ A \ (C ∪ D) := Finset.mem_sdiff.mpr ⟨hyA,
              fun hmem => (Finset.mem_union.mp hmem).elim hyC hyD⟩
            rw [hP, Finset.mem_singleton] at hy
            exact hy
          exact Finset.mem_union.mpr (Or.inl (by simp only [Finset.mem_insert,
            Finset.mem_singleton, hyp, or_true]))
    · intro hy
      rcases Finset.mem_union.mp hy with hyxp | hyAD
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hyxp
        exact hyxp.elim (fun hyx => hyx ▸ hxA) (fun hyp => hyp ▸ hpA)
      · exact (Finset.mem_inter.mp hyAD).1
  · ext y
    constructor
    · intro hyC
      by_cases hyA : y ∈ A
      · have hyx : y = x := by
          have hy : y ∈ A ∩ C := Finset.mem_inter.mpr ⟨hyA, hyC⟩
          rw [hX, Finset.mem_singleton] at hy
          exact hy
        exact Finset.mem_union.mpr (Or.inl (by simp only [Finset.mem_insert,
          Finset.mem_singleton, hyx, true_or]))
      · by_cases hyB : y ∈ B
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hyC, hyB⟩))
        · have hyq : y = q := by
            have hy : y ∈ C \ (A ∪ B) := Finset.mem_sdiff.mpr ⟨hyC,
              fun hmem => (Finset.mem_union.mp hmem).elim hyA hyB⟩
            rw [hQ, Finset.mem_singleton] at hy
            exact hy
          exact Finset.mem_union.mpr (Or.inl (by simp only [Finset.mem_insert,
            Finset.mem_singleton, hyq, or_true]))
    · intro hy
      rcases Finset.mem_union.mp hy with hyxq | hyCB
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hyxq
        exact hyxq.elim (fun hyx => hyx ▸ hxC) (fun hyq => hyq ▸ hqC)
      · exact (Finset.mem_inter.mp hyCB).1

/-- Two distinct third profiles simultaneously determine a common outer label
and one private outer label apiece. -/
lemma exists_twoProfile_coordinates
    {A B C D E F : Finset (Fin 10)} (hgeom : TargetFourGeometry A B C D)
    (hE : ThirdProfile A B C D E) (hF : ThirdProfile A B C D F)
    (hEF : E ≠ F) :
    ∃ x p q r e f : Fin 10,
      A ∩ C = {x} ∧ A \ (C ∪ D) = {p} ∧ C \ (A ∪ B) = {q} ∧
      A = {x, p} ∪ (A ∩ D) ∧ C = {x, q} ∪ (C ∩ B) ∧
      (A ∪ C)ᶜ = {r, e, f} ∧
      E = {p, q, r, f} ∧ F = {p, q, r, e} ∧
      r ≠ e ∧ r ≠ f ∧ e ≠ f := by
  obtain ⟨x, p, q, hX, hP, hQ, hAform, hCform⟩ :=
    exists_distinguished_decompositions hgeom
  obtain ⟨p', q', hPE, hQE, hRE, hEnorm⟩ := thirdProfile_normal_form hgeom hE
  obtain ⟨p'', q'', hPF, hQF, hRF, hFnorm⟩ := thirdProfile_normal_form hgeom hF
  have hp : p' = p := by
    rw [hP] at hPE
    exact (Finset.singleton_inj.mp hPE).symm
  have hq : q' = q := by
    rw [hQ] at hQE
    exact (Finset.singleton_inj.mp hQE).symm
  have hp' : p'' = p := by
    rw [hP] at hPF
    exact (Finset.singleton_inj.mp hPF).symm
  have hq' : q'' = q := by
    rw [hQ] at hQF
    exact (Finset.singleton_inj.mp hQF).symm
  subst p'
  subst q'
  subst p''
  subst q''
  have houter : E ∩ (A ∪ C)ᶜ ≠ F ∩ (A ∪ C)ᶜ := by
    intro heq
    apply hEF
    rw [hEnorm, hFnorm, heq]
  obtain ⟨hAcard, hCcard, hAC, _hCB, _hAD, _hBA, _hDC, _hBD⟩ := hgeom
  have hACunion : (A ∪ C).card = 7 := by
    have hc := Finset.card_union_add_card_inter A C
    rw [hAcard, hCcard, hAC] at hc
    omega; done
  have hRcard : ((A ∪ C)ᶜ).card = 3 := by
    rw [Finset.card_compl, Fintype.card_fin, hACunion]
  obtain ⟨r, e, f, hRform, hSE, hTF, hre, hrf, hef⟩ :=
    exists_common_and_private_of_distinct_pairs hRcard
      (Finset.inter_subset_right : E ∩ (A ∪ C)ᶜ ⊆ (A ∪ C)ᶜ)
      (Finset.inter_subset_right : F ∩ (A ∪ C)ᶜ ⊆ (A ∪ C)ᶜ)
      hRE hRF houter
  refine ⟨x, p, q, r, e, f, hX, hP, hQ, hAform, hCform, hRform, ?_, ?_, hre, hrf, hef⟩
  · calc
      E = {p, q} ∪ (E ∩ (A ∪ C)ᶜ) := hEnorm
      _ = {p, q, r, f} := by
        rw [hSE]
        ext y
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto; done
  · calc
      F = {p, q} ∪ (F ∩ (A ∪ C)ᶜ) := hFnorm
      _ = {p, q, r, e} := by
        rw [hTF]
        ext y
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto; done

/-- The four possible coordinate types of a five-set having split-two
intersections with the distinguished sets and two third profiles. -/
def TwoProfileFifthType (A B C D V : Finset (Fin 10))
    (x p q r e f : Fin 10) : Prop :=
  (x ∈ V ∧ p ∈ V ∧ q ∉ V ∧ r ∉ V ∧ e ∈ V ∧ f ∈ V ∧
    ((A ∩ D) ∩ V).card = 0 ∧ ((C ∩ B) ∩ V).card = 1) ∨
  (x ∈ V ∧ p ∉ V ∧ q ∈ V ∧ r ∉ V ∧ e ∈ V ∧ f ∈ V ∧
    ((A ∩ D) ∩ V).card = 1 ∧ ((C ∩ B) ∩ V).card = 0) ∨
  (x ∉ V ∧ p ∈ V ∧ q ∉ V ∧ r ∈ V ∧ e ∉ V ∧ f ∉ V ∧
    ((A ∩ D) ∩ V).card = 1 ∧ ((C ∩ B) ∩ V).card = 2) ∨
  (x ∉ V ∧ p ∉ V ∧ q ∈ V ∧ r ∈ V ∧ e ∉ V ∧ f ∉ V ∧
    ((A ∩ D) ∩ V).card = 2 ∧ ((C ∩ B) ∩ V).card = 1)

/-- A five-set meeting both distinguished sets and two distinct third
profiles in two labels has exactly one of four coordinate types. -/
lemma fifthProfile_type_of_coordinates
    {A B C D E F V : Finset (Fin 10)} (hgeom : TargetFourGeometry A B C D)
    {x p q r e f : Fin 10}
    (hX : A ∩ C = {x}) (hP : A \ (C ∪ D) = {p})
    (hQ : C \ (A ∪ B) = {q})
    (hAform : A = {x, p} ∪ (A ∩ D)) (hCform : C = {x, q} ∪ (C ∩ B))
    (hRform : (A ∪ C)ᶜ = {r, e, f})
    (hEform : E = {p, q, r, f}) (hFform : F = {p, q, r, e})
    (hre : r ≠ e) (hrf : r ≠ f) (hef : e ≠ f)
    (hVcard : V.card = 5) (hAV : (A ∩ V).card = 2)
    (hCV : (C ∩ V).card = 2) (hEV : (E ∩ V).card = 2)
    (hFV : (F ∩ V).card = 2) :
    TwoProfileFifthType A B C D V x p q r e f := by
  unfold TwoProfileFifthType
  obtain ⟨_hAcard, _hCcard, _hAC, _hCB, _hAD, hBA, hDC, _hBD⟩ := hgeom
  have hxAC : x ∈ A ∩ C := by rw [hX]; exact Finset.mem_singleton_self x
  have hxA : x ∈ A := (Finset.mem_inter.mp hxAC).1
  have hxC : x ∈ C := (Finset.mem_inter.mp hxAC).2
  have hpP : p ∈ A \ (C ∪ D) := by rw [hP]; exact Finset.mem_singleton_self p
  have hqQ : q ∈ C \ (A ∪ B) := by rw [hQ]; exact Finset.mem_singleton_self q
  have hpA : p ∈ A := (Finset.mem_sdiff.mp hpP).1
  have hqC : q ∈ C := (Finset.mem_sdiff.mp hqQ).1
  have hxp : x ≠ p := by
    intro hx
    subst p
    exact (Finset.mem_sdiff.mp hpP).2 (Finset.mem_union.mpr (Or.inl hxC))
  have hxq : x ≠ q := by
    intro hx
    subst q
    exact (Finset.mem_sdiff.mp hqQ).2 (Finset.mem_union.mpr (Or.inl hxA))
  have hpq : p ≠ q := by
    intro hp
    subst q
    exact (Finset.mem_sdiff.mp hqQ).2 (Finset.mem_union.mpr (Or.inl hpA))
  have hrR : r ∈ (A ∪ C)ᶜ := by
    rw [hRform]
    exact Finset.mem_insert_self r {e, f}
  have heR : e ∈ (A ∪ C)ᶜ := by
    rw [hRform]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self e {f})
  have hfR : f ∈ (A ∪ C)ᶜ := by
    rw [hRform]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self f))
  have hpr : p ≠ r := by
    intro hp
    subst r
    exact (Finset.mem_compl.mp hrR) (Finset.mem_union.mpr (Or.inl hpA))
  have hpf : p ≠ f := by
    intro hp
    subst f
    exact (Finset.mem_compl.mp hfR) (Finset.mem_union.mpr (Or.inl hpA))
  have hpe : p ≠ e := by
    intro hp
    subst e
    exact (Finset.mem_compl.mp heR) (Finset.mem_union.mpr (Or.inl hpA))
  have hqr : q ≠ r := by
    intro hq
    subst r
    exact (Finset.mem_compl.mp hrR) (Finset.mem_union.mpr (Or.inr hqC))
  have hqf : q ≠ f := by
    intro hq
    subst f
    exact (Finset.mem_compl.mp hfR) (Finset.mem_union.mpr (Or.inr hqC))
  have hqe : q ≠ e := by
    intro hq
    subst e
    exact (Finset.mem_compl.mp heR) (Finset.mem_union.mpr (Or.inr hqC))
  have hxNotD : x ∉ D := by
    intro hxD
    exact (Finset.mem_compl.mp (hDC hxD)) hxC
  have hpNotD : p ∉ D := by
    intro hpD
    exact (Finset.mem_sdiff.mp hpP).2 (Finset.mem_union.mpr (Or.inr hpD))
  have hxNotB : x ∉ B := by
    intro hxB
    exact (Finset.mem_compl.mp (hBA hxB)) hxA
  have hqNotB : q ∉ B := by
    intro hqB
    exact (Finset.mem_sdiff.mp hqQ).2 (Finset.mem_union.mpr (Or.inr hqB))
  have hAsum : (if x ∈ V then 1 else 0) +
      ((if p ∈ V then 1 else 0) + ((A ∩ D) ∩ V).card) = 2 := by
    have h := card_union_pair_private_inter (V := V) hAform
      (fun hx => hxNotD (Finset.mem_inter.mp hx).2)
      (fun hp => hpNotD (Finset.mem_inter.mp hp).2) hxp
    rw [hAV] at h
    exact h.symm
  have hCsum : (if x ∈ V then 1 else 0) +
      ((if q ∈ V then 1 else 0) + ((C ∩ B) ∩ V).card) = 2 := by
    have h := card_union_pair_private_inter (V := V) hCform
      (fun hx => hxNotB (Finset.mem_inter.mp hx).2)
      (fun hq => hqNotB (Finset.mem_inter.mp hq).2) hxq
    rw [hCV] at h
    exact h.symm
  have hEsum : (if p ∈ V then 1 else 0) + ((if q ∈ V then 1 else 0) +
      ((if r ∈ V then 1 else 0) + (if f ∈ V then 1 else 0))) = 2 := by
    rw [← card_inter_four_eq_indicator hEform hpq hpr hpf hqr hqf hrf]
    exact hEV
  have hFsum : (if p ∈ V then 1 else 0) + ((if q ∈ V then 1 else 0) +
      ((if r ∈ V then 1 else 0) + (if e ∈ V then 1 else 0))) = 2 := by
    rw [← card_inter_four_eq_indicator hFform hpq hpr hpe hqr hqe hre]
    exact hFV
  have hVA : (V ∩ A).card = 2 := by rw [Finset.inter_comm]; exact hAV
  have hVC : (V ∩ C).card = 2 := by rw [Finset.inter_comm]; exact hCV
  have hinter : (V ∩ A) ∩ (V ∩ C) = V ∩ A ∩ C := by
    ext y
    simp only [Finset.mem_inter]
    constructor
    · intro hy
      exact ⟨⟨hy.1.1, hy.1.2⟩, hy.2.2⟩
    · intro hy
      exact ⟨⟨hy.1.1, hy.1.2⟩, hy.1.1, hy.2⟩
  have hACsum : (V ∩ (A ∪ C)).card + (V ∩ A ∩ C).card = 4 := by
    have hc := Finset.card_union_add_card_inter (V ∩ A) (V ∩ C)
    rw [hVA, hVC, ← Finset.inter_union_distrib_left, hinter] at hc
    exact hc
  have hXcard : (V ∩ A ∩ C).card = (if x ∈ V then 1 else 0) := by
    rw [Finset.inter_assoc, hX]
    by_cases hx : x ∈ V
    · simp [hx]; done
    · simp [hx]; done
  have hsplit : ((A ∪ C)ᶜ ∩ V).card + (V ∩ (A ∪ C)).card = 5 := by
    have hc := Finset.card_sdiff_add_card_inter V (A ∪ C)
    rw [Finset.sdiff_eq_inter_compl, hVcard] at hc
    rw [Finset.inter_comm]
    exact hc
  have hRcard : ((A ∪ C)ᶜ ∩ V).card = 1 + (if x ∈ V then 1 else 0) := by
    omega; done
  have hRsum : (if r ∈ V then 1 else 0) + ((if e ∈ V then 1 else 0) +
      (if f ∈ V then 1 else 0)) = 1 + (if x ∈ V then 1 else 0) := by
    rw [← card_inter_triple_eq_indicator hRform hre hrf hef]
    exact hRcard
  by_cases hx : x ∈ V <;> by_cases hp : p ∈ V <;> by_cases hq : q ∈ V <;>
    by_cases hr : r ∈ V <;> by_cases he : e ∈ V <;> by_cases hf : f ∈ V
  all_goals simp only [hx, hp, hq, hr, he, hf, if_true, if_false, ite_true,
    ite_false, Nat.zero_add, Nat.add_zero, Nat.add_one, Nat.one_add,
    true_and, and_true, false_and, and_false, true_or, or_true, false_or,
    or_false, not_true, not_false, not_false_eq_true] at hAsum hCsum hEsum hFsum hRsum ⊢
  all_goals omega
  done

/-- The sum of the two principal membership coordinates of a survivor. -/
def coordinateSum (x p : Fin 10) (V : Finset (Fin 10)) : ℕ :=
  (if x ∈ V then 1 else 0) + (if p ∈ V then 1 else 0)

/-- Two coordinate types differ in exactly one principal coordinate precisely
when their coordinate sums differ by one. -/
def AdjacentCoordinate (x p : Fin 10) (V W : Finset (Fin 10)) : Prop :=
  coordinateSum x p V + 1 = coordinateSum x p W ∨
    coordinateSum x p W + 1 = coordinateSum x p V

/-- Separation is preserved when the second five-set is complemented. -/
lemma separatedFive_compl_right {V W : Finset (Fin 10)}
    (hVcard : V.card = 5) (hWcard : W.card = 5)
    (hsep : SeparatedFive V W) : SeparatedFive V Wᶜ := by
  have hsplit : (V ∩ Wᶜ).card + (V ∩ W).card = 5 := by
    have hc := Finset.card_sdiff_add_card_inter V W
    rw [Finset.sdiff_eq_inter_compl, hVcard] at hc
    exact hc
  unfold SeparatedFive at hsep ⊢
  omega; done

/-- Four distinct common labels contradict two-or-three separation. -/
lemma not_separatedFive_of_quad
    {ι : Type*} [DecidableEq ι] {a b c d : ι} {V W : Finset ι}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (haV : a ∈ V) (haW : a ∈ W) (hbV : b ∈ V) (hbW : b ∈ W)
    (hcV : c ∈ V) (hcW : c ∈ W) (hdV : d ∈ V) (hdW : d ∈ W)
    (hsep : SeparatedFive V W) : False := by
  let S : Finset ι := {a, b, c, d}
  have hScard : S.card = 4 := by
    dsimp only [S]
    simp [hab, hac, had, hbc, hbd, hcd]
    done
  have hsub : S ⊆ V ∩ W := by
    intro y hy
    dsimp only [S] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact Finset.mem_inter.mpr ⟨haV, haW⟩
    · exact Finset.mem_inter.mpr ⟨hbV, hbW⟩
    · exact Finset.mem_inter.mpr ⟨hcV, hcW⟩
    · exact Finset.mem_inter.mpr ⟨hdV, hdW⟩
  have hle := Finset.card_le_card hsub
  rw [hScard] at hle
  unfold SeparatedFive at hsep
  omega; done

/-- A zero intersection cardinal gives containment in the complement. -/
lemma subset_compl_of_card_inter_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S W : Finset ι}
    (h : (S ∩ W).card = 0) : S ⊆ Wᶜ := by
  have hempty : S ∩ W = ∅ := Finset.card_eq_zero.mp h
  intro x hxS
  apply Finset.mem_compl.mpr
  intro hxW
  have hx : x ∈ S ∩ W := Finset.mem_inter.mpr ⟨hxS, hxW⟩
  rw [hempty] at hx
  exact Finset.notMem_empty x hx

/-- Distinct scalar-compatible survivors must have adjacent principal
coordinate types. -/
lemma adjacentCoordinate_of_separatedFive_of_type
    {A B C D V W : Finset (Fin 10)} (hgeom : TargetFourGeometry A B C D)
    {x p q r e f : Fin 10}
    (hX : A ∩ C = {x}) (hP : A \ (C ∪ D) = {p})
    (hQ : C \ (A ∪ B) = {q}) (hRform : (A ∪ C)ᶜ = {r, e, f})
    (hef : e ≠ f) (hVcard : V.card = 5) (hWcard : W.card = 5)
    (hVtype : TwoProfileFifthType A B C D V x p q r e f)
    (hWtype : TwoProfileFifthType A B C D W x p q r e f)
    (hsep : SeparatedFive V W) : AdjacentCoordinate x p V W := by
  obtain ⟨_hAcard, _hCcard, _hAC, hCBcard, hADcard, hBA, _hDC, _hBD⟩ := hgeom
  have hsepC := separatedFive_compl_right hVcard hWcard hsep
  have hxAC : x ∈ A ∩ C := by rw [hX]; exact Finset.mem_singleton_self x
  have hxA : x ∈ A := (Finset.mem_inter.mp hxAC).1
  have hxC : x ∈ C := (Finset.mem_inter.mp hxAC).2
  have hpP : p ∈ A \ (C ∪ D) := by rw [hP]; exact Finset.mem_singleton_self p
  have hqQ : q ∈ C \ (A ∪ B) := by rw [hQ]; exact Finset.mem_singleton_self q
  have hpA : p ∈ A := (Finset.mem_sdiff.mp hpP).1
  have hqC : q ∈ C := (Finset.mem_sdiff.mp hqQ).1
  have hpNotB : p ∉ B := by
    intro hpB
    exact (Finset.mem_compl.mp (hBA hpB)) hpA
  have hrR : r ∈ (A ∪ C)ᶜ := by rw [hRform]; exact Finset.mem_insert_self r {e, f}
  have heR : e ∈ (A ∪ C)ᶜ := by
    rw [hRform]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self e {f})
  have hfR : f ∈ (A ∪ C)ᶜ := by
    rw [hRform]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self f))
  have hxp : x ≠ p := by
    intro hx
    subst p
    exact (Finset.mem_sdiff.mp hpP).2 (Finset.mem_union.mpr (Or.inl hxC))
  have hxq : x ≠ q := by
    intro hx
    subst q
    exact (Finset.mem_sdiff.mp hqQ).2 (Finset.mem_union.mpr (Or.inl hxA))
  have hxe : x ≠ e := by
    intro hx
    subst e
    exact (Finset.mem_compl.mp heR) (Finset.mem_union.mpr (Or.inl hxA))
  have hxf : x ≠ f := by
    intro hx
    subst f
    exact (Finset.mem_compl.mp hfR) (Finset.mem_union.mpr (Or.inl hxA))
  have hpe : p ≠ e := by
    intro hp
    subst e
    exact (Finset.mem_compl.mp heR) (Finset.mem_union.mpr (Or.inl hpA))
  have hpf : p ≠ f := by
    intro hp
    subst f
    exact (Finset.mem_compl.mp hfR) (Finset.mem_union.mpr (Or.inl hpA))
  have hqe : q ≠ e := by
    intro hq
    subst e
    exact (Finset.mem_compl.mp heR) (Finset.mem_union.mpr (Or.inr hqC))
  have hqf : q ≠ f := by
    intro hq
    subst f
    exact (Finset.mem_compl.mp hfR) (Finset.mem_union.mpr (Or.inr hqC))
  have hpr : p ≠ r := by
    intro hp
    subst r
    exact (Finset.mem_compl.mp hrR) (Finset.mem_union.mpr (Or.inl hpA))
  have hqr : q ≠ r := by
    intro hq
    subst r
    exact (Finset.mem_compl.mp hrR) (Finset.mem_union.mpr (Or.inr hqC))
  have hsepXP : ∀ {V W : Finset (Fin 10)},
      x ∈ V → x ∈ W → p ∈ V → p ∈ W → e ∈ V → e ∈ W → f ∈ V → f ∈ W →
      ¬ SeparatedFive V W := by
    intro V W hxV hxW hpV hpW heV heW hfV hfW hsep'
    exact not_separatedFive_of_quad hxp hxe hxf hpe hpf hef
      hxV hxW hpV hpW heV heW hfV hfW hsep'
  have hsepXQ : ∀ {V W : Finset (Fin 10)},
      x ∈ V → x ∈ W → q ∈ V → q ∈ W → e ∈ V → e ∈ W → f ∈ V → f ∈ W →
      ¬ SeparatedFive V W := by
    intro V W hxV hxW hqV hqW heV heW hfV hfW hsep'
    exact not_separatedFive_of_quad hxq hxe hxf hqe hqf hef
      hxV hxW hqV hqW heV heW hfV hfW hsep'
  obtain ⟨s, t, hst, hS⟩ := Finset.card_eq_two.mp hADcard
  obtain ⟨u, v, huv, hT⟩ := Finset.card_eq_two.mp hCBcard
  have hsAD : s ∈ A ∩ D := by rw [hS]; exact Finset.mem_insert_self s {t}
  have htAD : t ∈ A ∩ D := by
    rw [hS]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self t)
  have huCB : u ∈ C ∩ B := by rw [hT]; exact Finset.mem_insert_self u {v}
  have hvCB : v ∈ C ∩ B := by
    rw [hT]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hsepYP : ∀ {V W : Finset (Fin 10)},
      p ∈ V → p ∈ W → r ∈ V → r ∈ W → C ∩ B ⊆ V → C ∩ B ⊆ W →
      ¬ SeparatedFive V W := by
    intro V W hpV hpW hrV hrW hTV hTW hsep'
    have hpu : p ≠ u := by
      intro hp
      subst u
      exact hpNotB (Finset.mem_inter.mp huCB).2
    have hpv : p ≠ v := by
      intro hp
      subst v
      exact hpNotB (Finset.mem_inter.mp hvCB).2
    have hru : r ≠ u := by
      intro hr
      subst u
      exact (Finset.mem_compl.mp hrR)
        (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp huCB).1))
    have hrv : r ≠ v := by
      intro hr
      subst v
      exact (Finset.mem_compl.mp hrR)
        (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hvCB).1))
    exact not_separatedFive_of_quad hpr hpu hpv hru hrv huv
      hpV hpW hrV hrW (hTV huCB) (hTW huCB) (hTV hvCB) (hTW hvCB) hsep'
  have hsepYQ : ∀ {V W : Finset (Fin 10)},
      q ∈ V → q ∈ W → r ∈ V → r ∈ W → A ∩ D ⊆ V → A ∩ D ⊆ W →
      ¬ SeparatedFive V W := by
    intro V W hqV hqW hrV hrW hSV hSW hsep'
    have hqs : q ≠ s := by
      intro hq
      subst s
      exact (Finset.mem_sdiff.mp hqQ).2
        (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hsAD).1))
    have hqt : q ≠ t := by
      intro hq
      subst t
      exact (Finset.mem_sdiff.mp hqQ).2
        (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp htAD).1))
    have hrs : r ≠ s := by
      intro hr
      subst s
      exact (Finset.mem_compl.mp hrR)
        (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hsAD).1))
    have hrt : r ≠ t := by
      intro hr
      subst t
      exact (Finset.mem_compl.mp hrR)
        (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp htAD).1))
    exact not_separatedFive_of_quad hqr hqs hqt hrs hrt hst
      hqV hqW hrV hrW (hSV hsAD) (hSW hsAD) (hSV htAD) (hSW htAD) hsep'
  rcases hVtype with hV | hV | hV | hV <;>
    rcases hWtype with hW | hW | hW | hW
  all_goals
    rcases hV with ⟨hxV, hpV, hqV, hrV, heV, hfV, haV, hbV⟩
    rcases hW with ⟨hxW, hpW, hqW, hrW, heW, hfW, haW, hbW⟩
  · exact (hsepXP hxV hxW hpV hpW heV heW hfV hfW hsep).elim
  · unfold AdjacentCoordinate coordinateSum
    simp [hxV, hpV, hxW, hpW]
    done
  · unfold AdjacentCoordinate coordinateSum
    simp [hxV, hpV, hxW, hpW]
    done
  · exact (hsepXP hxV (Finset.mem_compl.mpr hxW) hpV (Finset.mem_compl.mpr hpW)
      heV (Finset.mem_compl.mpr heW) hfV (Finset.mem_compl.mpr hfW) hsepC).elim
  · unfold AdjacentCoordinate coordinateSum
    simp [hxV, hpV, hxW, hpW]
    done
  · exact (hsepXQ hxV hxW hqV hqW heV heW hfV hfW hsep).elim
  · exact (hsepXQ hxV (Finset.mem_compl.mpr hxW) hqV (Finset.mem_compl.mpr hqW)
      heV (Finset.mem_compl.mpr heW) hfV (Finset.mem_compl.mpr hfW) hsepC).elim
  · unfold AdjacentCoordinate coordinateSum
    simp [hxV, hpV, hxW, hpW]
    done
  · unfold AdjacentCoordinate coordinateSum
    simp [hxV, hpV, hxW, hpW]
    done
  · have hTV : C ∩ B ⊆ V := subset_of_card_inter_eq hCBcard hbV
    have hTW : C ∩ B ⊆ Wᶜ := subset_compl_of_card_inter_zero hbW
    exact (hsepYP hpV (Finset.mem_compl.mpr hpW) hrV (Finset.mem_compl.mpr hrW)
      hTV hTW hsepC).elim
  · have hTV : C ∩ B ⊆ V := subset_of_card_inter_eq hCBcard hbV
    have hTW : C ∩ B ⊆ W := subset_of_card_inter_eq hCBcard hbW
    exact (hsepYP hpV hpW hrV hrW hTV hTW hsep).elim
  · unfold AdjacentCoordinate coordinateSum
    simp [hxV, hpV, hxW, hpW]
    done
  · have hSV : A ∩ D ⊆ V := subset_of_card_inter_eq hADcard haV
    have hSW : A ∩ D ⊆ Wᶜ := subset_compl_of_card_inter_zero haW
    exact (hsepYQ hqV (Finset.mem_compl.mpr hqW) hrV (Finset.mem_compl.mpr hrW)
      hSV hSW hsepC).elim
  · unfold AdjacentCoordinate coordinateSum
    simp [hxV, hpV, hxW, hpW]
    done
  · unfold AdjacentCoordinate coordinateSum
    simp [hxV, hpV, hxW, hpW]
    done
  · have hSV : A ∩ D ⊆ V := subset_of_card_inter_eq hADcard haV
    have hSW : A ∩ D ⊆ W := subset_of_card_inter_eq hADcard haW
    exact (hsepYQ hqV hqW hrV hrW hSV hSW hsep).elim

/-- **Two-profile no-triangle theorem.**  Three five-sets having split-two
intersections with both distinguished sets and both third profiles cannot be
pairwise two-or-three separated. -/
theorem not_three_separatedFive_of_two_thirdProfiles
    {A B C D E F V W Z : Finset (Fin 10)}
    (hgeom : TargetFourGeometry A B C D)
    (hE : ThirdProfile A B C D E) (hF : ThirdProfile A B C D F)
    (hEF : E ≠ F)
    (hVcard : V.card = 5) (hAV : (A ∩ V).card = 2)
    (hCV : (C ∩ V).card = 2) (hEV : (E ∩ V).card = 2)
    (hFV : (F ∩ V).card = 2)
    (hWcard : W.card = 5) (hAW : (A ∩ W).card = 2)
    (hCW : (C ∩ W).card = 2) (hEW : (E ∩ W).card = 2)
    (hFW : (F ∩ W).card = 2)
    (hZcard : Z.card = 5) (hAZ : (A ∩ Z).card = 2)
    (hCZ : (C ∩ Z).card = 2) (hEZ : (E ∩ Z).card = 2)
    (hFZ : (F ∩ Z).card = 2)
    (hVW : SeparatedFive V W) (hVZ : SeparatedFive V Z)
    (hWZ : SeparatedFive W Z) : False := by
  obtain ⟨x, p, q, r, e, f, hX, hP, hQ, hAform, hCform, hRform,
    hEform, hFform, hre, hrf, hef⟩ :=
    exists_twoProfile_coordinates hgeom hE hF hEF
  have hVtype := fifthProfile_type_of_coordinates hgeom hX hP hQ hAform hCform
    hRform hEform hFform hre hrf hef hVcard hAV hCV hEV hFV
  have hWtype := fifthProfile_type_of_coordinates hgeom hX hP hQ hAform hCform
    hRform hEform hFform hre hrf hef hWcard hAW hCW hEW hFW
  have hZtype := fifthProfile_type_of_coordinates hgeom hX hP hQ hAform hCform
    hRform hEform hFform hre hrf hef hZcard hAZ hCZ hEZ hFZ
  have hadjVW := adjacentCoordinate_of_separatedFive_of_type hgeom hX hP hQ
    hRform hef hVcard hWcard hVtype hWtype hVW
  have hadjVZ := adjacentCoordinate_of_separatedFive_of_type hgeom hX hP hQ
    hRform hef hVcard hZcard hVtype hZtype hVZ
  have hadjWZ := adjacentCoordinate_of_separatedFive_of_type hgeom hX hP hQ
    hRform hef hWcard hZcard hWtype hZtype hWZ
  unfold AdjacentCoordinate at hadjVW hadjVZ hadjWZ
  rcases hadjVW with hvw | hvw <;> rcases hadjVZ with hvz | hvz <;>
    rcases hadjWZ with hwz | hwz <;> omega
  done

universe u

/-- **At most two genuinely new five-set scalars in the two-profile branch.**

In the actual target-minimal-four configuration, let `E,G` be distinct
source-minimal four-sets with the common third scalar `lam3`.  Then three
source-minimal five-sets cannot carry pairwise distinct scalars, all different
from `0`, `lamC`, and `lam3`.  P151's complement descent supplies the three
complementary partners used in the separation argument.  This is a scalar-class
bound, not an exclusion of either remaining class. -/
theorem not_three_new_five_scalars_of_two_third_profiles
    {F : Type u} [Field F] {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C E G V W Z : Finset (Fin 10)} {mu lam3 lamV lamW lamZ : F}
    (hconfig : ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4)
    (hEmin : MinimalDetected α E) (hGmin : MinimalDetected α G)
    (hEcard : E.card = 4) (hGcard : G.card = 4) (hEG : E ≠ G)
    (hE : ∀ σ, partSum β E σ = lam3 * partSum α E σ)
    (hG : ∀ σ, partSum β G σ = lam3 * partSum α G σ)
    (hVmin : MinimalDetected α V) (hWmin : MinimalDetected α W)
    (hZmin : MinimalDetected α Z)
    (hVcard : V.card = 5) (hWcard : W.card = 5) (hZcard : Z.card = 5)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hW : ∀ σ, partSum β W σ = lamW * partSum α W σ)
    (hZ : ∀ σ, partSum β Z σ = lamZ * partSum α Z σ) :
    ∃ lamC : F, lamC ≠ 0 ∧ MinimalDetected α C ∧
      (∀ σ, partSum β C σ = lamC * partSum α C σ) ∧
      (lam3 ≠ 0 → lam3 ≠ lamC →
        lamV ≠ 0 → lamV ≠ lamC → lamV ≠ lam3 →
        lamW ≠ 0 → lamW ≠ lamC → lamW ≠ lam3 →
        lamZ ≠ 0 → lamZ ≠ lamC → lamZ ≠ lam3 →
        lamV ≠ lamW → lamV ≠ lamZ → lamW ≠ lamZ → False) := by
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
  refine ⟨lamC, hlamC, hCmin, hC, ?_⟩
  intro hlam30 hlam3C hlamV0 hlamVC hlamV3 hlamW0 hlamWC hlamW3
    hlamZ0 hlamZC hlamZ3 hVWne hVZne hWZne
  -- Replace the two profiles by the versions with the final scalar hypotheses.
  have hEprofile' : ThirdProfile A B C D E :=
    thirdProfile_of_scalar_ne hEmin hEcard hE hlam30 hlam3C
  have hGprofile' : ThirdProfile A B C D G :=
    thirdProfile_of_scalar_ne hGmin hGcard hG hlam30 hlam3C
  have hcompl : ∀ {U : Finset (Fin 10)} {lamU : F},
      MinimalDetected α U → U.card = 5 →
      (∀ σ, partSum β U σ = lamU * partSum α U σ) →
      lamU ≠ 0 → lamU ≠ lamC → lamU ≠ lam3 →
      MinimalDetected α Uᶜ ∧
        (∀ σ, partSum β Uᶜ σ = lamU * partSum α Uᶜ σ) := by
    intro U lamU hUmin hUcard hU hU0 hUC hU3
    apply minimalDetected_compl_of_no_minimal_four_scalar hP hK hUmin hUcard hU
    intro S hSmin hScard hS
    have heq : lamU = lam3 := scalar_eq_of_thirdClass_geometry hP hK
      hAmin hBmin hCmin hDmin hSmin hEmin hAcard hBcard hCcard hDcard
      hScard hEcard hAC hCB hAD hBA hDC hBD hA hB hC hD hS hE
      hU0 hUC hlam30 hlam3C
    exact hU3 heq
  obtain ⟨hWcmin, hWc⟩ := hcompl hWmin hWcard hW hlamW0 hlamWC hlamW3
  obtain ⟨hZcmin, hZc⟩ := hcompl hZmin hZcard hZ hlamZ0 hlamZC hlamZ3
  have splitTwo_of_ne : ∀ {S U : Finset (Fin 10)} {lamS lamU : F},
      MinimalDetected α S → MinimalDetected α U → S.card = 4 → U.card = 5 →
      (∀ σ, partSum β S σ = lamS * partSum α S σ) →
      (∀ σ, partSum β U σ = lamU * partSum α U σ) →
      lamS ≠ lamU → (S ∩ U).card = 2 := by
    intro S U lamS lamU hSmin hUmin hScard hUcard hS hU hSne
    by_contra hne
    have heq := scalar_eq_of_card_inter_ne_two hP hSmin hUmin
      hScard hUcard hne hS hU
    exact hSne heq
  have hAV : (A ∩ V).card = 2 :=
    splitTwo_of_ne hAmin hVmin hAcard hVcard hA hV (Ne.symm hlamV0)
  have hCV : (C ∩ V).card = 2 :=
    splitTwo_of_ne hCmin hVmin hCcard hVcard hC hV (Ne.symm hlamVC)
  have hEV : (E ∩ V).card = 2 :=
    splitTwo_of_ne hEmin hVmin hEcard hVcard hE hV (Ne.symm hlamV3)
  have hGV : (G ∩ V).card = 2 :=
    splitTwo_of_ne hGmin hVmin hGcard hVcard hG hV (Ne.symm hlamV3)
  have hAW : (A ∩ W).card = 2 :=
    splitTwo_of_ne hAmin hWmin hAcard hWcard hA hW (Ne.symm hlamW0)
  have hCW : (C ∩ W).card = 2 :=
    splitTwo_of_ne hCmin hWmin hCcard hWcard hC hW (Ne.symm hlamWC)
  have hEW : (E ∩ W).card = 2 :=
    splitTwo_of_ne hEmin hWmin hEcard hWcard hE hW (Ne.symm hlamW3)
  have hGW : (G ∩ W).card = 2 :=
    splitTwo_of_ne hGmin hWmin hGcard hWcard hG hW (Ne.symm hlamW3)
  have hAZ : (A ∩ Z).card = 2 :=
    splitTwo_of_ne hAmin hZmin hAcard hZcard hA hZ (Ne.symm hlamZ0)
  have hCZ : (C ∩ Z).card = 2 :=
    splitTwo_of_ne hCmin hZmin hCcard hZcard hC hZ (Ne.symm hlamZC)
  have hEZ : (E ∩ Z).card = 2 :=
    splitTwo_of_ne hEmin hZmin hEcard hZcard hE hZ (Ne.symm hlamZ3)
  have hGZ : (G ∩ Z).card = 2 :=
    splitTwo_of_ne hGmin hZmin hGcard hZcard hG hZ (Ne.symm hlamZ3)
  have hVWsep := separatedFive_of_complement_scalar_separation hP hK
    hVmin hWmin hWcmin hVcard hWcard hV hW hWc hVWne
  have hVZsep := separatedFive_of_complement_scalar_separation hP hK
    hVmin hZmin hZcmin hVcard hZcard hV hZ hZc hVZne
  have hWZsep := separatedFive_of_complement_scalar_separation hP hK
    hWmin hZmin hZcmin hWcard hZcard hW hZ hZc hWZne
  exact not_three_separatedFive_of_two_thirdProfiles hgeom hEprofile' hGprofile'
    hEG hVcard hAV hCV hEV hGV hWcard hAW hCW hEW hGW
    hZcard hAZ hCZ hEZ hGZ hVWsep hVZsep hWZsep

/-- Incidence conditions for a genuinely new complementary five-set candidate
in the one-profile branch.  The five-set `W` is the explicit P151 complement
partner of the unique displayed third profile. -/
def CanonicalOneProfileCandidate (V : Finset (Fin 10)) : Prop :=
  let E : Finset (Fin 10) := {3, 6, 7, 8}
  let W : Finset (Fin 10) := {1, 2, 4, 5, 9}
  V.card = 5 ∧ Vᶜ.card = 5 ∧
    (Zpd.PaperM2.TargetFourStratum.canonicalA ∩ V).card = 2 ∧
    (Zpd.PaperM2.TargetFourStratum.canonicalC ∩ V).card = 2 ∧
    (E ∩ V).card = 2 ∧
    (Zpd.PaperM2.TargetFourStratum.canonicalA ∩ Vᶜ).card = 2 ∧
    (Zpd.PaperM2.TargetFourStratum.canonicalC ∩ Vᶜ).card = 2 ∧
    (E ∩ Vᶜ).card = 2 ∧
    SeparatedFive V Zpd.PaperM2.TargetFourStratum.canonicalB ∧
    SeparatedFive Vᶜ Zpd.PaperM2.TargetFourStratum.canonicalB ∧
    SeparatedFive V Zpd.PaperM2.TargetFourStratum.canonicalD ∧
    SeparatedFive Vᶜ Zpd.PaperM2.TargetFourStratum.canonicalD ∧
    SeparatedFive V W ∧ SeparatedFive Vᶜ W

attribute [-instance] Classical.propDecidable

/-- Kernel evaluation of the explicit one-profile candidate predicate. -/
instance decidableCanonicalOneProfileCandidate (V : Finset (Fin 10)) :
    Decidable (CanonicalOneProfileCandidate V) := by
  unfold CanonicalOneProfileCandidate SeparatedFive
  infer_instance

/-- **Sharp one-profile incidence obstruction.**  Three explicit candidates
satisfy all the displayed one-profile and complement-partner conditions and
are pairwise two-or-three separated.  Consequently the two-profile bound of
at most two new scalar classes cannot be extended to one existing third
profile by these incidence conditions alone.  This is a label-level model, not
a coefficient model or a global counterexample. -/
theorem canonical_one_profile_three_candidate_obstruction :
    let V : Finset (Fin 10) := {1, 3, 4, 5, 7}
    let W : Finset (Fin 10) := {1, 2, 4, 6, 7}
    let Z : Finset (Fin 10) := {2, 3, 4, 5, 8}
    TargetFourGeometry
      Zpd.PaperM2.TargetFourStratum.canonicalA
      Zpd.PaperM2.TargetFourStratum.canonicalB
      Zpd.PaperM2.TargetFourStratum.canonicalC
      Zpd.PaperM2.TargetFourStratum.canonicalD ∧
    ThirdProfile
      Zpd.PaperM2.TargetFourStratum.canonicalA
      Zpd.PaperM2.TargetFourStratum.canonicalB
      Zpd.PaperM2.TargetFourStratum.canonicalC
      Zpd.PaperM2.TargetFourStratum.canonicalD {3, 6, 7, 8} ∧
    CanonicalOneProfileCandidate V ∧ CanonicalOneProfileCandidate W ∧
    CanonicalOneProfileCandidate Z ∧
    SeparatedFive V W ∧ SeparatedFive V Z ∧ SeparatedFive W Z := by
  have hbase := Zpd.PaperM2.TargetFourComplementDescent.canonical_two_profile_fifth_incidence_obstruction
  dsimp only at hbase
  refine ⟨hbase.1, hbase.2.1, ?_⟩
  exact of_decide_eq_true rfl

attribute [instance] Classical.propDecidable

end Zpd.PaperM2.TwoProfileFiveScalar
