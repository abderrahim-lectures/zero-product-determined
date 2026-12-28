import Research.Zpd.PaperNullstellensatzM2CycleDistance

/-!
# Strict transposition-distance bounds for cycle-lens products

The joining argument in Theorem 4.5 uses products of three kinds of block:
the identity, a full cycle, or the cycle obtained by fixing one moved point.
This file proves the permutation part of that argument without assuming any
matrix tuple.  Every non-full block strictly lowers the distance to the
identity, and every nonidentity block strictly lowers the distance to the
product of all full cycles.  The bounds are exact consequences of P134's
minimal-transposition rank formula.
-/

open scoped BigOperators
open Equiv
open Classical

namespace Zpd.PaperM2.JoinDistance

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `ShortenedCycle c g` says that `g` is obtained from `c` by composing with
`swap x (c x)` at a moved point which is not in a two-cycle.  Thus `g` fixes
`x` and retains the remaining `(n-1)`-cycle of an `n`-cycle `c`. -/
def ShortenedCycle (c g : Perm α) : Prop :=
  ∃ x : α, c x ≠ x ∧ c (c x) ≠ x ∧ g = swap x (c x) * c

/-- The three block choices occurring in the source's strict-lens products:
no cycle, the full cycle, or its one-point shortening. -/
def CycleLensChoice (c g : Perm α) : Prop :=
  g = 1 ∨ g = c ∨ ShortenedCycle c g

/-- All four cross-support disjointness conditions between two aligned pairs
of permutations.  They make the aligned product and product-inverse formulas
valid even though multiplication of permutations is noncommutative. -/
def BlockDisjoint (p q : Perm α × Perm α) : Prop :=
  Perm.Disjoint p.1 q.1 ∧ Perm.Disjoint p.1 q.2 ∧
    Perm.Disjoint p.2 q.1 ∧ Perm.Disjoint p.2 q.2

omit [Fintype α] in
/-- A shortened cycle is again a cycle. -/
theorem isCycle_of_shortenedCycle {c g : Perm α} (hc : c.IsCycle)
    (h : ShortenedCycle c g) : g.IsCycle := by
  obtain ⟨x, hx, hxx, rfl⟩ := h
  exact hc.swap_mul hx hxx

/-- Shortening removes only the selected point from the support. -/
theorem support_shortenedCycle {c g : Perm α} (h : ShortenedCycle c g) :
    g.supportFinset ⊆ c.supportFinset := by
  obtain ⟨x, _hx, hxx, rfl⟩ := h
  rw [Perm.supportFinset_swap_mul_eq c x hxx]
  exact Finset.sdiff_subset

/-- The exact transposition rank drops by one after one-point shortening. -/
theorem transpositionRank_shortenedCycle {c g : Perm α} (hc : c.IsCycle)
    (h : ShortenedCycle c g) :
    transpositionRank g + 1 = transpositionRank c := by
  have hg : g.IsCycle := isCycle_of_shortenedCycle hc h
  have hrankC := transpositionRank_of_isCycle hc
  have hrankG := transpositionRank_of_isCycle hg
  obtain ⟨x, hx, hxx, rfl⟩ := h
  have hcard : (swap x (c x) * c).supportFinset.card + 1 =
      c.supportFinset.card := by
    rw [← Finset.insert_erase (Perm.mem_supportFinset_iff.mpr hx),
      Perm.supportFinset_swap_mul_eq c x hxx,
      Finset.card_insert_of_notMem (Finset.notMem_erase x _),
      Finset.sdiff_singleton_eq_erase]
  have harith : transpositionRank (swap x (c x) * c) + 1 =
      transpositionRank c := by omega
  exact harith

/-- Multiplying a full cycle by the inverse of its shortening leaves exactly
one transposition, so the relative rank is one. -/
theorem transpositionRank_mul_inv_shortenedCycle {c g : Perm α}
    (h : ShortenedCycle c g) : transpositionRank (c * g⁻¹) = 1 := by
  obtain ⟨x, hx, _hxx, rfl⟩ := h
  have hrelative : c * (swap x (c x) * c)⁻¹ = swap x (c x) := by
    calc
      c * (swap x (c x) * c)⁻¹ = (swap x (c x))⁻¹ := by group
      _ = swap x (c x) := Equiv.swap_inv _ _
  rw [hrelative]
  have hrank := transpositionRank_of_isCycle (Perm.isCycle_swap hx.symm)
  rw [Perm.card_supportFinset_swap hx.symm] at hrank
  have harith : transpositionRank (swap x (c x)) = 1 := by omega
  exact harith

/-- Every cycle-lens choice has support contained in the full cycle. -/
theorem support_cycleLensChoice {c g : Perm α} (h : CycleLensChoice c g) :
    g.supportFinset ⊆ c.supportFinset := by
  rcases h with rfl | rfl | hshort
  · simp only [Perm.supportFinset_one]
    exact Finset.empty_subset _
  · exact Finset.Subset.refl _
  · exact support_shortenedCycle hshort

/-- Every cycle has positive exact transposition rank. -/
theorem one_le_transpositionRank_of_isCycle {c : Perm α} (hc : c.IsCycle) :
    1 ≤ transpositionRank c := by
  have hrank := transpositionRank_of_isCycle hc
  have hcard := hc.two_le_card_supportFinset
  have harith : 1 ≤ transpositionRank c := by omega
  exact harith

/-- A cycle admitting a one-point shortening has rank at least two. -/
theorem two_le_transpositionRank_of_isCycle_of_shortenedCycle {c g : Perm α}
    (hc : c.IsCycle) (hshort : ShortenedCycle c g) :
    2 ≤ transpositionRank c := by
  have hg : g.IsCycle := isCycle_of_shortenedCycle hc hshort
  have hrankG := one_le_transpositionRank_of_isCycle hg
  have hdrop := transpositionRank_shortenedCycle hc hshort
  have harith : 2 ≤ transpositionRank c := by omega
  exact harith

/-- Every non-full lens choice is strictly closer to the identity than the
full cycle. -/
theorem transpositionRank_lt_of_cycleLensChoice_ne {c g : Perm α}
    (hc : c.IsCycle) (hchoice : CycleLensChoice c g) (hne : g ≠ c) :
    transpositionRank g < transpositionRank c := by
  have hone := one_le_transpositionRank_of_isCycle hc
  rcases hchoice with rfl | rfl | hshort
  · have hzero : transpositionRank (1 : Perm α) = 0 :=
      transpositionRank_eq_zero_iff 1 |>.mpr rfl
    have hfinal : transpositionRank (1 : Perm α) < transpositionRank c := by omega
    exact hfinal
  · exact (hne rfl).elim
  · have hdrop := transpositionRank_shortenedCycle hc hshort
    have hfinal : transpositionRank g < transpositionRank c := by omega
    exact hfinal

/-- Non-strict form of the distance bound to the identity. -/
theorem transpositionRank_le_of_cycleLensChoice {c g : Perm α}
    (hc : c.IsCycle) (hchoice : CycleLensChoice c g) :
    transpositionRank g ≤ transpositionRank c := by
  by_cases hne : g = c
  · rw [hne]
  · exact Nat.le_of_lt (transpositionRank_lt_of_cycleLensChoice_ne hc hchoice hne)

/-- Every nonidentity lens choice is strictly closer to the full cycle than
the other endpoint is. -/
theorem transpositionRank_mul_inv_lt_of_cycleLensChoice_ne_one {c g : Perm α}
    (hc : c.IsCycle) (hchoice : CycleLensChoice c g) (hne : g ≠ 1) :
    transpositionRank (c * g⁻¹) < transpositionRank c := by
  have hone := one_le_transpositionRank_of_isCycle hc
  rcases hchoice with hg | hg | hshort
  · subst g
    exact (hne rfl).elim
  · subst g
    have hrelative : c * c⁻¹ = (1 : Perm α) := mul_inv_cancel c
    rw [hrelative]
    have hzero : transpositionRank (1 : Perm α) = 0 :=
      transpositionRank_eq_zero_iff 1 |>.mpr rfl
    have hfinal : transpositionRank (1 : Perm α) < transpositionRank c := by omega
    exact hfinal
  · have htwo := two_le_transpositionRank_of_isCycle_of_shortenedCycle hc hshort
    rw [transpositionRank_mul_inv_shortenedCycle hshort]
    have hfinal : 1 < transpositionRank c := by omega
    exact hfinal

/-- Non-strict form of the relative distance bound to the full cycle. -/
theorem transpositionRank_mul_inv_le_of_cycleLensChoice {c g : Perm α}
    (hc : c.IsCycle) (hchoice : CycleLensChoice c g) :
    transpositionRank (c * g⁻¹) ≤ transpositionRank c := by
  by_cases hne : g = 1
  · subst g
    have hrelative : c * (1 : Perm α)⁻¹ = c := by group
    rw [hrelative]
  · exact Nat.le_of_lt (transpositionRank_mul_inv_lt_of_cycleLensChoice_ne_one
      hc hchoice hne)

/-- Base-cycle disjointness and support containment imply every aligned
cross-disjointness condition. -/
theorem blockDisjoint_of_disjoint_fst {p q : Perm α × Perm α}
    (h : Perm.Disjoint p.1 q.1)
    (hp : p.2.supportFinset ⊆ p.1.supportFinset)
    (hq : q.2.supportFinset ⊆ q.1.supportFinset) : BlockDisjoint p q := by
  refine ⟨h, ?_, ?_, ?_⟩
  · exact h.mono_supportFinset (Finset.Subset.refl _) hq
  · exact h.symm.mono_supportFinset (Finset.Subset.refl _) hp |>.symm
  · exact h.mono_supportFinset hp hq

/-- The support of `c * g⁻¹` is contained in that of `c` whenever the support
of `g` is. -/
theorem support_mul_inv_subset {c g : Perm α}
    (h : g.supportFinset ⊆ c.supportFinset) :
    (c * g⁻¹).supportFinset ⊆ c.supportFinset := by
  intro x hx
  have hxunion := Perm.supportFinset_mul_subset c g⁻¹ hx
  rw [Perm.supportFinset_inv] at hxunion
  rcases Finset.mem_union.mp hxunion with hxc | hxg
  · exact hxc
  · exact h hxg

/-- Support containment transports pairwise disjointness from the first to the
second components of an aligned list. -/
theorem pairwise_disjoint_snd_of_support {L : List (Perm α × Perm α)}
    (hsupport : ∀ p ∈ L, p.2.supportFinset ⊆ p.1.supportFinset)
    (hdisjoint : L.Pairwise fun p q => Perm.Disjoint p.1 q.1) :
    (L.map Prod.snd).Pairwise Perm.Disjoint := by
  apply List.pairwise_map.mpr
  induction L with
  | nil => exact List.Pairwise.nil
  | cons p K ih =>
      have hp := List.pairwise_cons.mp hdisjoint
      apply List.pairwise_cons.mpr
      refine ⟨?_, ?_⟩
      · intro q hq
        exact (hp.1 q hq).mono_supportFinset
          (hsupport p List.mem_cons_self)
          (hsupport q (List.mem_cons_of_mem p hq))
      · exact ih (fun r hr => hsupport r (List.mem_cons_of_mem p hr)) hp.2

/-- The same support transport gives every aligned cross-disjointness
condition, not only disjointness of the second components. -/
theorem pairwise_blockDisjoint_of_support {L : List (Perm α × Perm α)}
    (hsupport : ∀ p ∈ L, p.2.supportFinset ⊆ p.1.supportFinset)
    (hdisjoint : L.Pairwise fun p q => Perm.Disjoint p.1 q.1) :
    L.Pairwise BlockDisjoint := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons p K ih =>
      have hp := List.pairwise_cons.mp hdisjoint
      apply List.pairwise_cons.mpr
      refine ⟨?_, ?_⟩
      · intro q hq
        exact blockDisjoint_of_disjoint_fst (hp.1 q hq)
          (hsupport p List.mem_cons_self)
          (hsupport q (List.mem_cons_of_mem p hq))
      · exact ih (fun r hr => hsupport r (List.mem_cons_of_mem p hr)) hp.2

/-- Relative block permutations remain pairwise disjoint because each is
supported in its original full cycle. -/
theorem pairwise_disjoint_relative_of_support {L : List (Perm α × Perm α)}
    (hsupport : ∀ p ∈ L, p.2.supportFinset ⊆ p.1.supportFinset)
    (hdisjoint : L.Pairwise fun p q => Perm.Disjoint p.1 q.1) :
    (L.map fun p => p.1 * p.2⁻¹).Pairwise Perm.Disjoint := by
  apply List.pairwise_map.mpr
  induction L with
  | nil => exact List.Pairwise.nil
  | cons p K ih =>
      have hp := List.pairwise_cons.mp hdisjoint
      apply List.pairwise_cons.mpr
      refine ⟨?_, ?_⟩
      · intro q hq
        exact (hp.1 q hq).mono_supportFinset
          (support_mul_inv_subset (hsupport p List.mem_cons_self))
          (support_mul_inv_subset (hsupport q (List.mem_cons_of_mem p hq)))
      · exact ih (fun r hr => hsupport r (List.mem_cons_of_mem p hr)) hp.2

/-- Rank is additive over every list of pairwise disjoint permutations. -/
theorem transpositionRank_listProd_eq_sum (L : List (Perm α))
    (hdisjoint : L.Pairwise Perm.Disjoint) :
    transpositionRank L.prod = (L.map transpositionRank).sum := by
  induction L with
  | nil =>
      have hzero : transpositionRank (1 : Perm α) = 0 :=
        transpositionRank_eq_zero_iff 1 |>.mpr rfl
      exact hzero
  | cons f K ih =>
      have hpair := List.pairwise_cons.mp hdisjoint
      have htail : K.Pairwise Perm.Disjoint := hpair.2
      have hdisjointProd : Perm.Disjoint f K.prod :=
        Perm.disjoint_prod_right K hpair.1
      rw [List.prod_cons, transpositionRank_mul_of_disjoint hdisjointProd,
        List.map_cons, List.sum_cons, ih htail]

omit [Fintype α] [DecidableEq α] in
/-- Aligned products satisfy the expected blockwise product-inverse formula
when all cross-block pairs are disjoint. -/
theorem prod_map_fst_mul_prod_map_snd_inv {L : List (Perm α × Perm α)}
    (hdisjoint : L.Pairwise BlockDisjoint) :
    (L.map Prod.fst).prod * ((L.map Prod.snd).prod)⁻¹ =
      (L.map fun p => p.1 * p.2⁻¹).prod := by
  induction L with
  | nil =>
      change (1 : Perm α) * (1 : Perm α)⁻¹ = 1
      group
  | cons p K ih =>
      rcases p with ⟨c, g⟩
      have hpair := List.pairwise_cons.mp hdisjoint
      have htail : K.Pairwise BlockDisjoint := hpair.2
      have hgC : Perm.Disjoint g (K.map Prod.fst).prod := by
        apply Perm.disjoint_prod_right
        intro u hu
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
        exact (hpair.1 q hq).2.2.1
      have hgG : Perm.Disjoint g (K.map Prod.snd).prod := by
        apply Perm.disjoint_prod_right
        intro u hu
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
        exact (hpair.1 q hq).2.2.2
      have hcomm : Commute g⁻¹
          ((K.map Prod.fst).prod * ((K.map Prod.snd).prod)⁻¹) :=
        (hgC.inv_left.commute).mul_right (hgG.inv_left.inv_right.commute)
      have hcommRelative : Commute g⁻¹ (K.map fun p => p.1 * p.2⁻¹).prod := by
        rw [← ih htail]
        exact hcomm
      simp only [List.map_cons, List.prod_cons]
      calc
        (c * (K.map Prod.fst).prod) *
            (g * (K.map Prod.snd).prod)⁻¹ =
            c * ((K.map Prod.fst).prod * ((K.map Prod.snd).prod)⁻¹) * g⁻¹ := by
              group
        _ = c * (K.map fun p => p.1 * p.2⁻¹).prod * g⁻¹ := by rw [ih htail]
        _ = c * g⁻¹ * (K.map fun p => p.1 * p.2⁻¹).prod := by
              rw [mul_assoc, ← hcommRelative.eq, ← mul_assoc]
        _ = (c * g⁻¹) * (K.map fun p => p.1 * p.2⁻¹).prod := by group

/-- **Global strict lens bound to the identity.**  If one block of a disjoint
cycle-lens product is not full, the whole product has strictly smaller exact
transposition rank than the product of all full cycles. -/
theorem transpositionRank_prod_snd_lt_of_exists_ne {L : List (Perm α × Perm α)}
    (hcycle : ∀ p ∈ L, p.1.IsCycle)
    (hchoice : ∀ p ∈ L, CycleLensChoice p.1 p.2)
    (hdisjoint : L.Pairwise fun p q => Perm.Disjoint p.1 q.1)
    (hexists : ∃ p ∈ L, p.2 ≠ p.1) :
    transpositionRank (L.map Prod.snd).prod <
      transpositionRank (L.map Prod.fst).prod := by
  have hfst : (L.map Prod.fst).Pairwise Perm.Disjoint :=
    List.pairwise_map.mpr hdisjoint
  have hsupport : ∀ p ∈ L, p.2.supportFinset ⊆ p.1.supportFinset := by
    intro p hp
    exact support_cycleLensChoice (hchoice p hp)
  have hsnd : (L.map Prod.snd).Pairwise Perm.Disjoint :=
    pairwise_disjoint_snd_of_support hsupport hdisjoint
  have hrankFst := transpositionRank_listProd_eq_sum _ hfst
  have hrankSnd := transpositionRank_listProd_eq_sum _ hsnd
  simp only [List.map_map, Function.comp_def] at hrankFst hrankSnd
  have hle : ∀ p ∈ L, transpositionRank p.2 ≤ transpositionRank p.1 := by
    intro p hp
    exact transpositionRank_le_of_cycleLensChoice
      (hcycle p hp) (hchoice p hp)
  have hlt : ∃ p ∈ L, transpositionRank p.2 < transpositionRank p.1 := by
    obtain ⟨p, hp, hne⟩ := hexists
    exact ⟨p, hp, transpositionRank_lt_of_cycleLensChoice_ne
      (hcycle p hp) (hchoice p hp) hne⟩
  have hsum := List.sum_lt_sum
    (fun p : Perm α × Perm α => transpositionRank p.2)
    (fun p : Perm α × Perm α => transpositionRank p.1) hle hlt
  rw [hrankFst, hrankSnd]
  exact hsum

/-- **Global strict lens bound to the full-cycle endpoint.**  If one block is
nonidentity, the relative permutation between the two products has strictly
smaller exact transposition rank than the full-cycle product. -/
theorem transpositionRank_prod_relative_lt_of_exists_ne_one
    {L : List (Perm α × Perm α)}
    (hcycle : ∀ p ∈ L, p.1.IsCycle)
    (hchoice : ∀ p ∈ L, CycleLensChoice p.1 p.2)
    (hdisjoint : L.Pairwise fun p q => Perm.Disjoint p.1 q.1)
    (hexists : ∃ p ∈ L, p.2 ≠ 1) :
    transpositionRank
        ((L.map Prod.fst).prod * ((L.map Prod.snd).prod)⁻¹) <
      transpositionRank (L.map Prod.fst).prod := by
  have hsupport : ∀ p ∈ L, p.2.supportFinset ⊆ p.1.supportFinset := by
    intro p hp
    exact support_cycleLensChoice (hchoice p hp)
  have hblock : L.Pairwise BlockDisjoint :=
    pairwise_blockDisjoint_of_support hsupport hdisjoint
  have hrelative : (L.map fun p => p.1 * p.2⁻¹).Pairwise Perm.Disjoint :=
    pairwise_disjoint_relative_of_support hsupport hdisjoint
  have hprod := prod_map_fst_mul_prod_map_snd_inv hblock
  have hrankFst := transpositionRank_listProd_eq_sum _
    (List.pairwise_map.mpr hdisjoint)
  have hrankRelative := transpositionRank_listProd_eq_sum _ hrelative
  simp only [List.map_map, Function.comp_def] at hrankFst hrankRelative
  have hle : ∀ p ∈ L,
      transpositionRank (p.1 * p.2⁻¹) ≤ transpositionRank p.1 := by
    intro p hp
    exact transpositionRank_mul_inv_le_of_cycleLensChoice
      (hcycle p hp) (hchoice p hp)
  have hlt : ∃ p ∈ L,
      transpositionRank (p.1 * p.2⁻¹) < transpositionRank p.1 := by
    obtain ⟨p, hp, hne⟩ := hexists
    exact ⟨p, hp, transpositionRank_mul_inv_lt_of_cycleLensChoice_ne_one
      (hcycle p hp) (hchoice p hp) hne⟩
  have hsum := List.sum_lt_sum
    (fun p : Perm α × Perm α => transpositionRank (p.1 * p.2⁻¹))
    (fun p : Perm α × Perm α => transpositionRank p.1) hle hlt
  rw [hprod, hrankFst, hrankRelative]
  exact hsum

end

end Zpd.PaperM2.JoinDistance
