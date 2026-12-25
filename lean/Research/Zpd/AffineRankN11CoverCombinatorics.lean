import Research.Zpd.AffineRankN11Corners

/-!
# Structural combinatorics for the N₁₁ no-cover proposition

This module formalizes the non-enumerative steps in the proof of
`prop:no-cover` in `papers/zpd-affine-rank-n11.tex`.  In particular, it
normalizes four corners over `F₂`, proves linearity of `Kills`, and derives
the kill-count inequality `651 ≤ κ(a)+κ(b)+κ(c)+κ(d)` from a cover.  The
exact cardinality of the set of two-planes is an explicit hypothesis; no
finite computation is hidden in this file.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

namespace ZpdAffineRank
namespace N11

noncomputable section

/-! ## Corner normalization over `F₂` -/

/-- In an `F₂`-vector space, `a+b = c+d` when all four sum to zero. -/
lemma eq_add_of_four_sum_eq_zero_f2 {V : Type*} [AddCommGroup V] [Module F2 V]
    {a b c d : V} (h : a + b + c + d = 0) : a + b = c + d :=
  eq_add_of_add_add_eq_zero h

/-- Cancellation of a repeated summand in an `F₂`-vector space. -/
lemma add_add_self_cancel_left_f2 {V : Type*} [AddCommGroup V] [Module F2 V]
    (a u : V) : a + (a + u) = u := by
  calc
    a + (a + u) = (a + a) + u := by abel
    _ = u := by rw [add_self_eq_zero_of_f2 a, zero_add]

/-- The sum of two translates cancels the common translate over `F₂`. -/
lemma add_translate_add_translate_f2 {V : Type*} [AddCommGroup V] [Module F2 V]
    (a u v : V) : (a + u) + (a + v) = u + v := by
  calc
    (a + u) + (a + v) = (a + a) + (u + v) := by abel
    _ = u + v := by rw [add_self_eq_zero_of_f2 a, zero_add]

/-- Expanding the three translated corners leaves one copy of the base. -/
lemma expand_three_translates_f2 {V : Type*} [AddCommGroup V] [Module F2 V]
    (a u v : V) : a + (a + u) + (a + v) = a + u + v := by
  calc
    a + (a + u) + (a + v) = (a + a) + a + u + v := by abel
    _ = a + u + v := by rw [add_self_eq_zero_of_f2 a, zero_add]

/-- The four normalized corners sum to zero in every `F₂`-vector space. -/
lemma normalized_four_sum_f2 {V : Type*} [AddCommGroup V] [Module F2 V]
    (a u v : V) : a + (a + u) + (a + v) + (a + u + v) = 0 := by
  calc
    a + (a + u) + (a + v) + (a + u + v) =
        (a + a) + (a + a) + (u + u) + (v + v) := by abel
    _ = 0 := by
      simp only [add_self_eq_zero_of_f2]

/-- `AffinePlaneCorners` for normalized corners is exactly the assertion that
the base, the two directions, their sum, and all four corners are nonzero.
This is the algebraic normalization used before the pair test in
`prop:no-cover` (paper Section 4, equations (4.2) and the proof of
`prop:no-cover`). -/
lemma affinePlaneCorners_normalized_iff
    (a u v : Module.Dual F2 (KNf F2)) :
    AffinePlaneCorners a (a + u) (a + v) (a + u + v) ↔
      a ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧
        a + u ≠ 0 ∧ a + v ≠ 0 ∧ a + u + v ≠ 0 := by
  constructor
  · rintro ⟨hsum, ha, hau, hav, hauv, hab, hac, hbc⟩
    have hu : u ≠ 0 := by
      rwa [add_add_self_cancel_left_f2 a u] at hab
    have hv : v ≠ 0 := by
      rwa [add_add_self_cancel_left_f2 a v] at hac
    have huv : u + v ≠ 0 := by
      rwa [add_translate_add_translate_f2 a u v] at hbc
    exact ⟨ha, hu, hv, huv, hau, hav, hauv⟩
  · rintro ⟨ha, hu, hv, huv, hau, hav, hauv⟩
    refine ⟨normalized_four_sum_f2 a u v, ha, hau, hav, hauv, ?_, ?_, ?_⟩
    · rwa [add_add_self_cancel_left_f2 a u]
    · rwa [add_add_self_cancel_left_f2 a v]
    · rwa [add_translate_add_translate_f2 a u v]

/-- Every admissible four-corner tuple can be written as
`a, a+u, a+v, a+u+v`, with `u=a+b` and `v=a+c`. -/
lemma exists_normalized_of_affinePlaneCorners
    {a b c d : Module.Dual F2 (KNf F2)} (h : AffinePlaneCorners a b c d) :
    ∃ u v : Module.Dual F2 (KNf F2), b = a + u ∧ c = a + v ∧ d = a + u + v ∧
      AffinePlaneCorners a (a + u) (a + v) (a + u + v) := by
  rcases h with ⟨hsum, ha, hb, hc, hd, hab, hac, hbc⟩
  have hb' : b = a + (a + b) := (add_add_self_cancel_left_f2 a b).symm
  have hc' : c = a + (a + c) := (add_add_self_cancel_left_f2 a c).symm
  have hd0 : d = a + (b + c) := by
    apply eq_add_of_add_add_eq_zero (a := d) (b := a) (c := b + c)
    calc
      d + a + (b + c) = a + b + c + d := by abel
      _ = 0 := hsum
  have hd' : d = a + (a + b) + (a + c) := by
    calc
      d = a + (b + c) := hd0
      _ = a + b + c := by abel
      _ = a + (a + b) + (a + c) := (expand_three_translates_f2 a b c).symm
  refine ⟨a + b, a + c, hb', hc', hd', ?_⟩
  apply (affinePlaneCorners_normalized_iff a (a + b) (a + c)).mpr
  refine ⟨ha, hab, hac, ?_, ?_, ?_, ?_⟩
  · rwa [add_translate_add_translate_f2 a b c]
  · rwa [add_add_self_cancel_left_f2 a b]
  · rwa [add_add_self_cancel_left_f2 a c]
  · rwa [hd'.symm]

/-! ## Linearity of the kill predicate -/

/-- The zero functional kills every column plane.  This is why the zero
corner must be excluded in `AffinePlaneCorners`. -/
lemma kills_zero (V : Submodule F2 (Fin 6 → F2)) :
    Kills (0 : Module.Dual F2 (KNf F2)) V := by
  intro A hA
  simp only [LinearMap.zero_apply]

/-- Functionals killing a fixed column plane are closed under addition. -/
lemma kills_add {α β : Module.Dual F2 (KNf F2)}
    {V : Submodule F2 (Fin 6 → F2)}
    (hα : Kills α V) (hβ : Kills β V) : Kills (α + β) V := by
  intro A hA
  rw [LinearMap.add_apply, hα A hA, hβ A hA, add_zero]

/-- Over `F₂`, the left summand inherits the kill property from the sum and
the right summand. -/
lemma kills_left_of_kills_add_of_kills_right {α β : Module.Dual F2 (KNf F2)}
    {V : Submodule F2 (Fin 6 → F2)}
    (hadd : Kills (α + β) V) (hβ : Kills β V) : Kills α V := by
  have h := kills_add hadd hβ
  have heq : (α + β) + β = α := by
    calc
      (α + β) + β = α + (β + β) := by abel
      _ = α := by rw [add_self_eq_zero_of_f2 β, add_zero]
  rwa [heq] at h

/-- Over `F₂`, the right summand inherits the kill property from the sum and
the left summand. -/
lemma kills_right_of_kills_add_of_kills_left {α β : Module.Dual F2 (KNf F2)}
    {V : Submodule F2 (Fin 6 → F2)}
    (hadd : Kills (α + β) V) (hα : Kills α V) : Kills β V := by
  have h := kills_add hadd hα
  have heq : (α + β) + α = β := by
    calc
      (α + β) + α = β + (α + α) := by abel
      _ = β := by rw [add_self_eq_zero_of_f2 α, add_zero]
  rwa [heq] at h

/-- Adding a functional that already kills `V` does not change whether the
other summand kills `V`. -/
lemma kills_add_iff_left {α β : Module.Dual F2 (KNf F2)}
    {V : Submodule F2 (Fin 6 → F2)} (hβ : Kills β V) :
    Kills (α + β) V ↔ Kills α V := by
  constructor
  · intro h
    exact kills_left_of_kills_add_of_kills_right h hβ
  · intro h
    exact kills_add h hβ

/-- Adding a functional that already kills `V` does not change whether the
other summand kills `V` (right-summand form). -/
lemma kills_add_iff_right {α β : Module.Dual F2 (KNf F2)}
    {V : Submodule F2 (Fin 6 → F2)} (hα : Kills α V) :
    Kills (α + β) V ↔ Kills β V := by
  constructor
  · intro h
    exact kills_right_of_kills_add_of_kills_left h hα
  · intro h
    exact kills_add hα h

/-! ## Kill sets and the 651-plane counting step -/

/-- The set of two-dimensional column planes, corresponding to
`Gr(2,6)(F₂)` in Section 4 of the paper. -/
def TwoPlaneSet : Set (Submodule F2 (Fin 6 → F2)) :=
  {V | IsTwoPlane V}

/-- The two-planes killed by a functional; its cardinality is `κ(α)`. -/
def KillPlaneSet (α : Module.Dual F2 (KNf F2)) :
    Set (Submodule F2 (Fin 6 → F2)) :=
  {V | IsTwoPlane V ∧ Kills α V}

/-- The union of the four kill sets, associated to match the four-way
disjunction in `prop_no_cover`. -/
def FourKillUnion (a b c d : Module.Dual F2 (KNf F2)) :
    Set (Submodule F2 (Fin 6 → F2)) :=
  KillPlaneSet a ∪ (KillPlaneSet b ∪ (KillPlaneSet c ∪ KillPlaneSet d))

/-- `kappa` is the `Set.ncard` of the corresponding kill set. -/
lemma kappa_eq_ncard_killPlaneSet (α : Module.Dual F2 (KNf F2)) :
    kappa α = (KillPlaneSet α).ncard := by
  unfold kappa KillPlaneSet
  rfl

/-- Every kill set is contained in the set of all two-planes. -/
lemma killPlaneSet_subset_twoPlaneSet (α : Module.Dual F2 (KNf F2)) :
    KillPlaneSet α ⊆ TwoPlaneSet := by
  intro V hV
  exact hV.1

/-- The union of four kill sets is contained in all two-planes. -/
lemma fourKillUnion_subset_twoPlaneSet (a b c d : Module.Dual F2 (KNf F2)) :
    FourKillUnion a b c d ⊆ TwoPlaneSet := by
  intro V hV
  change (IsTwoPlane V ∧ Kills a V) ∨
    (IsTwoPlane V ∧ Kills b V) ∨
    (IsTwoPlane V ∧ Kills c V) ∨ (IsTwoPlane V ∧ Kills d V) at hV
  change IsTwoPlane V
  rcases hV with h | h | h | h
  · exact h.1
  · exact h.1
  · exact h.1
  · exact h.1

/-- A four-corner cover is precisely the reverse inclusion for the union of
kill sets. -/
lemma twoPlaneSet_subset_fourKillUnion_of_cover
    {a b c d : Module.Dual F2 (KNf F2)}
    (hcover : ∀ V : Submodule F2 (Fin 6 → F2), IsTwoPlane V →
      Kills a V ∨ Kills b V ∨ Kills c V ∨ Kills d V) :
    TwoPlaneSet ⊆ FourKillUnion a b c d := by
  intro V hV
  change IsTwoPlane V at hV
  change (IsTwoPlane V ∧ Kills a V) ∨
    (IsTwoPlane V ∧ Kills b V) ∨
    (IsTwoPlane V ∧ Kills c V) ∨ (IsTwoPlane V ∧ Kills d V)
  rcases hcover V hV with ha | hb | hc | hd
  · exact Or.inl ⟨hV, ha⟩
  · exact Or.inr (Or.inl ⟨hV, hb⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hV, hc⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hV, hd⟩))

/-- Under a four-corner cover, the four kill sets union to all two-planes. -/
lemma fourKillUnion_eq_twoPlaneSet_of_cover
    {a b c d : Module.Dual F2 (KNf F2)}
    (hcover : ∀ V : Submodule F2 (Fin 6 → F2), IsTwoPlane V →
      Kills a V ∨ Kills b V ∨ Kills c V ∨ Kills d V) :
    FourKillUnion a b c d = TwoPlaneSet := by
  apply Set.Subset.antisymm
  · exact fourKillUnion_subset_twoPlaneSet a b c d
  · exact twoPlaneSet_subset_fourKillUnion_of_cover hcover

/-- The cardinality of a four-kill union is at most the sum of the four kill
counts.  This is the union bound used at the start of the paper's proof of
`prop:no-cover`. -/
lemma ncard_fourKillUnion_le (a b c d : Module.Dual F2 (KNf F2)) :
    (FourKillUnion a b c d).ncard ≤ kappa a + kappa b + kappa c + kappa d := by
  unfold FourKillUnion
  calc
    (KillPlaneSet a ∪ (KillPlaneSet b ∪ (KillPlaneSet c ∪ KillPlaneSet d))).ncard
        ≤ (KillPlaneSet a).ncard +
          (KillPlaneSet b ∪ (KillPlaneSet c ∪ KillPlaneSet d)).ncard :=
      Set.ncard_union_le _ _
    _ ≤ (KillPlaneSet a).ncard + ((KillPlaneSet b).ncard +
          (KillPlaneSet c ∪ KillPlaneSet d).ncard) :=
      Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ (KillPlaneSet a).ncard + ((KillPlaneSet b).ncard +
          ((KillPlaneSet c).ncard + (KillPlaneSet d).ncard)) :=
      Nat.add_le_add_left (Nat.add_le_add_left (Set.ncard_union_le _ _) _) _
    _ = kappa a + kappa b + kappa c + kappa d := by
      simp only [kappa_eq_ncard_killPlaneSet]
      ac_rfl

/-- If four functionals cover all two-planes and there are exactly 651 such
planes, then the sum of their kill counts is at least 651.  The cardinality
argument is equation (4.1) and the first display in the proof of
`prop:no-cover`; the value 651 remains an explicit finite input here. -/
lemma kill_count_sum_ge_651_of_cover
    {a b c d : Module.Dual F2 (KNf F2)}
    (hcard : TwoPlaneSet.ncard = 651)
    (hcover : ∀ V : Submodule F2 (Fin 6 → F2), IsTwoPlane V →
      Kills a V ∨ Kills b V ∨ Kills c V ∨ Kills d V) :
    651 ≤ kappa a + kappa b + kappa c + kappa d := by
  calc
    651 = TwoPlaneSet.ncard := hcard.symm
    _ = (FourKillUnion a b c d).ncard := by
      rw [fourKillUnion_eq_twoPlaneSet_of_cover hcover]
    _ ≤ kappa a + kappa b + kappa c + kappa d := ncard_fourKillUnion_le a b c d

/-- Four natural numbers whose sum is at least 651 cannot all be below 163. -/
lemma exists_163_le_of_651_le_sum {w x y z : ℕ}
    (h : 651 ≤ w + x + y + z) :
    163 ≤ w ∨ 163 ≤ x ∨ 163 ≤ y ∨ 163 ≤ z := by
  by_contra hn
  have hw0 : ¬ 163 ≤ w := fun hw => hn (Or.inl hw)
  have hx0 : ¬ 163 ≤ x := fun hx => hn (Or.inr (Or.inl hx))
  have hy0 : ¬ 163 ≤ y := fun hy => hn (Or.inr (Or.inr (Or.inl hy)))
  have hz0 : ¬ 163 ≤ z := fun hz => hn (Or.inr (Or.inr (Or.inr hz)))
  have hw : w ≤ 162 := Nat.lt_succ_iff.mp (show w < Nat.succ 162 by
    change w < 163
    exact Nat.lt_of_not_ge hw0)
  have hx : x ≤ 162 := Nat.lt_succ_iff.mp (show x < Nat.succ 162 by
    change x < 163
    exact Nat.lt_of_not_ge hx0)
  have hy : y ≤ 162 := Nat.lt_succ_iff.mp (show y < Nat.succ 162 by
    change y < 163
    exact Nat.lt_of_not_ge hy0)
  have hz : z ≤ 162 := Nat.lt_succ_iff.mp (show z < Nat.succ 162 by
    change z < 163
    exact Nat.lt_of_not_ge hz0)
  have hle : w + x + y + z ≤ 162 + 162 + 162 + 162 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hw hx) hy) hz
  have hcontra : 651 ≤ 162 + 162 + 162 + 162 := h.trans hle
  norm_num at hcontra

/-- The first counting consequence in the paper's proof of `prop:no-cover`:
a four-corner cover has a corner with kill count at least 163. -/
lemma exists_kappa_ge_163_of_cover
    {a b c d : Module.Dual F2 (KNf F2)}
    (hcard : TwoPlaneSet.ncard = 651)
    (hcover : ∀ V : Submodule F2 (Fin 6 → F2), IsTwoPlane V →
      Kills a V ∨ Kills b V ∨ Kills c V ∨ Kills d V) :
    163 ≤ kappa a ∨ 163 ≤ kappa b ∨ 163 ≤ kappa c ∨ 163 ≤ kappa d :=
  exists_163_le_of_651_le_sum (kill_count_sum_ge_651_of_cover hcard hcover)

/-- On a plane killed by neither of the first two corners, a four-corner
cover forces one of the last two corners to kill it.  After normalizing the
last two as `γ` and `γ+d`, this is exactly the residual-pair condition in
the proof of `prop:no-cover`. -/
lemma kills_last_two_of_cover_of_not_kills_first_two
    {a b c d : Module.Dual F2 (KNf F2)} {V : Submodule F2 (Fin 6 → F2)}
    (hcover : ∀ W : Submodule F2 (Fin 6 → F2), IsTwoPlane W →
      Kills a W ∨ Kills b W ∨ Kills c W ∨ Kills d W)
    (hV : IsTwoPlane V) (ha : ¬ Kills a V) (hb : ¬ Kills b V) :
    Kills c V ∨ Kills d V := by
  rcases hcover V hV with h | h | h | h
  · exact (ha h).elim
  · exact (hb h).elim
  · exact Or.inl h
  · exact Or.inr h

end
end N11
end ZpdAffineRank


/-! ## Unconditional cardinality of the two-plane set -/

namespace ZpdAffineRank
namespace N11

noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Ordered pairs of linearly independent vectors in `V`. -/
abbrev IndepTwo (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {s : Fin 2 → V // LinearIndependent K s}

/-- Submodules of `V` of finrank two. -/
abbrev FinrankTwoSubmodules (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {W : Submodule K V // Module.finrank K W = 2}

/-- The span of an ordered independent pair. -/
def indepTwoSpan {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : IndepTwo K V) : Submodule K V :=
  Submodule.span K (Set.range s.1)

/-- The span of an ordered independent pair has finrank two. -/
lemma indepTwoSpan_finrank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : IndepTwo K V) : Module.finrank K (indepTwoSpan s) = 2 := by
  rw [indepTwoSpan, finrank_span_eq_card s.2, Fintype.card_fin]

/-- Regard the span of an independent pair as a finrank-two submodule. -/
def indepTwoToFinrankTwo {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : IndepTwo K V) : FinrankTwoSubmodules K V :=
  ⟨indepTwoSpan s, indepTwoSpan_finrank s⟩

/-- The fiber of the span map over a fixed finrank-two submodule. -/
abbrev IndepTwoFiber {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : FinrankTwoSubmodules K V) :=
  {s : IndepTwo K V // indepTwoToFinrankTwo s = W}

/-- Restrict an independent pair to a submodule containing all its vectors. -/
def indepTwoCodRestrict {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : IndepTwo K V) (W : Submodule K V) (h : ∀ i, s.1 i ∈ W) :
    IndepTwo K W :=
  ⟨Set.codRestrict s.1 W h, s.2.codRestrict W h⟩

/-- Map an independent pair in a submodule to its image in the ambient space. -/
def indepTwoMapSubtype {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : Submodule K V} (t : IndepTwo K W) : IndepTwo K V :=
  ⟨fun i => (t.1 i : V), by
    simpa only [Function.comp_def, Submodule.coe_subtype] using
      t.2.map' W.subtype (Submodule.ker_subtype W)⟩

/-- An independent pair of length two in a finrank-two submodule spans that
submodule after mapping to the ambient space. -/
lemma indepTwoSpan_mapSubtype {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : Submodule K V} (t : IndepTwo K W) (hW : Module.finrank K W = 2) :
    indepTwoSpan (indepTwoMapSubtype t) = W := by
  have htop : Submodule.span K (Set.range t.1) = ⊤ := by
    apply t.2.span_eq_top_of_card_eq_finrank
    simp only [Fintype.card_fin]
    exact hW.symm
  change Submodule.span K (Set.range (fun i => (t.1 i : V))) = W
  apply (Submodule.span_range_subtype_eq_top_iff W
    (s := fun i => (t.1 i : V)) (fun i => (t.1 i).2)).mp
  exact htop

/-- Restrict a pair in the span fiber to the specified submodule. -/
def indepTwoFiberToInternal {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : FinrankTwoSubmodules K V} (s : IndepTwoFiber W) : IndepTwo K W.1 := by
  apply indepTwoCodRestrict s.1 W.1
  intro i
  have hspan : indepTwoSpan s.1 = W.1 :=
    congrArg (fun T : FinrankTwoSubmodules K V => T.1) s.2
  rw [← hspan]
  exact Submodule.subset_span (Set.mem_range_self i)

/-- Map an internal independent pair to the fiber of its ambient span. -/
def indepTwoInternalToFiber {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : FinrankTwoSubmodules K V} (t : IndepTwo K W.1) : IndepTwoFiber W := by
  refine ⟨indepTwoMapSubtype t, ?_⟩
  apply Subtype.ext
  exact indepTwoSpan_mapSubtype t W.2

/-- The fiber of the span map over `W` is equivalent to ordered independent
pairs inside `W`.  This is the bijection used for the double count of planes. -/
def indepTwoFiberEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : FinrankTwoSubmodules K V) : IndepTwoFiber W ≃ IndepTwo K W.1 where
  toFun := indepTwoFiberToInternal
  invFun := indepTwoInternalToFiber
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    rfl
  right_inv t := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rfl

/-- Every span fiber over a two-plane in `F₂⁶` has six elements, by the
formula for the number of ordered independent pairs in a two-dimensional
`F₂`-vector space. -/
lemma natCard_indepTwoFiber_f2 (W : FinrankTwoSubmodules F2 (Fin 6 → F2)) :
    Nat.card (IndepTwoFiber W) = 6 := by
  rw [Nat.card_congr (indepTwoFiberEquiv W)]
  have hdim : 2 ≤ Module.finrank F2 W.1 := by rw [W.2]
  rw [card_linearIndependent hdim, W.2]
  have hq : Fintype.card F2 = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zmod]
  rw [hq]
  norm_num [Fin.prod_univ_two]

/-- There are 3906 ordered independent pairs in `F₂⁶`. -/
lemma natCard_indepTwo_f2_six :
    Nat.card (IndepTwo F2 (Fin 6 → F2)) = 3906 := by
  have hdim : Module.finrank F2 (Fin 6 → F2) = 6 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [card_linearIndependent (k := 2) (by rw [hdim]; norm_num), hdim]
  have hq : Fintype.card F2 = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zmod]
  rw [hq]
  norm_num [Fin.prod_univ_two]

/-- `F₂⁶` has exactly 651 submodules of finrank two.  The proof counts
ordered independent pairs in two ways: there are 3906 ambient pairs and six
pairs in each span fiber.  This discharges the plane cardinality used in
Section 4 and in the proof of `prop:no-cover`, without enumeration. -/
lemma finrankTwoSubmodules_card_f2_six :
    Nat.card (FinrankTwoSubmodules F2 (Fin 6 → F2)) = 651 := by
  classical
  let f : IndepTwo F2 (Fin 6 → F2) → FinrankTwoSubmodules F2 (Fin 6 → F2) :=
    indepTwoToFinrankTwo
  have hdouble : 3906 = Nat.card (FinrankTwoSubmodules F2 (Fin 6 → F2)) * 6 := by
    calc
      3906 = Nat.card (IndepTwo F2 (Fin 6 → F2)) := natCard_indepTwo_f2_six.symm
      _ = Nat.card (Σ W, IndepTwoFiber W) :=
        Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
      _ = ∑ W, Nat.card (IndepTwoFiber W) := Nat.card_sigma
      _ = ∑ _W : FinrankTwoSubmodules F2 (Fin 6 → F2), 6 := by
        apply Finset.sum_congr rfl
        intro W hW
        exact natCard_indepTwoFiber_f2 W
      _ = Nat.card (FinrankTwoSubmodules F2 (Fin 6 → F2)) * 6 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.cast_id, Nat.card_eq_fintype_card]
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 6)
  calc
    Nat.card (FinrankTwoSubmodules F2 (Fin 6 → F2)) * 6 = 3906 := hdouble.symm
    _ = 651 * 6 := by norm_num

/-- The set of two-planes used by `prop_no_cover` has cardinality 651. -/
lemma twoPlaneSet_ncard_eq_651 : TwoPlaneSet.ncard = 651 := by
  rw [TwoPlaneSet, Set.ncard_ofPred]
  exact finrankTwoSubmodules_card_f2_six

/-- Unconditional form of the kill-count union inequality: every four-way
cover of the 651 two-planes has kill-count sum at least 651. -/
lemma kill_count_sum_ge_651_of_cover_unconditional
    {a b c d : Module.Dual F2 (KNf F2)}
    (hcover : ∀ V : Submodule F2 (Fin 6 → F2), IsTwoPlane V →
      Kills a V ∨ Kills b V ∨ Kills c V ∨ Kills d V) :
    651 ≤ kappa a + kappa b + kappa c + kappa d :=
  kill_count_sum_ge_651_of_cover twoPlaneSet_ncard_eq_651 hcover

/-- Unconditional first counting step in the paper's proof of
`prop:no-cover`: every four-way cover has a corner with `κ ≥ 163`. -/
lemma exists_kappa_ge_163_of_cover_unconditional
    {a b c d : Module.Dual F2 (KNf F2)}
    (hcover : ∀ V : Submodule F2 (Fin 6 → F2), IsTwoPlane V →
      Kills a V ∨ Kills b V ∨ Kills c V ∨ Kills d V) :
    163 ≤ kappa a ∨ 163 ≤ kappa b ∨ 163 ≤ kappa c ∨ 163 ≤ kappa d :=
  exists_kappa_ge_163_of_cover twoPlaneSet_ncard_eq_651 hcover

end
end N11
end ZpdAffineRank
