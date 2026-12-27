import Research.Zpd.PaperNullstellensatzM2GenericCombination
import Research.Zpd.PaperNullstellensatzM2MatchingCompletion

/-!
# Signed block sums of adjacent-pair cubes

A covered cube has at most one support word in each staircase block.  Its
block sums therefore lie in `{0, 1, -1}`.  This sharpens the finite exceptional
set for a combination of two cubes and proves middle connectivity whenever the
combination coefficient avoids that three-element set.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.CubeBlockSign

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.StaircasePencil

variable {m q : ℕ} {F : Type*} [Field F]

/-- Two support words of one cube have the same two possible orientations at
an edge, so they also have the two possible orientations relative to each
other. -/
lemma pairOrientation_of_support_of_support {w σ τ : Equiv.Perm (Fin m)}
    {e : Edge m} (hσ : PairOrientation w σ e) (hτ : PairOrientation w τ e) :
    PairOrientation σ τ e := by
  -- Expand the two binary choices and compare the resulting label equations.
  rcases hσ with ⟨hσpos, hσsucc⟩ | ⟨hσpos, hσsucc⟩ <;>
    rcases hτ with ⟨hτpos, hτsucc⟩ | ⟨hτpos, hτsucc⟩
  · left
    exact ⟨hτpos.trans hσpos.symm, hτsucc.trans hσsucc.symm⟩
  · right
    exact ⟨hτpos.trans hσsucc.symm, hτsucc.trans hσpos.symm⟩
  · right
    exact ⟨hτpos.trans hσsucc.symm, hτsucc.trans hσpos.symm⟩
  · left
    exact ⟨hτpos.trans hσpos.symm, hτsucc.trans hσsucc.symm⟩

/-- Edge covering can be transported from a cube's base word to any support
word, since the two words use the same pair of labels at every edge. -/
lemma edgeCover_of_support {l : List (Edge m)} (hl : DisjointEdges l)
    (w σ : Equiv.Perm (Fin m)) (hne : cubeVec (F := F) l w σ ≠ 0)
    (U : Finset (Fin m)) (hcover : EdgeCover l w U) : EdgeCover l σ U := by
  intro e he
  have hor := cubeVec_support_pairOrientation l hl w σ hne e he
  have hc := hcover e he
  rcases hor with ⟨hpos, hsucc⟩ | ⟨hpos, hsucc⟩
  · rw [hpos, hsucc]
    exact hc
  · rw [hpos, hsucc]
    exact hc.symm

/-- Two support words of a covered cube in the same staircase block are equal.
This is the block-local form of the uniqueness already known at the base
word. -/
lemma cubeVec_support_eq_of_sameBlock_of_support {l : List (Edge m)}
    (hl : DisjointEdges l) (w σ τ : Equiv.Perm (Fin m))
    (hσ : cubeVec (F := F) l w σ ≠ 0)
    (hτ : cubeVec (F := F) l w τ ≠ 0)
    (U : Finset (Fin m)) (hcover : EdgeCover l w U)
    (hsame : SameBlock U σ τ) : τ = σ := by
  have hσcover : EdgeCover l σ U := edgeCover_of_support hl w σ hσ U hcover
  have horσ := cubeVec_support_pairOrientation l hl w σ hσ
  have horτ := cubeVec_support_pairOrientation l hl w τ hτ
  -- At each edge, the alternative orientation would change a gap count while
  -- keeping the same block, contradicting the covering hypothesis.
  have hunflip : ∀ e ∈ l, τ e.pos = σ e.pos ∧ τ e.succ = σ e.succ := by
    intro e he
    have hor := pairOrientation_of_support_of_support (horσ e he) (horτ e he)
    rcases hor with h | h
    · exact h
    · exfalso
      have hbeforeσ := before_next U σ e.pos e.lt
      have hbeforeτ := before_next U τ e.pos e.lt
      change before U σ (σ e.succ) = _ at hbeforeσ
      change before U τ (τ e.succ) = _ at hbeforeτ
      rw [h.1, h.2] at hbeforeτ
      have hk := sameBlock_iff_blockKey.mp hsame
      have hkpos := congrFun hk (σ e.pos)
      have hksucc := congrFun hk (σ e.succ)
      have hc := hσcover e he
      by_cases ha : σ e.pos ∈ U <;> by_cases hb : σ e.succ ∈ U
      · simp only [step, ha, hb, ↓reduceIte] at hbeforeσ hbeforeτ
        exact by omega
      · simp only [step, ha, hb, ↓reduceIte] at hbeforeσ hbeforeτ
        exact by omega
      · simp only [step, ha, hb, ↓reduceIte] at hbeforeσ hbeforeτ
        exact by omega
      · exact (hc.elim ha hb).elim
  apply Equiv.ext
  intro i
  by_cases hi : ∃ e ∈ l, i = e.pos ∨ i = e.succ
  · obtain ⟨e, he, hipos | hisucc⟩ := hi
    · rw [hipos]
      exact (hunflip e he).1
    · rw [hisucc]
      exact (hunflip e he).2
  · have houtside : ∀ e ∈ l, i ≠ e.pos ∧ i ≠ e.succ := by
      intro e he
      constructor
      · intro hipos
        apply hi
        exact ⟨e, he, Or.inl hipos⟩
      · intro hisucc
        apply hi
        exact ⟨e, he, Or.inr hisucc⟩
    have hσi := cubeVec_support_fixed_outside l hl w σ hσ i houtside
    have hτi := cubeVec_support_fixed_outside l hl w τ hτ i houtside
    exact hτi.trans hσi.symm

/-- In a covered block, a cube's block sum is its coefficient at the unique
support word whenever that coefficient is nonzero. -/
lemma partSum_cubeVec_eq_apply_of_support {l : List (Edge m)}
    (hl : DisjointEdges l) (w σ : Equiv.Perm (Fin m))
    (U : Finset (Fin m)) (hcover : EdgeCover l w U)
    (hσ : cubeVec (F := F) l w σ ≠ 0) :
    partSum (cubeVec (F := F) l w) U σ = cubeVec (F := F) l w σ := by
  apply partSum_eq_base_of_support_unique
  intro τ hsame hτ
  exact cubeVec_support_eq_of_sameBlock_of_support hl w σ τ hσ hτ U hcover hsame

/-- The two recursive supports at a cons edge are disjoint: the left support
keeps the head label and the right support moves its mate into that position. -/
lemma cubeVec_cons_right_eq_zero_of_left_ne_zero {e : Edge m} {rest : List (Edge m)}
    (hl : DisjointEdges (e :: rest)) (w σ : Equiv.Perm (Fin m))
    (hleft : cubeVec (F := F) rest w σ ≠ 0) :
    cubeVec (F := F) rest (w * edgePerm e) σ = 0 := by
  by_contra hright
  have hrest : DisjointEdges rest := disjointEdges_tail hl
  have herest := disjointEdges_head hl
  have hfpos : ∀ f ∈ rest, e.pos ≠ f.pos ∧ e.pos ≠ f.succ := by
    intro f hf
    exact ⟨edgeDisjoint_pos_ne (herest f hf),
      edgeDisjoint_pos_ne_succ (herest f hf)⟩
  have hleftpos := cubeVec_support_fixed_outside rest hrest w σ hleft e.pos hfpos
  have hrightpos := cubeVec_support_fixed_outside rest hrest (w * edgePerm e) σ
    hright e.pos hfpos
  rw [Equiv.Perm.mul_apply, edgePerm_apply_pos] at hrightpos
  exact (w.injective.ne (Edge.pos_ne_succ e)) (hleftpos.symm.trans hrightpos)

/-- Every nonzero coefficient of a cube is `1` or `-1`. -/
lemma cubeVec_eq_one_or_neg_of_ne_zero {l : List (Edge m)}
    (hl : DisjointEdges l) (w σ : Equiv.Perm (Fin m))
    (hne : cubeVec (F := F) l w σ ≠ 0) :
    cubeVec (F := F) l w σ = 1 ∨ cubeVec (F := F) l w σ = -1 := by
  induction l generalizing w with
  | nil =>
      rw [cubeVec_nil] at hne ⊢
      by_cases h : σ = w
      · left
        rw [if_pos h]
      · exact (hne (if_neg h)).elim
  | cons e rest ih =>
      have hrest : DisjointEdges rest := disjointEdges_tail hl
      by_cases hleft : cubeVec (F := F) rest w σ = 0
      · have hright : cubeVec (F := F) rest (w * edgePerm e) σ ≠ 0 := by
          intro hzero
          apply hne
          rw [cubeVec_cons, hleft, hzero, sub_zero]
        have hsign := ih hrest (w * edgePerm e) hright
        rw [cubeVec_cons, hleft, zero_sub]
        rcases hsign with h | h
        · right
          rw [h]
        · left
          rw [h, neg_neg]
      · have hright : cubeVec (F := F) rest (w * edgePerm e) σ = 0 :=
          cubeVec_cons_right_eq_zero_of_left_ne_zero hl w σ hleft
        rw [cubeVec_cons, hright, sub_zero]
        exact ih hrest w hleft

/-- Every staircase block sum of a cube is `0`, `1`, or `-1`.  If an edge is
missed, all block sums vanish; otherwise block-local support uniqueness gives
the three possible values. -/
theorem partSum_cubeVec_eq_zero_or_one_or_neg {l : List (Edge m)}
    (hl : DisjointEdges l) (w σ : Equiv.Perm (Fin m)) (U : Finset (Fin m)) :
    partSum (cubeVec (F := F) l w) U σ = 0 ∨
      partSum (cubeVec (F := F) l w) U σ = 1 ∨
      partSum (cubeVec (F := F) l w) U σ = -1 := by
  by_cases hcover : EdgeCover l w U
  · by_cases hzero : partSum (cubeVec (F := F) l w) U σ = 0
    · exact Or.inl hzero
    · have hex : ∃ τ : Equiv.Perm (Fin m), SameBlock U σ τ ∧
          cubeVec (F := F) l w τ ≠ 0 := by
        by_contra hn
        push Not at hn
        apply hzero
        unfold partSum
        apply Finset.sum_eq_zero
        intro τ hτ
        exact hn τ (Finset.mem_filter.mp hτ).2
      obtain ⟨τ, hsame, hτ⟩ := hex
      rw [partSum_congr (cubeVec (F := F) l w) hsame]
      rw [partSum_cubeVec_eq_apply_of_support hl w τ U hcover hτ]
      exact Or.inr (cubeVec_eq_one_or_neg_of_ne_zero hl w τ hτ)
  · left
    unfold EdgeCover at hcover
    push Not at hcover
    obtain ⟨e, he, hmiss⟩ := hcover
    exact partSum_cubeVec_eq_zero_of_missing l hl w U e he hmiss σ

/-- Zero belongs to the three-element sign set. -/
lemma zero_mem_signSet : (0 : F) ∈ ({0, 1, -1} : Finset F) := by
  exact Finset.mem_insert_self 0 {1, -1}

/-- One belongs to the three-element sign set. -/
lemma one_mem_signSet : (1 : F) ∈ ({0, 1, -1} : Finset F) := by
  exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 {-1})

/-- Negative one belongs to the three-element sign set. -/
lemma neg_one_mem_signSet : (-1 : F) ∈ ({0, 1, -1} : Finset F) := by
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_singleton_self (-1)))

/-- A ratio of two cube block sums belongs to `{0, 1, -1}` after the outer
negative sign is included. -/
lemma neg_partSum_div_partSum_cubeVec_mem_signSet {l₁ l₂ : List (Edge m)}
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    -partSum (cubeVec (F := F) l₁ w₁) U σ /
      partSum (cubeVec (F := F) l₂ w₂) U σ ∈ ({0, 1, -1} : Finset F) := by
  have h₁ := partSum_cubeVec_eq_zero_or_one_or_neg (F := F) hl₁ w₁ σ U
  have h₂ := partSum_cubeVec_eq_zero_or_one_or_neg (F := F) hl₂ w₂ σ U
  have hneg : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂
  · rw [h₁, neg_zero, zero_div]
    exact zero_mem_signSet
  · rw [h₁, neg_zero, zero_div]
    exact zero_mem_signSet
  · rw [h₁, neg_zero, zero_div]
    exact zero_mem_signSet
  · rw [h₂, div_zero]
    exact zero_mem_signSet
  · rw [h₁, h₂, div_one]
    exact neg_one_mem_signSet
  · rw [h₁, h₂, div_self hneg]
    exact one_mem_signSet
  · rw [h₂, div_zero]
    exact zero_mem_signSet
  · rw [h₁, h₂, neg_neg, div_one]
    exact one_mem_signSet
  · rw [h₁, h₂, neg_neg, div_neg, div_one]
    exact neg_one_mem_signSet

/-- The generic cancellation exceptional set of two cubes is contained in
`{0, 1, -1}`. -/
theorem cancellationScalars_cubeVec_subset_signSet {l₁ l₂ : List (Edge m)}
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) :
    cancellationScalars (cubeVec (F := F) l₁ w₁) (cubeVec (F := F) l₂ w₂) ⊆
      ({0, 1, -1} : Finset F) := by
  intro c hc
  obtain ⟨z, _hz, rfl⟩ := Finset.mem_image.mp hc
  exact neg_partSum_div_partSum_cubeVec_mem_signSet hl₁ hl₂ w₁ w₂ z.1 z.2

/-- A two-cube combination whose coefficient avoids `{0, 1, -1}` has connected
detected middle graph at the even boundary.  No infinitude assumption is
needed because the coefficient is prescribed outside the exceptional set. -/
theorem middleConnected_add_smul_cubeVec_of_notMem_signSet
    {l₁ l₂ : List (Edge (2 * q))} (hl₁ : DisjointEdges l₁)
    (hl₂ : DisjointEdges l₂) (w₁ w₂ : Equiv.Perm (Fin (2 * q))) {c : F}
    (hc : c ∉ ({0, 1, -1} : Finset F)) :
    MiddleConnected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂)
      q (q + 1) := by
  have hcCancel : c ∉ cancellationScalars
      (cubeVec (F := F) l₁ w₁) (cubeVec (F := F) l₂ w₂) := by
    intro hmem
    exact hc (cancellationScalars_cubeVec_subset_signSet hl₁ hl₂ w₁ w₂ hmem)
  obtain ⟨H, hHcard, hH₁, hH₂⟩ := exists_common_cover_pairMatching
    (pairMatching_cubePairs hl₁ w₁) (pairMatching_cubePairs hl₂ w₂)
  have hdet₁ : Detected (cubeVec (F := F) l₁ w₁) H :=
    (matchingDetected_cubeVec hl₁ w₁ H).mpr hH₁
  have hdet₂ : Detected (cubeVec (F := F) l₂ w₂) H :=
    (matchingDetected_cubeVec hl₂ w₂ H).mpr hH₂
  exact middleConnected_add_smul_of_notMem_cancellationScalars hcCancel
    (middleConnected_cubeVec (Nat.le_refl (q + 1)) hl₁ w₁)
    (middleConnected_cubeVec (Nat.le_refl (q + 1)) hl₂ w₂)
    H hHcard hdet₁ hdet₂

/-- A two-cube combination is middle-connected whenever its coefficient is
neither `1` nor `-1`; the coefficient-zero case reduces to the first cube. -/
theorem middleConnected_add_smul_cubeVec_of_ne_one_of_ne_neg_one
    {l₁ l₂ : List (Edge (2 * q))} (hl₁ : DisjointEdges l₁)
    (hl₂ : DisjointEdges l₂) (w₁ w₂ : Equiv.Perm (Fin (2 * q))) {c : F}
    (hc₁ : c ≠ 1) (hcneg : c ≠ -1) :
    MiddleConnected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂)
      q (q + 1) := by
  by_cases hc₀ : c = 0
  · subst c
    rw [zero_smul, add_zero]
    exact middleConnected_cubeVec (Nat.le_refl (q + 1)) hl₁ w₁
  · apply middleConnected_add_smul_cubeVec_of_notMem_signSet hl₁ hl₂ w₁ w₂
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hc₀ rfl
    · exact hc₁ rfl
    · exact hcneg rfl

end Zpd.PaperM2.CubeBlockSign
