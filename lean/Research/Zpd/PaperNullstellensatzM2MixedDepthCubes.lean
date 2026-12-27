import Research.Zpd.PaperNullstellensatzM2CubeBlockSign
import Research.Zpd.PaperNullstellensatzM2SupportEquality

/-!
# Mixed-depth pairs of disjoint-edge cubes

At a covered retained set, a cube has at most one support word in each
staircase block.  Consequently its support maps injectively to block keys.
If a scalar combination of two cubes cancels in every block, the two block-key
images agree.  Their cardinalities are `2 ^ l₁.length` and `2 ^ l₂.length`, so
complete cancellation is impossible when the depths differ.  Thus every common
cover survives, detection is the union of the two matching-cover families, and
the canonical matching-family theorem gives middle connectivity for every
scalar, including `c = 1` and `c = -1`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.MixedDepthCubes

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeBlockSign
open Zpd.PaperM2.SupportEquality

variable {m : ℕ} {F : Type*} [Field F]

/-- The canonical staircase block key of a word at a retained set. -/
noncomputable def blockKey (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    Fin m → ℕ :=
  fun j => before U σ j

/-- The finite image of a cube's support under the staircase block key. -/
noncomputable def cubeBlockKeys (l : List (Edge m)) (w : Equiv.Perm (Fin m))
    (U : Finset (Fin m)) : Finset (Fin m → ℕ) :=
  (wordSupport (cubeVec (F := F) l w)).image (blockKey U)

/-- A covered cube has exactly `2 ^ l.length` distinct block keys.  The
injectivity is precisely the block-local support uniqueness proved in
`CubeBlockSign`. -/
lemma card_cubeBlockKeys {l : List (Edge m)} (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) (U : Finset (Fin m)) (hcover : EdgeCover l w U) :
    (cubeBlockKeys (F := F) l w U).card = 2 ^ l.length := by
  unfold cubeBlockKeys
  calc
    ((wordSupport (cubeVec (F := F) l w)).image (blockKey U)).card =
        (wordSupport (cubeVec (F := F) l w)).card := by
      apply Finset.card_image_of_injOn
      intro σ hσ τ hτ heq
      have hσne : cubeVec (F := F) l w σ ≠ 0 := mem_wordSupport.mp hσ
      have hτne : cubeVec (F := F) l w τ ≠ 0 := mem_wordSupport.mp hτ
      have hsame : SameBlock U σ τ := by
        apply sameBlock_iff_blockKey.mpr
        exact heq
      exact (cubeVec_support_eq_of_sameBlock_of_support
        hl w σ τ hσne hτne U hcover hsame).symm
    _ = 2 ^ l.length := card_wordSupport_cubeVec l hl w

/-- A nonzero block sum has a nonzero coefficient in that same block. -/
lemma exists_support_of_partSum_ne_zero {α : Equiv.Perm (Fin m) → F}
    {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (h : partSum α U σ ≠ 0) :
    ∃ τ : Equiv.Perm (Fin m), SameBlock U σ τ ∧ α τ ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  unfold partSum
  apply Finset.sum_eq_zero
  intro τ hτ
  exact hn τ (Finset.mem_filter.mp hτ).2

/-- The left-to-right block-key inclusion forced by a scalar block-sum
relation.  Nonvanishing on the left forces nonvanishing on the right. -/
lemma mem_cubeBlockKeys_right_of_partSum_eq {l₁ l₂ : List (Edge m)}
    (hl₁ : DisjointEdges l₁) (w₁ w₂ : Equiv.Perm (Fin m))
    (U : Finset (Fin m)) (hcover₁ : EdgeCover l₁ w₁ U) {a : F}
    (hrel : ∀ σ, partSum (cubeVec (F := F) l₁ w₁) U σ =
      a * partSum (cubeVec (F := F) l₂ w₂) U σ)
    {σ : Equiv.Perm (Fin m)} (hσ : cubeVec (F := F) l₁ w₁ σ ≠ 0) :
    blockKey U σ ∈ cubeBlockKeys (F := F) l₂ w₂ U := by
  have hpart₁ := partSum_cubeVec_eq_apply_of_support hl₁ w₁ σ U hcover₁ hσ
  have h₂ : partSum (cubeVec (F := F) l₂ w₂) U σ ≠ 0 := by
    intro hzero
    apply hσ
    have hr := hrel σ
    rw [hpart₁, hzero, mul_zero] at hr
    exact hr
  obtain ⟨τ, hblock, hτ⟩ := exists_support_of_partSum_ne_zero h₂
  unfold cubeBlockKeys
  apply Finset.mem_image.mpr
  refine ⟨τ, mem_wordSupport.mpr hτ, ?_⟩
  exact (sameBlock_iff_blockKey.mp hblock).symm

/-- The right-to-left block-key inclusion forced by a scalar block-sum
relation with nonzero scalar. -/
lemma mem_cubeBlockKeys_left_of_partSum_eq {l₁ l₂ : List (Edge m)}
    (hl₂ : DisjointEdges l₂) (w₁ w₂ : Equiv.Perm (Fin m))
    (U : Finset (Fin m)) (hcover₂ : EdgeCover l₂ w₂ U) {a : F} (ha : a ≠ 0)
    (hrel : ∀ σ, partSum (cubeVec (F := F) l₁ w₁) U σ =
      a * partSum (cubeVec (F := F) l₂ w₂) U σ)
    {σ : Equiv.Perm (Fin m)} (hσ : cubeVec (F := F) l₂ w₂ σ ≠ 0) :
    blockKey U σ ∈ cubeBlockKeys (F := F) l₁ w₁ U := by
  have hpart₂ := partSum_cubeVec_eq_apply_of_support hl₂ w₂ σ U hcover₂ hσ
  have h₁ : partSum (cubeVec (F := F) l₁ w₁) U σ ≠ 0 := by
    intro hzero
    have hr := hrel σ
    rw [hzero] at hr
    have h₂ : partSum (cubeVec (F := F) l₂ w₂) U σ = 0 := by
      rcases mul_eq_zero.mp hr.symm with ha0 | hzero₂
      · exact (ha ha0).elim
      · exact hzero₂
    apply hσ
    rw [← hpart₂]
    exact h₂
  obtain ⟨τ, hblock, hτ⟩ := exists_support_of_partSum_ne_zero h₁
  unfold cubeBlockKeys
  apply Finset.mem_image.mpr
  refine ⟨τ, mem_wordSupport.mpr hτ, ?_⟩
  exact (sameBlock_iff_blockKey.mp hblock).symm

/-- A nonzero scalar relation between all block sums of two covered cubes
forces their block-key images to agree. -/
lemma cubeBlockKeys_eq_of_partSum_eq {l₁ l₂ : List (Edge m)}
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) (U : Finset (Fin m))
    (hcover₁ : EdgeCover l₁ w₁ U) (hcover₂ : EdgeCover l₂ w₂ U)
    {a : F} (ha : a ≠ 0)
    (hrel : ∀ σ, partSum (cubeVec (F := F) l₁ w₁) U σ =
      a * partSum (cubeVec (F := F) l₂ w₂) U σ) :
    cubeBlockKeys (F := F) l₁ w₁ U = cubeBlockKeys (F := F) l₂ w₂ U := by
  ext k
  constructor
  · intro hk
    unfold cubeBlockKeys at hk
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hk
    exact mem_cubeBlockKeys_right_of_partSum_eq
      hl₁ w₁ w₂ U hcover₁ hrel (mem_wordSupport.mp hσ)
  · intro hk
    unfold cubeBlockKeys at hk
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hk
    exact mem_cubeBlockKeys_left_of_partSum_eq
      hl₂ w₁ w₂ U hcover₂ ha hrel (mem_wordSupport.mp hσ)

/-- Equal block-key images of two covered cubes force equal depths, by exact
support cardinality and injectivity of powers of two. -/
lemma length_eq_of_cubeBlockKeys_eq {l₁ l₂ : List (Edge m)}
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) (U : Finset (Fin m))
    (hcover₁ : EdgeCover l₁ w₁ U) (hcover₂ : EdgeCover l₂ w₂ U)
    (hkeys : cubeBlockKeys (F := F) l₁ w₁ U = cubeBlockKeys (F := F) l₂ w₂ U) :
    l₁.length = l₂.length := by
  have hcard := congrArg Finset.card hkeys
  rw [card_cubeBlockKeys hl₁ w₁ U hcover₁,
    card_cubeBlockKeys hl₂ w₂ U hcover₂] at hcard
  exact Nat.pow_right_injective (Nat.le_refl 2) hcard

/-- Every common cover of two cubes of different depths detects their scalar
combination.  Complete cancellation would contradict the depth inequality. -/
lemma detected_add_smul_cubeVec_of_length_ne_of_edgeCover
    {l₁ l₂ : List (Edge m)} (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) (U : Finset (Fin m)) {c : F} (hc : c ≠ 0)
    (hlen : l₁.length ≠ l₂.length)
    (hcover₁ : EdgeCover l₁ w₁ U) (hcover₂ : EdgeCover l₂ w₂ U) :
    Detected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) U := by
  by_contra hdet
  have hzero : ∀ σ, partSum
      (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) U σ = 0 := by
    intro σ
    by_contra hne
    exact hdet ⟨σ, hne⟩
  have hrel : ∀ σ, partSum (cubeVec (F := F) l₁ w₁) U σ =
      -c * partSum (cubeVec (F := F) l₂ w₂) U σ := by
    intro σ
    have hz := hzero σ
    rw [partSum_add, partSum_smul] at hz
    linear_combination hz
  have hkeys := cubeBlockKeys_eq_of_partSum_eq
    hl₁ hl₂ w₁ w₂ U hcover₁ hcover₂ (neg_ne_zero.mpr hc) hrel
  exact hlen (length_eq_of_cubeBlockKeys_eq
    hl₁ hl₂ w₁ w₂ U hcover₁ hcover₂ hkeys)

/-- For nonzero `c` and different depths, detection of the scalar combination
is exactly the union of the two cube detection families. -/
lemma detected_add_smul_cubeVec_iff_of_length_ne
    {l₁ l₂ : List (Edge m)} (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin m)) {c : F} (hc : c ≠ 0)
    (hlen : l₁.length ≠ l₂.length) (U : Finset (Fin m)) :
    Detected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) U ↔
      Detected (cubeVec (F := F) l₁ w₁) U ∨
        Detected (cubeVec (F := F) l₂ w₂) U := by
  constructor
  · rintro ⟨σ, hσ⟩
    by_cases h₁ : Detected (cubeVec (F := F) l₁ w₁) U
    · exact Or.inl h₁
    by_cases h₂ : Detected (cubeVec (F := F) l₂ w₂) U
    · exact Or.inr h₂
    · exfalso
      apply hσ
      have z₁ : partSum (cubeVec (F := F) l₁ w₁) U σ = 0 := by
        by_contra hne
        exact h₁ ⟨σ, hne⟩
      have z₂ : partSum (cubeVec (F := F) l₂ w₂) U σ = 0 := by
        by_contra hne
        exact h₂ ⟨σ, hne⟩
      rw [partSum_add, partSum_smul, z₁, z₂, mul_zero, add_zero]
  · intro h
    by_cases h₁ : Detected (cubeVec (F := F) l₁ w₁) U
    · by_cases h₂ : Detected (cubeVec (F := F) l₂ w₂) U
      · have hcover₁ := (detected_cubeVec_iff_edgeCover l₁ hl₁ w₁ U).mp h₁
        have hcover₂ := (detected_cubeVec_iff_edgeCover l₂ hl₂ w₂ U).mp h₂
        exact detected_add_smul_cubeVec_of_length_ne_of_edgeCover
          hl₁ hl₂ w₁ w₂ U hc hlen hcover₁ hcover₂
      · obtain ⟨σ, hσ⟩ := h₁
        refine ⟨σ, ?_⟩
        have z₂ : partSum (cubeVec (F := F) l₂ w₂) U σ = 0 := by
          by_contra hne
          exact h₂ ⟨σ, hne⟩
        rw [partSum_add, partSum_smul, z₂, mul_zero, add_zero]
        exact hσ
    · have h₂ : Detected (cubeVec (F := F) l₂ w₂) U := h.resolve_left h₁
      obtain ⟨σ, hσ⟩ := h₂
      refine ⟨σ, ?_⟩
      have z₁ : partSum (cubeVec (F := F) l₁ w₁) U σ = 0 := by
        by_contra hne
        exact h₁ ⟨σ, hne⟩
      rw [partSum_add, partSum_smul, z₁, zero_add]
      exact mul_ne_zero hc hσ

/-- Two cubes of different depths have middle-connected scalar combinations
for every scalar.  The zero-scalar case is the first cube; otherwise the
Detection union is exactly a two-matching family. -/
theorem middleConnected_add_smul_cubeVec_of_length_ne {q : ℕ}
    {l₁ l₂ : List (Edge (2 * q))} (hl₁ : DisjointEdges l₁)
    (hl₂ : DisjointEdges l₂) (w₁ w₂ : Equiv.Perm (Fin (2 * q))) {c : F}
    (hlen : l₁.length ≠ l₂.length) :
    MiddleConnected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂)
      q (q + 1) := by
  by_cases hc : c = 0
  · subst c
    rw [zero_smul, add_zero]
    exact middleConnected_cubeVec (Nat.le_refl (q + 1)) hl₁ w₁
  · let Ms : Finset (Finset (Finset (Fin (2 * q)))) :=
      {cubePairs l₁ w₁, cubePairs l₂ w₂}
    apply middleConnected_of_pairMatchingFamilyDetected (Ms := Ms)
    · intro P hP
      simp only [Ms, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl
      · exact pairMatching_cubePairs hl₁ w₁
      · exact pairMatching_cubePairs hl₂ w₂
    · intro U
      rw [detected_add_smul_cubeVec_iff_of_length_ne hl₁ hl₂ w₁ w₂ hc hlen U,
        matchingDetected_cubeVec hl₁ w₁ U, matchingDetected_cubeVec hl₂ w₂ U]
      simp only [Ms, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h₁ | h₂)
        · exact ⟨cubePairs l₁ w₁, Or.inl rfl, h₁⟩
        · exact ⟨cubePairs l₂ w₂, Or.inr rfl, h₂⟩
      · rintro ⟨P, hP | hP, hcover⟩
        · subst P
          exact Or.inl hcover
        · subst P
          exact Or.inr hcover

/-- The first open even boundary has an explicit mixed-depth subclass:
a 4-cube plus any scalar multiple of a 5-cube on ten labels is zero-total and
has connected detected 5-set graph. -/
theorem zeroTotal_and_middleConnected_four_five_ten
    {l₁ l₂ : List (Edge 10)} (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (hlen₁ : l₁.length = 4) (hlen₂ : l₂.length = 5)
    (w₁ w₂ : Equiv.Perm (Fin 10)) (c : F) :
    (∑ σ : Equiv.Perm (Fin 10),
      (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) σ) = 0 ∧
    MiddleConnected (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) 5 6 := by
  -- The numerical depth hypotheses are incompatible.
  have hlen : l₁.length ≠ l₂.length := by
    rw [hlen₁, hlen₂]
    exact Nat.ne_of_lt (Nat.lt_succ_self 4)
  -- Apply the general mixed-depth connectivity theorem at q = 5.
  have hmid := middleConnected_add_smul_cubeVec_of_length_ne
    (q := 5) hl₁ hl₂ w₁ w₂ (c := c) hlen
  -- Both positive-depth cubes have zero total coefficient sum.
  have hsum₁ : (∑ σ : Equiv.Perm (Fin 10), cubeVec (F := F) l₁ w₁ σ) = 0 :=
    sum_cubeVec_eq_zero_of_length_pos hl₁ w₁ (by
      rw [hlen₁]
      exact Nat.zero_lt_succ 3)
  have hsum₂ : (∑ σ : Equiv.Perm (Fin 10), cubeVec (F := F) l₂ w₂ σ) = 0 :=
    sum_cubeVec_eq_zero_of_length_pos hl₂ w₂ (by
      rw [hlen₂]
      exact Nat.zero_lt_succ 4)
  refine ⟨?_, hmid⟩
  -- The empty retained set identifies the total sum with a block sum.
  rw [← Zpd.PaperM2.StaircasePencil.partSum_empty
    (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) w₁,
    partSum_add, partSum_smul,
    Zpd.PaperM2.StaircasePencil.partSum_empty,
    Zpd.PaperM2.StaircasePencil.partSum_empty,
    hsum₁, hsum₂, mul_zero, add_zero]

end Zpd.PaperM2.MixedDepthCubes
