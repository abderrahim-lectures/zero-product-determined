import Research.Zpd.PaperNullstellensatzM2ActiveGraph

/-!
# Singleton covers for staircase partitions

For a word `σ`, the labels in positions `0,2,4,...` form an isolating
staircase partition.  Doubled positions are parametrized by
`Fin ((m + 1) / 2)`, which makes the cardinality exact.  Supersets preserve
isolation, so this gives a singleton cover of every permitted size from
`(m + 1) / 2` through `m`.  In the source range one may use
`min (d - 1) m`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m u d : ℕ} {F : Type*} [Field F]

/-- The position `2 * i` in a word of length `m`.  The arithmetic bound is
exactly the bound on `i`. -/
def doublePos (m : ℕ) (i : Fin ((m + 1) / 2)) : Fin m :=
  ⟨2 * i.val, by omega⟩

/-- Doubling is injective on the parametrizing positions. -/
lemma doublePos_injective (m : ℕ) : Function.Injective (doublePos m) := by
  intro i j hij
  apply Fin.ext
  have hval := congrArg Fin.val hij
  dsimp only [doublePos] at hval
  exact Nat.mul_left_cancel (Nat.succ_pos 1) hval

/-- Forward labels at the even positions of `σ`. -/
def baseForward (σ : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.image (fun i : Fin ((m + 1) / 2) => σ (doublePos m i))

/-- Membership in the base forward set is parity of the inverse position. -/
lemma mem_baseForward {σ : Equiv.Perm (Fin m)} {p : Fin m} :
    σ p ∈ baseForward σ ↔ p.val % 2 = 0 := by
  constructor
  · intro hp
    obtain ⟨i, hi, hip⟩ := Finset.mem_image.mp hp
    have hpos : doublePos m i = p := σ.injective hip
    rw [← hpos]
    dsimp only [doublePos]
    exact Nat.mul_mod_right 2 i.val
  · intro hp
    let i : Fin ((m + 1) / 2) := ⟨p.val / 2, by omega⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    apply congrArg σ
    apply Fin.ext
    dsimp only [doublePos, i]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hp)

/-- Membership of an arbitrary label is parity of its inverse position. -/
lemma mem_baseForward_symm {σ : Equiv.Perm (Fin m)} {j : Fin m} :
    j ∈ baseForward σ ↔ (σ.symm j).val % 2 = 0 := by
  have h := mem_baseForward (σ := σ) (p := σ.symm j)
  simpa only [Equiv.apply_symm_apply] using h

/-- The base forward set has exactly `(m + 1) / 2` labels. -/
lemma card_baseForward (σ : Equiv.Perm (Fin m)) :
    (baseForward σ).card = (m + 1) / 2 := by
  unfold baseForward
  rw [Finset.card_image_of_injective Finset.univ
    (fun _i _j hij => doublePos_injective m (σ.injective hij))]
  exact Finset.card_univ.trans (Fintype.card_fin _)

/-- If a forward label occurs strictly between `j` and `j'`, then its presence
strictly increases the gap counter from `j` to `j'`. -/
lemma before_lt_of_between {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    {j j' : Fin m} (k : Fin m)
    (hjk : (σ.symm j).val < k.val) (hkj' : k.val < (σ.symm j').val)
    (hk : σ k ∈ U) : before U σ j < before U σ j' := by
  unfold before
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans (lt_trans hx.2 hjk) hkj'⟩
  · intro heq
    have hx : σ k ∈ U.filter (fun u =>
        (σ.symm u).val < (σ.symm j').val) := by
      simp only [Finset.mem_filter, Equiv.symm_apply_apply]
      exact ⟨hk, hkj'⟩
    rw [← heq] at hx
    simp only [Finset.mem_filter, Equiv.symm_apply_apply] at hx
    exact Nat.lt_asymm hjk hx.2

/-- Between two distinct non-base positions there is a base position.  Hence
the base gap counter strictly increases with the inverse word position. -/
lemma before_baseForward_lt {σ : Equiv.Perm (Fin m)} {j j' : Fin m}
    (hj : j ∉ baseForward σ) (hj' : j' ∉ baseForward σ)
    (hpos : (σ.symm j).val < (σ.symm j').val) :
    before (baseForward σ) σ j < before (baseForward σ) σ j' := by
  have hjmod : (σ.symm j).val % 2 ≠ 0 := by
    intro hmod
    exact hj (mem_baseForward_symm.mpr hmod)
  have hj'mod : (σ.symm j').val % 2 ≠ 0 := by
    intro hmod
    exact hj' (mem_baseForward_symm.mpr hmod)
  let k : Fin m := ⟨(σ.symm j).val + 1, by omega⟩
  have hjk : (σ.symm j).val < k.val := by
    dsimp only [k]
    exact Nat.lt_succ_self _
  have hneq : (σ.symm j).val + 1 ≠ (σ.symm j').val := by
    intro heq
    have hmod : (σ.symm j').val % 2 = 0 := by omega
    exact hj'mod hmod
  have hkj' : k.val < (σ.symm j').val := by
    dsimp only [k]
    exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hpos) hneq
  have hk : σ k ∈ baseForward σ := by
    apply mem_baseForward.mpr
    dsimp only [k]
    have hodd : (σ.symm j).val % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (σ.symm j).val with h | h
      · exact absurd h hjmod
      · exact h
    rw [Nat.add_mod, hodd]
  exact before_lt_of_between k hjk hkj' hk

/-- The base gap counter is injective outside the base forward set. -/
lemma before_baseForward_injective {σ : Equiv.Perm (Fin m)}
    {j j' : Fin m} (hj : j ∉ baseForward σ) (hj' : j' ∉ baseForward σ)
    (heq : before (baseForward σ) σ j = before (baseForward σ) σ j') :
    j = j' := by
  rcases lt_trichotomy (σ.symm j).val (σ.symm j').val with hlt | heqpos | hgt
  · have hbefore := before_baseForward_lt hj hj' hlt
    exact (Nat.ne_of_lt hbefore heq).elim
  · have hsymm : σ.symm j = σ.symm j' := Fin.ext heqpos
    exact σ.symm.injective hsymm
  · have hbefore := before_baseForward_lt hj' hj hgt
    exact (Nat.ne_of_gt hbefore heq).elim

/-- The base forward partition isolates its reference word. -/
lemma baseForward_isolates (σ : Equiv.Perm (Fin m)) :
    Isolates (baseForward σ) σ := by
  intro τ hblock
  symm
  apply sameBlock_eq_of_before_injective hblock
  intro j j' hj hj' heq
  exact before_baseForward_injective hj hj' heq

/-- Isolation passes to any finer partition. -/
lemma Isolates.mono {U V : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hUV : U ⊆ V) (hisol : Isolates U σ) : Isolates V σ := by
  intro τ hτ
  exact hisol τ (sameBlock_of_subset hUV hτ)

/-- Every cardinality between `(m + 1) / 2` and `m` admits a singleton cover. -/
theorem singletonCover_of_bounds (hlower : (m + 1) / 2 ≤ u) (hupper : u ≤ m) :
    SingletonCover m u := by
  intro σ
  have hcard : (baseForward σ).card ≤ u := by
    rw [card_baseForward]
    exact hlower
  have huα : u ≤ Fintype.card (Fin m) := by
    simpa only [Fintype.card_fin] using hupper
  obtain ⟨U, hbaseU, hUcard⟩ :=
    Finset.exists_superset_card_eq hcard huα
  exact ⟨U, hUcard, (baseForward_isolates σ).mono hbaseU⟩

/-- In the source range, `min (d - 1) m` is an admissible singleton-cover
size.  This also handles dimensions larger than the minimal source one. -/
theorem singletonCover_source (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) : SingletonCover m (min (d - 1) m) := by
  have hceil : (m + 1) / 2 ≤ d - 1 := by omega
  have hmceil : (m + 1) / 2 ≤ m := by omega
  apply singletonCover_of_bounds
  · exact le_min hceil hmceil
  · exact min_le_right _ _

end Zpd.PaperM2.PartitionKernel
