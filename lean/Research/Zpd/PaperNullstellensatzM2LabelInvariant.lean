import Research.Zpd.PaperNullstellensatzM2SourceReduction

/-!
# Label-invariant synchronization for staircase partitions

This module proves a characteristic-free alternative to active-graph
connectivity on a group-invariant stratum.  The alternating group is transitive
on subsets of each fixed cardinality in degree at least three.  Consequently,
`PartitionProp` gives global proportionality for jointly even-invariant vectors;
these vectors are exactly the parity-constant vectors.
-/


open scoped BigOperators
open Classical


open Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.PartitionKernel

variable {m : ℕ} {F : Type*} [Field F]

/-- Inverse composition cancels a simultaneous relabelling. -/
lemma perm_symm_mul_apply (ρ σ : Equiv.Perm (Fin m)) (j : Fin m) :
    (ρ * σ).symm (ρ j) = σ.symm j := by
  rw [← Equiv.Perm.inv_def, mul_inv_rev]
  simp only [Equiv.Perm.mul_def, Equiv.trans_apply, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply]

/-- Relabelling preserves the ordered-gap count when the retained labels and
word are transformed together. -/
lemma before_labelMap (ρ σ : Equiv.Perm (Fin m)) (U : Finset (Fin m))
    (j : Fin m) :
    before (U.map ρ.toEmbedding) (ρ * σ) (ρ j) = before U σ j := by
  unfold before
  simp only [Finset.filter_map, Function.comp_apply, Equiv.coe_toEmbedding,
    perm_symm_mul_apply, Finset.card_map]

/-- Relabelling preserves staircase blocks. -/
lemma sameBlock_labelMap (ρ : Equiv.Perm (Fin m)) (U : Finset (Fin m))
    (σ τ : Equiv.Perm (Fin m)) :
    SameBlock (U.map ρ.toEmbedding) (ρ * σ) (ρ * τ) ↔ SameBlock U σ τ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro u hu v hv
      have huv := h.1 (ρ u) (Finset.mem_map_of_mem _ hu)
        (ρ v) (Finset.mem_map_of_mem _ hv)
      simpa only [Equiv.coe_toEmbedding, perm_symm_mul_apply] using huv
    · intro j hj
      have hjmap : ρ j ∉ U.map ρ.toEmbedding := by
        simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply] using hj
      have hblock := h.2 (ρ j) hjmap
      simpa only [before_labelMap] using hblock
  · rintro ⟨horder, hgap⟩
    refine ⟨?_, ?_⟩
    · intro u hu v hv
      rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_map.mp hv with ⟨v', hv', rfl⟩
      simpa only [Equiv.coe_toEmbedding, perm_symm_mul_apply] using horder u' hu' v' hv'
    · intro j hj
      have hpre : ρ.symm j ∉ U := by
        intro hmem
        apply hj
        simpa only [Finset.mem_map_equiv] using hmem
      have hblock := hgap (ρ.symm j) hpre
      rw [← Equiv.apply_symm_apply ρ j, before_labelMap, before_labelMap]
      exact hblock

end Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.PartitionKernel

variable {m : ℕ} {F : Type*} [Field F]

/-- Block sums are equivariant under simultaneous relabelling of the retained
subset and the base word. -/
lemma partSum_labelMap (ρ : Equiv.Perm (Fin m)) (U : Finset (Fin m))
    (α : Equiv.Perm (Fin m) → F) (σ : Equiv.Perm (Fin m)) :
    partSum α (U.map ρ.toEmbedding) (ρ * σ) =
      partSum (fun τ => α (ρ * τ)) U σ := by
  unfold partSum
  have hset :
      (Finset.univ.filter (fun η => SameBlock (U.map ρ.toEmbedding) (ρ * σ) η)) =
        (Finset.univ.filter (fun τ => SameBlock U σ τ)).map
          (Equiv.mulLeft ρ).toEmbedding := by
    ext η
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    constructor
    · intro hη
      have heq : η = ρ * ((Equiv.mulLeft ρ).symm η) :=
        ((Equiv.mulLeft ρ).apply_symm_apply η).symm
      rw [heq] at hη
      exact (sameBlock_labelMap ρ U σ _).mp hη
    · intro hη
      have hb := (sameBlock_labelMap ρ U σ ((Equiv.mulLeft ρ).symm η)).mpr hη
      have heq : ρ * ((Equiv.mulLeft ρ).symm η) = η :=
        (Equiv.mulLeft ρ).apply_symm_apply η
      rw [heq] at hb
      exact hb
  rw [hset, Finset.sum_map]
  rfl

end Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.PartitionKernel

variable {m u d : ℕ} {F : Type*} [Field F]
variable {G : Set (Equiv.Perm (Fin m))} {α β : Equiv.Perm (Fin m) → F}

/-- A coefficient vector is invariant under the left relabelling action of `G`. -/
def LabelInvariant (G : Set (Equiv.Perm (Fin m)))
    (α : Equiv.Perm (Fin m) → F) : Prop :=
  ∀ ρ ∈ G, ∀ σ, α (ρ * σ) = α σ

/-- `G` is transitive on retained subsets of the prescribed cardinality. -/
def LabelSetTransitive (G : Set (Equiv.Perm (Fin m))) (u : ℕ) : Prop :=
  ∀ U V : Finset (Fin m), U.card = u → V.card = u →
    ∃ ρ ∈ G, U.map ρ.toEmbedding = V

/-- Invariance simplifies the equivariant block-sum formula. -/
lemma partSum_labelMap_of_labelInvariant (hα : LabelInvariant G α)
    {ρ : Equiv.Perm (Fin m)} (hρ : ρ ∈ G) (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) :
    partSum α (U.map ρ.toEmbedding) (ρ * σ) = partSum α U σ := by
  have hfun : (fun τ => α (ρ * τ)) = α := by
    funext τ
    exact hα ρ hρ τ
  rw [partSum_labelMap, hfun]

/-- Any two partition scalars at the transitive level agree as soon as the
source partition is detected. -/
lemma lam_eq_of_labelSetTransitive
    (htrans : LabelSetTransitive G u) (hα : LabelInvariant G α)
    (hβ : LabelInvariant G β) {U V : Finset (Fin m)}
    (hUcard : U.card = u) (hVcard : V.card = u) (hUdet : Detected α U)
    {lamU lamV : F}
    (hU : ∀ σ, partSum β U σ = lamU * partSum α U σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) : lamU = lamV := by
  obtain ⟨ρ, hρG, hρUV⟩ := htrans U V hUcard hVcard
  have htransport : ∀ σ, partSum β U σ = lamV * partSum α U σ := by
    intro σ
    have hVσ := hV (ρ * σ)
    rw [← hρUV, partSum_labelMap_of_labelInvariant hβ hρG,
      partSum_labelMap_of_labelInvariant hα hρG] at hVσ
    exact hVσ
  obtain ⟨σ0, hσ0⟩ := hUdet
  have heq : lamU * partSum α U σ0 = lamV * partSum α U σ0 := by
    rw [← hU σ0, ← htransport σ0]
  exact mul_right_cancel₀ hσ0 heq

/-- Joint label invariance and subset transitivity replace active-graph
connectivity: all partition scalars coincide and a singleton cover gives the
coefficientwise conclusion. -/
theorem exists_smul_of_labelInvariant
    (hu : u < d) (hcover : SingletonCover m u)
    (htrans : LabelSetTransitive G u) (hα : LabelInvariant G α)
    (hβ : LabelInvariant G β) (hP : PartitionProp α β d) :
    ∃ lam : F, β = lam • α := by
  by_cases hzero : α = 0
  · subst α
    refine ⟨0, ?_⟩
    funext σ
    obtain ⟨U, hUcard, hUisol⟩ := hcover σ
    obtain ⟨lamU, hU⟩ := hP U (hUcard ▸ hu)
    have hσ := hU σ
    rw [partSum_of_singleton β hUisol, partSum_zero, mul_zero] at hσ
    simpa only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero] using hσ
  · have hnecoeff : ∃ σ, α σ ≠ 0 := by
      by_contra hn
      apply hzero
      funext σ
      by_contra hσ
      exact hn ⟨σ, hσ⟩
    obtain ⟨σ0, hσ0⟩ := hnecoeff
    obtain ⟨U0, hU0card, hU0isol⟩ := hcover σ0
    obtain ⟨lam0, hU0⟩ := hP U0 (hU0card ▸ hu)
    have hU0det : Detected α U0 := detected_of_isolates hU0isol hσ0
    refine ⟨lam0, ?_⟩
    funext σ
    obtain ⟨U, hUcard, hUisol⟩ := hcover σ
    obtain ⟨lamU, hU⟩ := hP U (hUcard ▸ hu)
    have hlam : lam0 = lamU :=
      lam_eq_of_labelSetTransitive htrans hα hβ hU0card hUcard hU0det hU0 hU
    have hσ := hU σ
    rw [partSum_of_singleton β hUisol, partSum_of_singleton α hUisol, ← hlam] at hσ
    simpa only [Pi.smul_apply, smul_eq_mul] using hσ

end Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.PartitionKernel

variable {m : ℕ} {F : Type*} [Field F]

/-- The even relabelling group. -/
def EvenLabelSet (m : ℕ) : Set (Equiv.Perm (Fin m)) :=
  {ρ | Equiv.Perm.sign ρ = 1}

/-- Invariance of coefficients under all even relabellings. -/
def EvenInvariant (α : Equiv.Perm (Fin m) → F) : Prop :=
  LabelInvariant (EvenLabelSet m) α

/-- Composition acts by successive maps on finite subsets. -/
lemma labelMap_mul (ρ τ : Equiv.Perm (Fin m)) (U : Finset (Fin m)) :
    U.map (ρ * τ).toEmbedding = (U.map τ.toEmbedding).map ρ.toEmbedding := by
  rw [Finset.map_map]
  rfl

/-- A transposition whose endpoints have the same membership status preserves
the subset. -/
lemma labelMap_swap_eq_self {U : Finset (Fin m)} {a b : Fin m}
    (hab : (a ∈ U ↔ b ∈ U)) :
    U.map (Equiv.swap a b).toEmbedding = U := by
  ext x
  simp only [Finset.mem_map_equiv, Equiv.symm_swap]
  by_cases hxa : x = a
  · subst x
    simpa only [Equiv.swap_apply_left] using hab.symm
  · by_cases hxb : x = b
    · subst x
      simpa only [Equiv.swap_apply_right] using hab
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- For `m ≥ 3`, even permutations are transitive on subsets of every fixed
cardinality.  An odd mapping is corrected by a transposition preserving the
source subset. -/
theorem evenLabelSetTransitive_of_three_le (hm : 3 ≤ m) (u : ℕ) :
    LabelSetTransitive (EvenLabelSet m) u := by
  intro U V hUcard hVcard
  obtain ⟨ρ, hρUV⟩ := Equiv.Perm.exists_map_finset_eq U V (hUcard.trans hVcard.symm)
  by_cases hUlarge : 1 < U.card
  · obtain ⟨a, haU, b, hbU, hab⟩ := Finset.one_lt_card.mp hUlarge
    by_cases hsign : Equiv.Perm.sign ρ = 1
    · exact ⟨ρ, hsign, hρUV⟩
    · have hsignneg : Equiv.Perm.sign ρ = -1 :=
        (Int.units_eq_one_or (Equiv.Perm.sign ρ)).resolve_left hsign
      refine ⟨ρ * Equiv.swap a b, ?_, ?_⟩
      · change Equiv.Perm.sign (ρ * Equiv.swap a b) = 1
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, hsignneg]
        simp only [neg_mul, one_mul, neg_neg]
      · rw [labelMap_mul, labelMap_swap_eq_self (iff_of_true haU hbU), hρUV]
  · have hcompl : 1 < Uᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      apply Nat.lt_sub_of_add_lt
      have hUle : U.card ≤ 1 := Nat.le_of_not_gt hUlarge
      have hsum : 1 + U.card ≤ 2 := Nat.add_le_add_left hUle 1
      exact hsum.trans_lt ((by norm_num : 2 < 3).trans_le hm)
    obtain ⟨a, haU, b, hbU, hab⟩ := Finset.one_lt_card.mp hcompl
    have ha : a ∉ U := by simpa only [Finset.mem_compl] using haU
    have hb : b ∉ U := by simpa only [Finset.mem_compl] using hbU
    by_cases hsign : Equiv.Perm.sign ρ = 1
    · exact ⟨ρ, hsign, hρUV⟩
    · have hsignneg : Equiv.Perm.sign ρ = -1 :=
        (Int.units_eq_one_or (Equiv.Perm.sign ρ)).resolve_left hsign
      refine ⟨ρ * Equiv.swap a b, ?_, ?_⟩
      · change Equiv.Perm.sign (ρ * Equiv.swap a b) = 1
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, hsignneg]
        simp only [neg_mul, one_mul, neg_neg]
      · rw [labelMap_mul, labelMap_swap_eq_self (iff_of_false ha hb), hρUV]

/-- The alternating-invariant stratum needs no connectivity hypothesis. -/
theorem exists_smul_of_evenInvariant
    {u d : ℕ} (hm : 3 ≤ m) (hu : u < d) (hcover : SingletonCover m u)
    {α β : Equiv.Perm (Fin m) → F}
    (hα : EvenInvariant α) (hβ : EvenInvariant β)
    (hP : PartitionProp α β d) : ∃ lam : F, β = lam • α := by
  exact exists_smul_of_labelInvariant hu hcover
    (evenLabelSetTransitive_of_three_le hm u) hα hβ hP

end Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.PartitionKernel

variable {m d : ℕ} {F : Type*} [Field F]

/-- A vector with one coefficient on even words and one on odd words. -/
def ParityConstant (α : Equiv.Perm (Fin m) → F) : Prop :=
  ∃ a b : F, ∀ σ, α σ = if Equiv.Perm.sign σ = 1 then a else b

omit [Field F] in
/-- Every parity-constant vector is invariant under even relabelling. -/
lemma evenInvariant_of_parityConstant {α : Equiv.Perm (Fin m) → F}
    (h : ParityConstant α) : EvenInvariant α := by
  obtain ⟨a, b, hα⟩ := h
  intro ρ hρ σ
  change Equiv.Perm.sign ρ = 1 at hρ
  rw [hα (ρ * σ), hα σ, Equiv.Perm.sign_mul, hρ, one_mul]

/-- Zero-locus inclusion gives proportionality on the joint
alternating-invariant stratum throughout the source range. -/
theorem exists_smul_of_zeroLocus_of_evenInvariant
    (hm : 3 ≤ m) (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    {f g : Equiv.Perm (Fin m) → F} (hf : EvenInvariant f)
    (hg : EvenInvariant g) (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g) :
    ∃ lam : F, g = lam • f := by
  have hm1 : 1 ≤ m := (by norm_num : 1 ≤ 3).trans hm
  have hu : min (d - 1) m < d :=
    lt_of_le_of_lt (min_le_left (d - 1) m)
      (Nat.sub_lt ((by norm_num : 0 < 2).trans_le hd) Nat.zero_lt_one)
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  exact exists_smul_of_evenInvariant hm hu
    (singletonCover_source hd hm1 hsource) hf hg hP

/-- In particular, parity-constant coefficient vectors are a closed zero-locus
stratum, with no characteristic or field-cardinality restriction. -/
theorem exists_smul_of_zeroLocus_of_parityConstant
    (hm : 3 ≤ m) (hd : 2 ≤ d) (hsource : m < 2 * d - 3)
    {f g : Equiv.Perm (Fin m) → F} (hf : ParityConstant f)
    (hg : ParityConstant g) (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g) :
    ∃ lam : F, g = lam • f := by
  exact exists_smul_of_zeroLocus_of_evenInvariant hm hd hsource
    (evenInvariant_of_parityConstant hf)
    (evenInvariant_of_parityConstant hg) hZ

end Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.PartitionKernel

variable {m : ℕ} {F : Type*} [Field F]

omit [Field F] in
/-- For `m ≥ 3`, even invariance is exactly the two-value parity-constant
condition. -/
theorem parityConstant_iff_evenInvariant (hm : 3 ≤ m)
    {α : Equiv.Perm (Fin m) → F} : ParityConstant α ↔ EvenInvariant α := by
  constructor
  · exact evenInvariant_of_parityConstant
  · intro hα
    let i : Fin m := ⟨0, (by norm_num : 0 < 3).trans_le hm⟩
    let j : Fin m := ⟨1, (by norm_num : 1 < 3).trans_le hm⟩
    have hij : i ≠ j := by
      intro h
      have hv : i.val = j.val := congrArg Fin.val h
      norm_num [i, j] at hv
    let τ : Equiv.Perm (Fin m) := Equiv.swap i j
    have hsignτ : Equiv.Perm.sign τ = -1 := by
      exact Equiv.Perm.sign_swap hij
    have hττ : τ * τ = 1 := by
      simp only [τ, Equiv.Perm.mul_def, Equiv.swap_swap, Equiv.Perm.one_def]
    refine ⟨α 1, α τ, ?_⟩
    intro σ
    by_cases hsign : Equiv.Perm.sign σ = 1
    · rw [ite_eq_left hsign]
      have h := hα σ hsign 1
      simpa only [mul_one] using h
    · rw [ite_eq_right hsign]
      have hsignneg : Equiv.Perm.sign σ = -1 :=
        (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left hsign
      have hsignρ : Equiv.Perm.sign (σ * τ) = 1 := by
        rw [Equiv.Perm.sign_mul, hsignneg, hsignτ]
        simp only [neg_mul, one_mul, neg_neg]
      have h := hα (σ * τ) hsignρ τ
      rw [mul_assoc, hττ, mul_one] at h
      exact h

end Zpd.PaperM2.PartitionKernel
