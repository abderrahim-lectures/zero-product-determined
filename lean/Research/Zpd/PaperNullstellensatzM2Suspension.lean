import Research.Zpd.PaperNullstellensatzM2SourceReduction
import Research.Zpd.PaperNullstellensatzM2BlockAscent

/-!
# Right suspension of multilinear coefficient vectors

This file appends one variable on the right.  The permutation decomposition is
based at `Fin.last m`, so the appended word is exactly the old word followed by
the new label.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.Suspension

universe u

/-- Decompose a permutation according to where it sends the last label. -/
noncomputable def lastDecomp (m : ℕ) :
    Equiv.Perm (Fin (m + 1)) ≃ Fin (m + 1) × Equiv.Perm (Fin m) :=
  ((Equiv.permCongr (finSuccEquivLast (n := m))).trans
      Equiv.Perm.decomposeOption).trans
    (Equiv.prodCongr finSuccEquivLast.symm (Equiv.refl _))

/-- Extend a permutation by fixing the new last label. -/
noncomputable def lastEmbed {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  (lastDecomp m).symm (Fin.last m, σ)

/-- Forget the fixed last label in the permutation decomposition. -/
noncomputable def lastRestrict {m : ℕ} (τ : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin m) :=
  ((lastDecomp m) τ).2

/-- Extend coefficients by zero outside words ending in the new last label. -/
noncomputable def suspendRight {F : Type*} [Field F] {m : ℕ}
    (f : Zpd.PaperM2.Pm F m) : Zpd.PaperM2.Pm F (m + 1) :=
  fun τ => if τ (Fin.last m) = Fin.last m then f (lastRestrict τ) else 0

/-- The extension really does fix the last label. -/
lemma lastEmbed_apply_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    lastEmbed σ (Fin.last m) = Fin.last m := by
  simp [lastEmbed, lastDecomp]

/-- On old positions, the extension applies the old permutation and embeds the
result among the old labels. -/
lemma lastEmbed_apply_castSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    lastEmbed σ i.castSucc = (σ i).castSucc := by
  simp [lastEmbed, lastDecomp]

/-- Restriction undoes extension. -/
lemma lastRestrict_lastEmbed {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    lastRestrict (lastEmbed σ) = σ := by
  simp [lastRestrict, lastEmbed]

/-- The coefficient at an extended word is the original coefficient. -/
lemma suspendRight_lastEmbed {F : Type*} [Field F] {m : ℕ}
    (f : Zpd.PaperM2.Pm F m) (σ : Equiv.Perm (Fin m)) :
    suspendRight f (lastEmbed σ) = f σ := by
  rw [suspendRight, lastEmbed_apply_last, ite_eq_left rfl, lastRestrict_lastEmbed]

/-- A pair in the last-label decomposition encodes where the last label is
sent. -/
lemma lastDecomp_symm_apply_last {m : ℕ} (p : Fin (m + 1))
    (σ : Equiv.Perm (Fin m)) :
    ((lastDecomp m).symm (p, σ)) (Fin.last m) = p := by
  simp [lastDecomp]

/-- Suspended coefficients in the product decomposition are nonzero only in
the slice indexed by the last label itself. -/
lemma suspendRight_lastDecomp_symm {F : Type*} [Field F] {m : ℕ}
    (f : Zpd.PaperM2.Pm F m) (p : Fin (m + 1)) (σ : Equiv.Perm (Fin m)) :
    suspendRight f ((lastDecomp m).symm (p, σ)) =
      if p = Fin.last m then f σ else 0 := by
  by_cases hp : p = Fin.last m
  · subst p
    change suspendRight f (lastEmbed σ) = if Fin.last m = Fin.last m then f σ else 0
    rw [ite_eq_left rfl, suspendRight_lastEmbed]
  · rw [suspendRight, lastDecomp_symm_apply_last, ite_eq_right hp, ite_eq_right hp]

/-- List products agree with `wordProd` in every monoid. -/
lemma listProd_eq_wordProd {α : Type*} [Monoid α] (m : ℕ) (x : Fin m → α) :
    (List.ofFn x).prod = wordProd m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.ofFn_succ]
      simp only [List.prod_cons]
      rw [wordProd_succ]
      congr 1
      exact ih (fun i => x i.succ)

/-- Evaluation of an extended word is the old word product followed by the
new last matrix. -/
lemma wordEvalPm_lastEmbed (F : Type*) [Field F] (m d : ℕ)
    (σ : Equiv.Perm (Fin m)) (x : Fin (m + 1) → Matrix (Fin d) (Fin d) F) :
    wordEvalPm F (m + 1) d (lastEmbed σ) x =
      wordEvalPm F m d σ (fun i => x i.castSucc) * x (Fin.last m) := by
  unfold wordEvalPm
  rw [← listProd_eq_wordProd, List.ofFn_succ']
  simp only [List.prod_concat]
  rw [listProd_eq_wordProd]
  congr 1
  · apply congrArg
    funext i
    rw [lastEmbed_apply_castSucc]
  · rw [lastEmbed_apply_last]

/-- Evaluation of a right-suspended polynomial factors through evaluation of
the original polynomial. -/
lemma evalPm_suspendRight (F : Type*) [Field F] (m d : ℕ)
    (f : Zpd.PaperM2.Pm F m) (x : Fin (m + 1) → Matrix (Fin d) (Fin d) F) :
    evalPm F (m + 1) d (suspendRight f) x =
      evalPm F m d f (fun i => x i.castSucc) * x (Fin.last m) := by
  unfold evalPm
  calc
    (∑ τ : Equiv.Perm (Fin (m + 1)), suspendRight f τ • wordEvalPm F (m + 1) d τ x) =
        ∑ p : Fin (m + 1) × Equiv.Perm (Fin m),
          suspendRight f ((lastDecomp m).symm p) •
            wordEvalPm F (m + 1) d ((lastDecomp m).symm p) x := by
      exact (Equiv.sum_comp (lastDecomp m).symm
        (fun τ => suspendRight f τ • wordEvalPm F (m + 1) d τ x)).symm
    _ = ∑ p : Fin (m + 1), ∑ σ : Equiv.Perm (Fin m),
          suspendRight f ((lastDecomp m).symm (p, σ)) •
            wordEvalPm F (m + 1) d ((lastDecomp m).symm (p, σ)) x := by
      rw [Fintype.sum_prod_type]
    _ = ∑ p : Fin (m + 1), ∑ σ : Equiv.Perm (Fin m),
          if p = Fin.last m then
            f σ • (wordEvalPm F m d σ (fun i => x i.castSucc) * x (Fin.last m))
          else 0 := by
      apply Finset.sum_congr rfl
      intro p _hp
      apply Finset.sum_congr rfl
      intro σ _hσ
      by_cases hp : p = Fin.last m
      · subst p
        change suspendRight f (lastEmbed σ) • wordEvalPm F (m + 1) d (lastEmbed σ) x = _
        rw [suspendRight_lastEmbed, wordEvalPm_lastEmbed]
        exact (ite_eq_left rfl).symm
      · rw [suspendRight_lastDecomp_symm, ite_eq_right hp, zero_smul, ite_eq_right hp]
    _ = ∑ σ : Equiv.Perm (Fin m),
          f σ • (wordEvalPm F m d σ (fun i => x i.castSucc) * x (Fin.last m)) := by
      rw [Finset.sum_eq_single (Fin.last m)]
      · apply Finset.sum_congr rfl
        intro σ _hσ
        exact ite_eq_left rfl
      · intro p _hp hne
        simp only [ite_eq_right hne, Finset.sum_const_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ (Fin.last m)))
    _ = (∑ σ : Equiv.Perm (Fin m), f σ • wordEvalPm F m d σ (fun i => x i.castSucc)) *
          x (Fin.last m) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ _hσ
      rw [smul_mul_assoc]

/-- The inverse of an extended permutation preserves old positions. -/
lemma lastEmbed_symm_castSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (lastEmbed σ).symm i.castSucc = (σ.symm i).castSucc := by
  apply (lastEmbed σ).injective
  simp only [Equiv.apply_symm_apply, lastEmbed_apply_castSucc]

/-- The inverse of an extended permutation fixes the last position. -/
lemma lastEmbed_symm_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (lastEmbed σ).symm (Fin.last m) = Fin.last m := by
  apply (lastEmbed σ).injective
  simp only [Equiv.apply_symm_apply, lastEmbed_apply_last]

/-- Old labels retained by a lifted staircase partition. -/
noncomputable def unlast {m : ℕ} (U : Finset (Fin (m + 1))) : Finset (Fin m) :=
  U.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn

/-- Membership in `unlast` is just membership after `castSucc`. -/
lemma mem_unlast {m : ℕ} {U : Finset (Fin (m + 1))} {i : Fin m} :
    i ∈ unlast U ↔ i.castSucc ∈ U := by
  exact Finset.mem_preimage

/-- Gap counts for an old outside label are unchanged by right suspension. -/
lemma before_lastEmbed_castSucc {m : ℕ} (U : Finset (Fin (m + 1)))
    (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    PartitionKernel.before U (lastEmbed σ) j.castSucc =
      PartitionKernel.before (unlast U) σ j := by
  unfold PartitionKernel.before
  have hset :
      U.filter (fun u => ((lastEmbed σ).symm u).val < ((lastEmbed σ).symm j.castSucc).val) =
        ((unlast U).filter (fun u => (σ.symm u).val < (σ.symm j).val)).map
          Fin.castSuccEmb := by
    ext x
    cases x using Fin.lastCases with
    | last =>
        simp [lastEmbed_symm_last, lastEmbed_symm_castSucc, unlast]
    | cast i =>
        simp [lastEmbed_symm_castSucc, unlast]
  rw [hset, Finset.card_map]

/-- If the last label is outside `U`, its gap is all of `U`. -/
lemma before_lastEmbed_last {m : ℕ} {U : Finset (Fin (m + 1))}
    (hlast : Fin.last m ∉ U) (σ : Equiv.Perm (Fin m)) :
    PartitionKernel.before U (lastEmbed σ) (Fin.last m) = U.card := by
  unfold PartitionKernel.before
  congr 1
  apply Finset.filter_eq_self.mpr
  intro u hu
  have huLast : u ≠ Fin.last m := by
    intro h
    exact hlast (h ▸ hu)
  have hsymmLast : (lastEmbed σ).symm u ≠ Fin.last m := by
    intro h
    apply huLast
    have h' := congrArg (lastEmbed σ) h
    rw [Equiv.apply_symm_apply, lastEmbed_apply_last] at h'
    exact h'
  rw [lastEmbed_symm_last]
  exact Fin.val_lt_last hsymmLast

/-- Staircase blocks of appended words are exactly the old staircase blocks
for the old retained labels. -/
lemma sameBlock_lastEmbed_iff {m : ℕ} (U : Finset (Fin (m + 1)))
    (σ τ : Equiv.Perm (Fin m)) :
    PartitionKernel.SameBlock U (lastEmbed σ) (lastEmbed τ) ↔
      PartitionKernel.SameBlock (unlast U) σ τ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro u hu v hv
      have hu' : u.castSucc ∈ U := mem_unlast.mp hu
      have hv' : v.castSucc ∈ U := mem_unlast.mp hv
      have huv := h.1 u.castSucc hu' v.castSucc hv'
      simpa only [lastEmbed_symm_castSucc, Fin.val_castSucc] using huv
    · intro j hj
      have hj' : j.castSucc ∉ U := by
        intro hmem
        exact hj (mem_unlast.mpr hmem)
      have hb := h.2 j.castSucc hj'
      rw [before_lastEmbed_castSucc, before_lastEmbed_castSucc] at hb
      exact hb
  · intro h
    refine ⟨?_, ?_⟩
    · intro u hu v hv
      cases u using Fin.lastCases with
      | last =>
          cases v using Fin.lastCases with
          | last =>
              simp only [lastEmbed_symm_last, Fin.val_last, lt_self_iff_false]
          | cast v =>
              simp only [lastEmbed_symm_last, lastEmbed_symm_castSucc,
                Fin.val_last, Fin.val_castSucc,
                Nat.not_lt_of_ge (Nat.le_of_lt (σ.symm v).isLt),
                Nat.not_lt_of_ge (Nat.le_of_lt (τ.symm v).isLt)]
      | cast u =>
          cases v using Fin.lastCases with
          | last =>
              simp only [lastEmbed_symm_last, lastEmbed_symm_castSucc,
                Fin.val_last, Fin.val_castSucc, (σ.symm u).isLt, (τ.symm u).isLt,
                iff_self]
          | cast v =>
              have hu' : u ∈ unlast U := mem_unlast.mpr hu
              have hv' : v ∈ unlast U := mem_unlast.mpr hv
              have huv := h.1 u hu' v hv'
              simpa only [lastEmbed_symm_castSucc, Fin.val_castSucc] using huv
    · intro j hj
      cases j using Fin.lastCases with
      | last =>
          rw [before_lastEmbed_last hj, before_lastEmbed_last hj]
      | cast j =>
          have hj' : j ∉ unlast U := by
            intro hmem
            exact hj (mem_unlast.mp hmem)
          have hb := h.2 j hj'
          rw [before_lastEmbed_castSucc, before_lastEmbed_castSucc]
          exact hb

/-- The preimage has at most as many elements as the lifted partition. -/
lemma card_unlast_le {m : ℕ} (U : Finset (Fin (m + 1))) :
    (unlast U).card ≤ U.card := by
  apply Finset.card_le_card_of_injOn (fun i : Fin m => i.castSucc)
  · intro i hi
    exact mem_unlast.mp hi
  · intro i _hi j _hj hij
    exact Fin.castSucc_injective m hij

/-- Expand a suspended staircase block sum over old permutations. -/
lemma partSum_suspendRight {F : Type*} [Field F] {m : ℕ}
    (f : Zpd.PaperM2.Pm F m) (U : Finset (Fin (m + 1)))
    (τ : Equiv.Perm (Fin (m + 1))) :
    PartitionKernel.partSum (suspendRight f) U τ =
      ∑ σ : Equiv.Perm (Fin m),
        if PartitionKernel.SameBlock U τ (lastEmbed σ) then f σ else 0 := by
  unfold PartitionKernel.partSum
  rw [Finset.sum_filter]
  calc
    (∑ ρ : Equiv.Perm (Fin (m + 1)),
        if PartitionKernel.SameBlock U τ ρ then suspendRight f ρ else 0) =
        ∑ p : Fin (m + 1) × Equiv.Perm (Fin m),
          if PartitionKernel.SameBlock U τ ((lastDecomp m).symm p) then
            suspendRight f ((lastDecomp m).symm p)
          else 0 := by
      exact (Equiv.sum_comp (lastDecomp m).symm
        (fun ρ => if PartitionKernel.SameBlock U τ ρ then suspendRight f ρ else 0)).symm
    _ = ∑ p : Fin (m + 1), ∑ σ : Equiv.Perm (Fin m),
          if PartitionKernel.SameBlock U τ ((lastDecomp m).symm (p, σ)) then
            suspendRight f ((lastDecomp m).symm (p, σ))
          else 0 := by
      rw [Fintype.sum_prod_type]
    _ = ∑ p : Fin (m + 1), ∑ σ : Equiv.Perm (Fin m),
          if p = Fin.last m then
            (if PartitionKernel.SameBlock U τ (lastEmbed σ) then f σ else 0)
          else 0 := by
      apply Finset.sum_congr rfl
      intro p _hp
      apply Finset.sum_congr rfl
      intro σ _hσ
      by_cases hp : p = Fin.last m
      · subst p
        change (if PartitionKernel.SameBlock U τ (lastEmbed σ) then
            suspendRight f (lastEmbed σ) else 0) = _
        rw [suspendRight_lastEmbed, ite_eq_left rfl]
      · rw [suspendRight_lastDecomp_symm, ite_eq_right hp, ite_eq_right hp]
        split <;> rfl
    _ = ∑ σ : Equiv.Perm (Fin m),
          if PartitionKernel.SameBlock U τ (lastEmbed σ) then f σ else 0 := by
      rw [Finset.sum_eq_single (Fin.last m)]
      · apply Finset.sum_congr rfl
        intro σ _hσ
        exact ite_eq_left rfl
      · intro p _hp hne
        simp only [ite_eq_right hne, Finset.sum_const_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ (Fin.last m)))

/-- A suspended block containing an appended word is identified with the old
block sum at the preimage partition. -/
lemma partSum_suspendRight_eq_old {F : Type*} [Field F] {m : ℕ}
    (f : Zpd.PaperM2.Pm F m) (U : Finset (Fin (m + 1)))
    (τ : Equiv.Perm (Fin (m + 1))) (ρ₀ : Equiv.Perm (Fin m))
    (hblock : PartitionKernel.SameBlock U τ (lastEmbed ρ₀)) :
    PartitionKernel.partSum (suspendRight f) U τ =
      PartitionKernel.partSum f (unlast U) ρ₀ := by
  rw [partSum_suspendRight]
  unfold PartitionKernel.partSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _hσ
  have hiff : PartitionKernel.SameBlock U τ (lastEmbed σ) ↔
      PartitionKernel.SameBlock (unlast U) ρ₀ σ := by
    constructor
    · intro hτσ
      exact (sameBlock_lastEmbed_iff U ρ₀ σ).mp
        (PartitionKernel.sameBlock_trans
          (PartitionKernel.sameBlock_symm hblock) hτσ)
    · intro hold
      exact PartitionKernel.sameBlock_trans hblock
        ((sameBlock_lastEmbed_iff U ρ₀ σ).mpr hold)
  rw [hiff]

/-- Right suspension preserves staircase block proportionality with the same
constant at the preimage partition. -/
theorem partitionProp_suspendRight {F : Type*} [Field F] {m d : ℕ}
    {f g : Zpd.PaperM2.Pm F m}
    (hP : PartitionKernel.PartitionProp f g d) :
    PartitionKernel.PartitionProp (suspendRight f) (suspendRight g) d := by
  intro U hU
  obtain ⟨lam, hlam⟩ := hP (unlast U)
    (lt_of_le_of_lt (card_unlast_le U) hU)
  refine ⟨lam, ?_⟩
  intro τ
  by_cases hExists : ∃ ρ : Equiv.Perm (Fin m),
      PartitionKernel.SameBlock U τ (lastEmbed ρ)
  · obtain ⟨ρ, hρ⟩ := hExists
    rw [partSum_suspendRight_eq_old g U τ ρ hρ,
      partSum_suspendRight_eq_old f U τ ρ hρ]
    exact hlam ρ
  · have hzero : ∀ a : Zpd.PaperM2.Pm F m,
        PartitionKernel.partSum (suspendRight a) U τ = 0 := by
      intro a
      rw [partSum_suspendRight]
      apply Finset.sum_eq_zero
      intro σ _hσ
      rw [ite_eq_right]
      intro hblock
      exact hExists ⟨σ, hblock⟩
    rw [hzero g, hzero f, mul_zero]

/-- Right suspension preserves the total coefficient sum. -/
lemma sum_suspendRight {F : Type*} [Field F] {m : ℕ}
    (f : Zpd.PaperM2.Pm F m) :
    (∑ τ : Equiv.Perm (Fin (m + 1)), suspendRight f τ) = ∑ σ : Equiv.Perm (Fin m), f σ := by
  let τ₀ : Equiv.Perm (Fin (m + 1)) := lastEmbed 1
  calc
    (∑ τ : Equiv.Perm (Fin (m + 1)), suspendRight f τ) =
        PartitionKernel.partSum (suspendRight f) (∅ : Finset (Fin (m + 1))) τ₀ :=
      (StaircasePencil.partSum_empty (suspendRight f) τ₀).symm
    _ = ∑ σ : Equiv.Perm (Fin m),
          if PartitionKernel.SameBlock (∅ : Finset (Fin (m + 1))) τ₀ (lastEmbed σ)
          then f σ else 0 := partSum_suspendRight f ∅ τ₀
    _ = ∑ σ : Equiv.Perm (Fin m), f σ := by
      apply Finset.sum_congr rfl
      intro σ _hσ
      rw [ite_eq_left (StaircasePencil.sameBlock_empty τ₀ (lastEmbed σ))]

open Integration

/-- Middle connectivity one degree higher proves the zero-total residual
source property, without transporting matrix zero loci. -/
theorem zeroTotalSourceProperty_of_succ_middle {F : Type*} [Field F] {m d : ℕ}
    (hmid : Integration.SourceZeroTotalMiddleConnected F d (m + 1))
    (hd : 2 ≤ d) (_hm : 1 ≤ m) (hsource : m + 1 < 2 * d - 3) :
    Integration.ZeroTotalSourceProperty F d m := by
  intro f g hZ hf _hg
  have hP : PartitionKernel.PartitionProp f g d :=
    StaircasePencil.partitionProp_of_zeroLocus f g hZ
  have hP' : PartitionKernel.PartitionProp (suspendRight f) (suspendRight g) d :=
    partitionProp_suspendRight hP
  have hf' : (∑ τ : Equiv.Perm (Fin (m + 1)), suspendRight f τ) = 0 := by
    rw [sum_suspendRight]
    exact hf
  have hactiveSource : Integration.SourceZeroTotalActive F d (m + 1) :=
    Integration.sourceZeroTotalActive_of_sourceMiddle hmid
      (Integration.immediateDeletionProperty_of_gridDeletion F (m + 1))
  have hactive : PartitionKernel.ActiveConnected (suspendRight f) (min (d - 1) (m + 1)) :=
    hactiveSource hd (Nat.succ_pos m) hsource (suspendRight f) hf'
  have hu : min (d - 1) (m + 1) < d :=
    lt_of_le_of_lt (min_le_left (d - 1) (m + 1))
      (Nat.sub_lt (by omega) Nat.zero_lt_one)
  obtain ⟨lam, hlam⟩ := PartitionKernel.exists_smul_of_activeConnected hu
    (PartitionKernel.singletonCover_source hd (Nat.succ_pos m) hsource) hactive hP'
  refine ⟨lam, ?_⟩
  funext σ
  have hcoef := congrFun hlam (lastEmbed σ)
  simp only [Pi.smul_apply, smul_eq_mul] at hcoef
  rw [suspendRight_lastEmbed, suspendRight_lastEmbed] at hcoef
  simpa only [Pi.smul_apply, smul_eq_mul] using hcoef

/-- Middle connectivity only on the even source boundary `m = 2*d - 4`.
This is strictly smaller than the all-`(d,m)` residual predicate. -/
def EvenBoundaryMiddleConnected (F : Type*) [Field F] (d : ℕ) : Prop :=
  Integration.SourceZeroTotalMiddleConnected F d (2 * d - 4)

/-- Even-boundary middle connectivity proves the odd-boundary source theorem
at the same matrix size by right suspension. -/
theorem paper_thm_source_odd_of_evenBoundaryMiddle {F : Type*} [Field F] {d : ℕ}
    (hd : 3 ≤ d) (hmid : EvenBoundaryMiddleConnected F d) :
    Zpd.PaperM2.paper_thm_source_statement F d (2 * d - 5) := by
  have hdegree : 2 * d - 5 + 1 = 2 * d - 4 := by omega
  have hmid' : Integration.SourceZeroTotalMiddleConnected F d (2 * d - 5 + 1) := by
    rw [hdegree]
    exact hmid
  have hzero : Integration.ZeroTotalSourceProperty F d (2 * d - 5) :=
    zeroTotalSourceProperty_of_succ_middle hmid' (by omega) (by omega) (by omega)
  exact Integration.paper_thm_source_of_zeroTotal hzero

/-- The cited source theorem for every `(d,m)` follows from middle
connectivity on the even boundary alone.  The old block-ascent theorem handles
non-boundary dimensions, and right suspension discharges every odd boundary. -/
theorem paper_thm_source_of_evenBoundaryMiddle
    (heven : ∀ (F : Type u) [Field F] (d : ℕ), 2 ≤ d → EvenBoundaryMiddleConnected F d) :
    ∀ (F : Type u) [Field F] (d m : ℕ), Zpd.PaperM2.paper_thm_source_statement F d m := by
  apply Zpd.PaperM2.BlockAscent.paper_thm_source_of_boundary
  · intro F _instF d hd
    exact Integration.paper_thm_source_of_sourceMiddle_unconditional (heven F d hd)
  · intro F _instF d hd
    exact paper_thm_source_odd_of_evenBoundaryMiddle hd (heven F d (by omega))

end Zpd.PaperM2.Suspension
