import Research.Zpd.PaperNullstellensatzM2TwoCycleScalarIntegration
import Research.Zpd.PaperNullstellensatzM2FixedTailJoin

/-!
# Two nondegenerate cycles with an arbitrary rigid fixed-label tail

The active part is the P142 ported two-cycle tuple.  A shifted `baseForward`
staircase starts at its terminal vertex.  Every staircase target is fresh, so
nonzero words split into an active prefix and a tail suffix.  The staircase
has exactly one survivor, and the active prefix is classified by the existing
identity/full/lens theorem.  No additional cycle or tail existence premise is
used.
-/

open scoped BigOperators
open Equiv Matrix
open Classical

set_option linter.unusedTactic false

namespace Zpd.PaperM2.TwoCycleFixedTail

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.LongJoin
open Zpd.PaperM2.SourceTranspositionJoin
open Zpd.PaperM2.TwoCycleJoin
open Zpd.PaperM2.StaircasePencil

noncomputable section

variable {F : Type*} [Field F]

/-- The terminal vertex of the standard two-cycle active block. -/
def activeTerminal (n₁ n₂ : ℕ) : ℕ := n₁ / 2 + 1 + n₂ / 2

/-- A positive rigid staircase forces its starting vertex to lie below `d`. -/
lemma activeTerminal_lt_of_tailDim {n₁ n₂ d r : ℕ}
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) :
    activeTerminal n₁ n₂ < d := by
  have hpos : 1 ≤ (r + 2) / 2 := by omega; done
  omega; done

/-- The tail dimension budget already supplies the active two-cycle source
range in matrix dimension `d+1`. -/
lemma active_sourceRange_of_tailDim {n₁ n₂ d r : ℕ}
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) :
    n₁ + n₂ < 2 * (d + 1) - 3 := by
  have hs := activeTerminal_lt_of_tailDim (n₁ := n₁) (n₂ := n₂) (r := r) hd
  unfold activeTerminal at hs
  omega; done

/-- Matrix units away from a vertex avoid it, in any matrix dimension. -/
lemma avoid_mu_any {D : ℕ} {a b c : Fin D} (hac : a ≠ c) (hbc : b ≠ c) :
    Avoid c (mu F D a b) := by
  constructor
  · intro j
    simp only [mu_apply]
    rw [ite_eq_right]
    intro h
    exact hac h.1
  · intro i
    simp only [mu_apply]
    rw [ite_eq_right]
    intro h
    exact hbc h.2

/-- The zero matrix avoids every vertex. -/
lemma avoid_zero_any {D : ℕ} (c : Fin D) :
    Avoid c (0 : Matrix (Fin D) (Fin D) F) := by
  constructor <;> intro i <;> rfl

/-- A single-cycle matrix avoids every vertex outside its vertex interval. -/
lemma avoid_singleCycle_of_notMem {n D : ℕ} (hn : 2 ≤ n)
    (v : ℕ → Fin D) (γ : F) (i : Fin n) {b : Fin D}
    (hb : b ∉ cycleVertices n v) :
    Avoid b (singleCycle n v γ i) := by
  constructor
  · intro j
    exact singleCycle_rowsWithin hn γ i b j hb
  · intro j
    exact singleCycle_colsWithin hn γ i j b hb

/-- A ported cycle avoids a vertex outside both its own interval and its
rectangular entry vertex. -/
lemma avoid_portedSingleCycle_of_notMem {n D : ℕ} (hn : 2 ≤ n)
    (v : ℕ → Fin D) (γ : F) (entry : Fin D) (i : Fin n) {b : Fin D}
    (hb : b ∉ cycleVertices n v) (hentry : b ≠ entry) :
    Avoid b (portedSingleCycle n v γ entry i) := by
  have hv0 : v 0 ≠ b := by
    intro heq
    apply hb
    rw [← heq]
    exact mem_cycleVertices (Nat.zero_le _)
  unfold portedSingleCycle
  apply avoid_add
  · apply avoid_add
    · exact avoid_singleCycle_of_notMem hn v γ i hb
    · split_ifs
      · exact avoid_mu_any hentry.symm hv0
      · exact avoid_zero_any b
  · split_ifs
    · apply avoid_smul
      exact avoid_mu_any hentry.symm hv0
    · exact avoid_zero_any b

/-- A natural-path vertex at or before the active terminal cannot equal a
staircase target, whose index is strictly larger. -/
lemma vertex_ne_tailTgt_of_le {n₁ n₂ d r k : ℕ}
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d)
    (hk : k ≤ activeTerminal n₁ n₂) (i : Fin (r + 1)) :
    vertex (d := d + 1) (Nat.succ_pos d) k ≠
      tailTgt (activeTerminal n₁ n₂) d r hd i := by
  have hafter := one_le_after_tailU r i
  have hkd : k < d + 1 := by
    have hle : k ≤ d := hk.trans (Nat.le_trans (Nat.le_add_right _ _) hd)
    exact Nat.lt_succ_of_le hle
  intro heq
  have hval := congrArg Fin.val heq
  change k % (d + 1) = activeTerminal n₁ n₂ + after (tailU r) 1 i at hval
  rw [Nat.mod_eq_of_lt hkd] at hval
  have hcontra : k ≠ activeTerminal n₁ n₂ + after (tailU r) 1 i := by
    omega; done
  exact hcontra hval

/-- No staircase target belongs to the first active vertex interval. -/
lemma tailTgt_notMem_cycleVertices_one {n₁ n₂ d r : ℕ}
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) (i : Fin (r + 1)) :
    tailTgt (activeTerminal n₁ n₂) d r hd i ∉
      cycleVertices n₁ (vertex (Nat.succ_pos d)) := by
  intro hmem
  obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmem
  have hklt : k < n₁ / 2 + 1 := Finset.mem_range.mp hk
  have hkle : k ≤ activeTerminal n₁ n₂ := by
    unfold activeTerminal
    omega; done
  exact vertex_ne_tailTgt_of_le hd hkle i heq

/-- No staircase target belongs to the second active vertex interval. -/
lemma tailTgt_notMem_cycleVertices_two {n₁ n₂ d r : ℕ}
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) (i : Fin (r + 1)) :
    tailTgt (activeTerminal n₁ n₂) d r hd i ∉
      cycleVertices n₂ (fun k => vertex (Nat.succ_pos d) (n₁ / 2 + 1 + k)) := by
  intro hmem
  obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hmem
  have hklt : k < n₂ / 2 + 1 := Finset.mem_range.mp hk
  have hkle : n₁ / 2 + 1 + k ≤ activeTerminal n₁ n₂ := by
    unfold activeTerminal
    omega; done
  exact vertex_ne_tailTgt_of_le hd hkle i heq

/-- Every matrix in the standard active two-cycle tuple avoids every target
of the shifted tail staircase. -/
lemma avoid_standardTwoCycleTuple_tailTgt {n₁ n₂ d r : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d)
    (γ₁ γ₂ : F) (a : Fin (n₁ + n₂)) (i : Fin (r + 1)) :
    Avoid (tailTgt (activeTerminal n₁ n₂) d r hd i)
      (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) (d := d + 1)
        (Nat.succ_pos d) γ₁ γ₂ a) := by
  have hb₁ := tailTgt_notMem_cycleVertices_one (n₁ := n₁) (n₂ := n₂) hd i
  have hb₂ := tailTgt_notMem_cycleVertices_two (n₁ := n₁) (n₂ := n₂) hd i
  have hbentry : tailTgt (activeTerminal n₁ n₂) d r hd i ≠
      vertex (Nat.succ_pos d) (n₁ / 2) := by
    have hle : n₁ / 2 ≤ activeTerminal n₁ n₂ := by
      unfold activeTerminal
      omega; done
    exact (vertex_ne_tailTgt_of_le hd hle i).symm
  unfold standardTwoCycleTuple twoBlockTuple LongJoin.blockMatrix
  generalize finSumFinEquiv.symm a = z
  cases z with
  | inl x =>
      exact avoid_singleCycle_of_notMem (two_le_of_three_le hn₁) _ _ x hb₁
  | inr y =>
      exact avoid_portedSingleCycle_of_notMem (two_le_of_three_le hn₂) _ _ _ y hb₂ hbentry

/-- The active two-cycle tuple followed by the rigid staircase tail. -/
def twoCycleTailTuple {n₁ n₂ d r : ℕ}
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) (γ₁ γ₂ : F) :
    Fin (n₁ + n₂ + (r + 1)) → Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  twoBlockTuple
    (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) (d := d + 1)
      (Nat.succ_pos d) γ₁ γ₂)
    (tailMatrix (activeTerminal n₁ n₂) d r hd)

/-- A list product along `List.ofFn` is ordinary permutation evaluation. -/
lemma listProd_ofFn_eq_wordEvalPm {n D : ℕ}
    (x : Fin n → Matrix (Fin D) (Fin D) F) (ρ : Equiv.Perm (Fin n)) :
    ((List.ofFn ρ).map x).prod = wordEvalPm F n D ρ x := by
  unfold wordEvalPm
  rw [← TwoCycleJoin.listProd_ofFn_eq_wordProd, List.map_ofFn]
  rfl

/-- Convert a permutation of `finRange` to the value list of a group
permutation.  The proof passes through the canonical natural-label API. -/
lemma exists_perm_of_perm_finRange {n : ℕ} {P : List (Fin n)}
    (hP : P.Perm (List.finRange n)) :
    ∃ ρ : Equiv.Perm (Fin n), P = List.ofFn ρ := by
  have hPnodup : P.Nodup := hP.nodup_iff.mpr (List.nodup_finRange n)
  have hcomplete : Complete n (P.map Fin.val) := by
    constructor
    · apply hPnodup.map_on
      intro a ha b hb hab
      exact Fin.ext hab
    · intro i
      constructor
      · intro hi
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
        exact a.isLt
      · intro hi
        let a : Fin n := ⟨i, hi⟩
        have haP : a ∈ P := hP.mem_iff.mpr (List.mem_finRange a)
        exact List.mem_map.mpr ⟨a, haP, rfl⟩
  obtain ⟨ρ, hρ⟩ := hcomplete.exists_perm
  refine ⟨ρ, ?_⟩
  apply (List.map_injective_iff.mpr Fin.val_injective)
  simpa only [List.map_ofFn, Function.comp_def] using hρ

/-- **Ordered classification with a fixed tail.**  Every nonzero evaluation
is an aligned identity/full/lens choice on each cycle, with the tail fixed to
the identity permutation. -/
theorem exists_aligned_cycles_of_twoCycleTail_wordEval_ne_zero
    {n₁ n₂ d r : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) (γ₁ γ₂ : F)
    (σ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))))
    (hprod : wordEvalPm F (n₁ + n₂ + (r + 1)) (d + 1) σ
      (twoCycleTailTuple hd γ₁ γ₂) ≠ 0) :
    ∃ (p : Equiv.Perm (Fin n₁)) (q : Equiv.Perm (Fin n₂)),
      σ = alignedPerm (alignedPerm p q) 1 ∧
      JoinDistance.CycleLensChoice (localFullCycle n₁) p ∧
      JoinDistance.CycleLensChoice (localFullCycle n₂) q := by
  rw [twoCycleTailTuple, wordEvalPm_twoBlockTuple] at hprod
  let b : Fin (r + 1) → Fin (d + 1) := tailTgt (activeTerminal n₁ n₂) d r hd
  have hOld : ∀ a, Sum.inl a ∈
      (List.ofFn fun i => finSumFinEquiv.symm (σ i)) → ∀ c,
      Avoid (b c) (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) (d := d + 1)
        (Nat.succ_pos d) γ₁ γ₂ a) := by
    intro a ha c
    exact avoid_standardTwoCycleTuple_tailTgt hn₁ hn₂ hd γ₁ γ₂ a c
  have hNew : ∀ c, ColumnSupport (b c) (tailMatrix (F := F)
      (activeTerminal n₁ n₂) d r hd c) := by
    intro c
    exact columnSupport_mu _ _
  obtain ⟨P, N, hsplit, hproduct⟩ :=
    exists_old_prefix_new_suffix_of_columnSupport_family hOld hNew hprod
  have hw := Equiv.Perm.ofFn_comp_perm σ
    (finSumFinEquiv.symm : Fin (n₁ + n₂ + (r + 1)) → Fin (n₁ + n₂) ⊕ Fin (r + 1))
  obtain ⟨hPperm, hNperm⟩ := perm_of_ordered_split_sum hsplit hw
  obtain ⟨ρ, hρ⟩ := exists_perm_of_perm_finRange hPperm
  obtain ⟨τ, hτ⟩ := exists_perm_of_perm_finRange hNperm
  have hfactor :
      (P.map (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) (d := d + 1)
        (Nat.succ_pos d) γ₁ γ₂)).prod *
        (N.map (tailMatrix (activeTerminal n₁ n₂) d r hd)).prod ≠ 0 := by
    rw [← hproduct]
    exact hprod
  have hPprod : (P.map (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) (d := d + 1)
      (Nat.succ_pos d) γ₁ γ₂)).prod ≠ 0 := by
    intro hzero
    apply hfactor
    rw [hzero, zero_mul]
  have hNprod : (N.map (tailMatrix (F := F)
      (activeTerminal n₁ n₂) d r hd)).prod ≠ 0 := by
    intro hzero
    apply hfactor
    rw [hzero, mul_zero]
  have hPword : (P.map (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) (d := d + 1)
      (Nat.succ_pos d) γ₁ γ₂)).prod =
      wordEvalPm F (n₁ + n₂) (d + 1) ρ
        (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) (d := d + 1)
          (Nat.succ_pos d) γ₁ γ₂) := by
    rw [hρ]
    exact listProd_ofFn_eq_wordEvalPm _ _
  have hNword : (N.map (tailMatrix (F := F)
      (activeTerminal n₁ n₂) d r hd)).prod =
      wordEvalPm F (r + 1) (d + 1) τ
        (tailMatrix (activeTerminal n₁ n₂) d r hd) := by
    rw [hτ]
    exact listProd_ofFn_eq_wordEvalPm _ _
  rw [hPword] at hPprod
  rw [hNword] at hNprod
  have hτeq : τ = 1 := by
    by_contra hne
    have heval := wordEvalPm_tailMatrix (F := F)
      (activeTerminal n₁ n₂) d r hd τ
    rw [ite_eq_right hne] at heval
    exact hNprod heval
  have hm := active_sourceRange_of_tailDim (n₁ := n₁) (n₂ := n₂) (r := r) hd
  obtain ⟨P₁, N₁, hsplitActive, hPclass, hNclass⟩ :=
    exists_local_words_standardTwoCycle_wordEvalPm
      (two_le_of_three_le hn₁) hn₂ γ₁ γ₂ hm ρ hPprod
  obtain ⟨p, hP₁, hchoiceP⟩ := exists_perm_cycleLensChoice_of_local_word hn₁ hPclass
  obtain ⟨q, hN₁, hchoiceQ⟩ := exists_perm_cycleLensChoice_of_local_word hn₂ hNclass
  have hρeq : ρ = alignedPerm p q := eq_alignedPerm_of_ordered_split hsplitActive hP₁ hN₁
  have hσeq : σ = alignedPerm ρ τ := eq_alignedPerm_of_ordered_split hsplit hρ hτ
  refine ⟨p, q, ?_, hchoiceP, hchoiceQ⟩
  rw [hτeq, hρeq] at hσeq
  exact hσeq

end

end Zpd.PaperM2.TwoCycleFixedTail


namespace Zpd.PaperM2.TwoCycleFixedTail

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.LongJoin
open Zpd.PaperM2.SourceTranspositionJoin
open Zpd.PaperM2.TwoCycleJoin
open Zpd.PaperM2.StaircasePencil

noncomputable section

variable {F : Type*} [Field F]

/-- Extension along an embedding preserves disjointness of permutations. -/
lemma liftPerm_disjoint_of_disjoint {ι : Type*} [Fintype ι] {m : ℕ}
    (e : ι ↪ Fin m) {p q : Equiv.Perm ι}
    (hdisjoint : Equiv.Perm.Disjoint p q) :
    Equiv.Perm.Disjoint (liftPerm e p) (liftPerm e q) := by
  intro z
  by_cases hz : z ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hz
    rcases hdisjoint x with hp | hq
    · apply Or.inl
      rw [liftPerm_apply_image, hp]
    · apply Or.inr
      rw [liftPerm_apply_image, hq]
  · exact Or.inl (liftPerm_apply_notMem e p hz)

/-- The product of two aligned cycles with an identity tail is the product of
their two twice-lifted permutations. -/
lemma alignedPerm_nested_eq_lift_mul {n₁ n₂ r : ℕ}
    (p : Equiv.Perm (Fin n₁)) (q : Equiv.Perm (Fin n₂)) :
    alignedPerm (alignedPerm p q) (1 : Equiv.Perm (Fin (r + 1))) =
      liftPerm (leftLabelEmb (n₁ := n₁ + n₂) (n₂ := r + 1))
          (liftPerm (leftLabelEmb (n₁ := n₁) (n₂ := n₂)) p) *
        liftPerm (leftLabelEmb (n₁ := n₁ + n₂) (n₂ := r + 1))
          (liftPerm (rightLabelEmb (n₁ := n₁) (n₂ := n₂)) q) := by
  rw [alignedPerm_eq_lift_mul, alignedPerm_eq_lift_mul, liftPerm_mul,
    liftPerm_one, mul_one]

/-- The full two-cycle permutation, extended by the identity on the tail. -/
def twoCycleTailFull {n₁ n₂ r : ℕ} : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))) :=
  alignedPerm (twoCycleFull (n₁ := n₁) (n₂ := n₂)) 1

/-- The full endpoint is not the identity when the first cycle is
nondegenerate. -/
lemma twoCycleTailFull_ne_one {n₁ n₂ r : ℕ} (hn₁ : 3 ≤ n₁) :
    twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r) ≠ 1 := by
  intro heq
  have heq' : alignedPerm (twoCycleFull (n₁ := n₁) (n₂ := n₂))
      (1 : Equiv.Perm (Fin (r + 1))) = alignedPerm 1 1 := by
    rw [alignedPerm_one_one]
    exact heq
  have hpair : ((twoCycleFull (n₁ := n₁) (n₂ := n₂),
      (1 : Equiv.Perm (Fin (r + 1)))) :
      Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (r + 1))) = (1, 1) :=
    alignedPerm_injective heq'
  have hfull : twoCycleFull (n₁ := n₁) (n₂ := n₂) = 1 := congrArg Prod.fst hpair
  exact twoCycleFull_ne_one hn₁ hfull

/-- **Fixed-tail minimal-pair support exclusion.**  Every nonendpoint aligned
identity/full/lens choice has source coefficient zero. -/
theorem eq_zero_of_minimal_scalar_pair_twoCycleTail_aligned
    {n₁ n₂ r : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (α lam : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) ≠ 0)
    (hst : lam 1 ≠ lam (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank
          (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) ≤
            JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    {g₁ : Equiv.Perm (Fin n₁)} {g₂ : Equiv.Perm (Fin n₂)}
    (hchoice₁ : JoinDistance.CycleLensChoice (localFullCycle n₁) g₁)
    (hchoice₂ : JoinDistance.CycleLensChoice (localFullCycle n₂) g₂)
    (hnonid : alignedPerm (alignedPerm g₁ g₂) (1 : Equiv.Perm (Fin (r + 1))) ≠ 1)
    (hnonfull : alignedPerm (alignedPerm g₁ g₂) (1 : Equiv.Perm (Fin (r + 1))) ≠
      twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) :
    α (alignedPerm (alignedPerm g₁ g₂) (1 : Equiv.Perm (Fin (r + 1)))) = 0 := by
  let e₁ : Fin n₁ ↪ Fin (n₁ + n₂) := leftLabelEmb
  let e₂ : Fin n₂ ↪ Fin (n₁ + n₂) := rightLabelEmb
  let eL : Fin (n₁ + n₂) ↪ Fin (n₁ + n₂ + (r + 1)) := leftLabelEmb
  let c₁ : Equiv.Perm (Fin n₁) := localFullCycle n₁
  let c₂ : Equiv.Perm (Fin n₂) := localFullCycle n₂
  let L : List (Equiv.Perm (Fin (n₁ + n₂ + (r + 1))) ×
      Equiv.Perm (Fin (n₁ + n₂ + (r + 1)))) :=
    [(liftPerm eL (liftPerm e₁ c₁), liftPerm eL (liftPerm e₁ g₁)),
      (liftPerm eL (liftPerm e₂ c₂), liftPerm eL (liftPerm e₂ g₂))]
  have hcycle : ∀ p ∈ L, p.1.IsCycle := by
    intro p hp
    dsimp only [L] at hp
    rw [List.mem_cons, List.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact liftPerm_isCycle _ (liftPerm_isCycle _
        (localFullCycle_isCycle (two_le_of_three_le hn₁)))
    · exact liftPerm_isCycle _ (liftPerm_isCycle _
        (localFullCycle_isCycle (two_le_of_three_le hn₂)))
  have hchoice : ∀ p ∈ L, JoinDistance.CycleLensChoice p.1 p.2 := by
    intro p hp
    dsimp only [L] at hp
    rw [List.mem_cons, List.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact liftPerm_cycleLensChoice _ (liftPerm_cycleLensChoice _ hchoice₁)
    · exact liftPerm_cycleLensChoice _ (liftPerm_cycleLensChoice _ hchoice₂)
  have hdisjoint : L.Pairwise fun p q => Equiv.Perm.Disjoint p.1 q.1 := by
    dsimp only [L]
    rw [List.pairwise_cons]
    constructor
    · intro p hp
      rw [List.mem_singleton] at hp
      subst p
      apply liftPerm_disjoint_of_disjoint
      exact liftPerm_disjoint_of_forall_notMem e₁ e₂
        (fun z hz => notMem_rightRange_of_leftRange hz) _ _
    · exact List.pairwise_singleton _ _
  have hfst : (L.map Prod.fst).prod =
      twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r) := by
    dsimp only [L, twoCycleTailFull, twoCycleFull]
    rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one]
    simpa only [eL, e₁, e₂, c₁, c₂] using
      (alignedPerm_nested_eq_lift_mul (r := r) c₁ c₂).symm
  have hsnd : (L.map Prod.snd).prod =
      alignedPerm (alignedPerm g₁ g₂) (1 : Equiv.Perm (Fin (r + 1))) := by
    dsimp only [L]
    rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_cons, List.prod_nil, mul_one]
    simpa only [eL, e₁, e₂] using
      (alignedPerm_nested_eq_lift_mul (r := r) g₁ g₂).symm
  have hδfull : α (L.map Prod.fst).prod ≠ 0 := by
    rw [hfst]
    exact hαfull
  have hstL : lam 1 ≠ lam (L.map Prod.fst).prod := by
    rw [hfst]
    exact hst
  have hminL : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank (L.map Prod.fst).prod ≤
          JoinDistance.transpositionRank (π₂ * π₁⁻¹) := by
    intro π₁ π₂ hπ₁ hπ₂ hlam
    rw [hfst]
    exact hmin π₁ π₂ hπ₁ hπ₂ hlam
  have hnonfullL : (L.map Prod.snd).prod ≠ (L.map Prod.fst).prod := by
    rw [hfst, hsnd]
    exact hnonfull
  have hnonidL : (L.map Prod.snd).prod ≠ 1 := by
    rw [hsnd]
    exact hnonid
  have hzero := JoinDistance.eq_zero_of_minimal_scalar_pair_of_cycleLens
    hcycle hchoice hdisjoint α lam hαid hδfull hstL hminL hnonfullL hnonidL
  rw [hsnd] at hzero
  exact hzero

/-- Every nonendpoint word with nonzero fixed-tail evaluation has coefficient
zero for a closest unequal-scalar pair. -/
theorem eq_zero_of_minimal_scalar_pair_twoCycleTail_word
    {n₁ n₂ d r : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) (γ₁ γ₂ : F)
    (α lam : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) ≠ 0)
    (hst : lam 1 ≠ lam (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank
          (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) ≤
            JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (σ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))))
    (hσid : σ ≠ 1)
    (hσfull : σ ≠ twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r))
    (hprod : wordEvalPm F (n₁ + n₂ + (r + 1)) (d + 1) σ
      (twoCycleTailTuple hd γ₁ γ₂) ≠ 0) :
    α σ = 0 := by
  obtain ⟨p, q, hσ, hchoiceP, hchoiceQ⟩ :=
    exists_aligned_cycles_of_twoCycleTail_wordEval_ne_zero
      hn₁ hn₂ hd γ₁ γ₂ σ hprod
  have hnonid : alignedPerm (alignedPerm p q) (1 : Equiv.Perm (Fin (r + 1))) ≠ 1 := by
    rw [← hσ]
    exact hσid
  have hnonfull : alignedPerm (alignedPerm p q) (1 : Equiv.Perm (Fin (r + 1))) ≠
      twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r) := by
    rw [← hσ]
    exact hσfull
  rw [hσ]
  exact eq_zero_of_minimal_scalar_pair_twoCycleTail_aligned
    hn₁ hn₂ α lam hαid hαfull hst hmin hchoiceP hchoiceQ hnonid hnonfull

end

end Zpd.PaperM2.TwoCycleFixedTail


namespace Zpd.PaperM2.TwoCycleFixedTail

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.LongJoin
open Zpd.PaperM2.SourceTranspositionJoin
open Zpd.PaperM2.TwoCycleJoin
open Zpd.PaperM2.StaircasePencil

noncomputable section

variable {F : Type*} [Field F]

/-- Initial vertex of the shifted tail staircase. -/
def tailStart {n₁ n₂ d r : ℕ}
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) : Fin (d + 1) :=
  ⟨activeTerminal n₁ n₂, Nat.lt_succ_of_le
    (Nat.le_trans (Nat.le_add_right _ _) hd)⟩

/-- Final vertex of the shifted tail staircase. -/
def tailFinish {n₁ n₂ d r : ℕ}
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) : Fin (d + 1) :=
  ⟨activeTerminal n₁ n₂ + (r + 2) / 2, Nat.lt_succ_of_le hd⟩

/-- The common nonzero matrix unit at the two global endpoints. -/
def twoCycleTailUnit {n₁ n₂ d r : ℕ}
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  mu F (d + 1) (vertex (Nat.succ_pos d) 0) (tailFinish hd)

/-- The active terminal vertex is definitionally the natural vertex and
propositionally the initial vertex of the tail. -/
lemma vertex_activeTerminal_eq_tailStart {n₁ n₂ d r : ℕ}
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) :
    vertex (d := d + 1) (Nat.succ_pos d) (activeTerminal n₁ n₂) = tailStart hd := by
  apply Fin.ext
  change activeTerminal n₁ n₂ % (d + 1) = activeTerminal n₁ n₂
  have hle : activeTerminal n₁ n₂ ≤ d :=
    Nat.le_trans (Nat.le_add_right _ _) hd
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hle)

/-- Injectivity and entry-freshness data for the standard active tuple, all
deduced from the tail dimension budget. -/
lemma standard_twoCycle_active_data {n₁ n₂ d r : ℕ}
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) :
    Set.InjOn (vertex (d := d + 1) (Nat.succ_pos d)) (Set.Iic (n₁ / 2)) ∧
    Set.InjOn (fun k => vertex (d := d + 1) (Nat.succ_pos d) (n₁ / 2 + 1 + k))
      (Set.Iic (n₂ / 2)) ∧
    vertex (d := d + 1) (Nat.succ_pos d) (n₁ / 2) ∉
      cycleVertices n₂ (fun k => vertex (Nat.succ_pos d) (n₁ / 2 + 1 + k)) := by
  have hm := active_sourceRange_of_tailDim (n₁ := n₁) (n₂ := n₂) (r := r) hd
  have hterminal : n₁ / 2 + 1 + n₂ / 2 < d + 1 :=
    twoCycle_terminal_lt_of_sourceRange hm
  have hle : n₁ / 2 ≤ n₁ / 2 + 1 + n₂ / 2 :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hq₁ : n₁ / 2 < d + 1 := Nat.lt_of_le_of_lt hle hterminal
  have hv₁ : Set.InjOn (vertex (d := d + 1) (Nat.succ_pos d)) (Set.Iic (n₁ / 2)) :=
    vertex_injOn (Nat.succ_pos d) hq₁
  have hv₂ : Set.InjOn (fun k => vertex (d := d + 1) (Nat.succ_pos d)
      (n₁ / 2 + 1 + k)) (Set.Iic (n₂ / 2)) := by
    apply vertex_shift_injOn (Nat.succ_pos d)
    exact hterminal
  have hdisjoint := standard_cycleVertices_disjoint (n₁ := n₁) (n₂ := n₂)
    (d := d + 1) (Nat.succ_pos d) hm
  have hentry : vertex (d := d + 1) (Nat.succ_pos d) (n₁ / 2) ∉
      cycleVertices n₂ (fun k => vertex (Nat.succ_pos d) (n₁ / 2 + 1 + k)) := by
    intro hmem
    have hfirst : vertex (d := d + 1) (Nat.succ_pos d) (n₁ / 2) ∈
        cycleVertices n₁ (vertex (Nat.succ_pos d)) :=
      mem_cycleVertices (Nat.le_refl _)
    exact (Finset.disjoint_left.mp hdisjoint hfirst) hmem
  exact ⟨hv₁, hv₂, hentry⟩

/-- Active identity evaluation, with its target written as the tail start. -/
lemma wordEvalPm_standardTwoCycle_identity_tailDim {n₁ n₂ d r : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) (γ₁ γ₂ : F) :
    wordEvalPm F (n₁ + n₂) (d + 1)
      (alignedPerm (1 : Equiv.Perm (Fin n₁)) (1 : Equiv.Perm (Fin n₂)))
      (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) (d := d + 1)
        (Nat.succ_pos d) γ₁ γ₂) =
      mu F (d + 1) (vertex (Nat.succ_pos d) 0) (tailStart hd) := by
  obtain ⟨hv₁, hv₂, hentry⟩ := standard_twoCycle_active_data
    (n₁ := n₁) (n₂ := n₂) (r := r) hd
  have heval := wordEvalPm_twoCycle_aligned_identity (F := F)
    (vertex (d := d + 1) (Nat.succ_pos d))
    (fun k => vertex (Nat.succ_pos d) (n₁ / 2 + 1 + k))
    γ₁ γ₂ hn₁ hn₂ hv₁ hv₂ hentry
  have htarget : vertex (d := d + 1) (Nat.succ_pos d) (n₁ / 2 + 1 + n₂ / 2) =
      tailStart hd := by
    exact vertex_activeTerminal_eq_tailStart hd
  rw [htarget] at heval
  exact heval

/-- Active full-cycle evaluation, carrying exactly `γ₁ * γ₂`. -/
lemma wordEvalPm_standardTwoCycle_full_tailDim {n₁ n₂ d r : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) (γ₁ γ₂ : F) :
    wordEvalPm F (n₁ + n₂) (d + 1) (twoCycleFull (n₁ := n₁) (n₂ := n₂))
      (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) (d := d + 1)
        (Nat.succ_pos d) γ₁ γ₂) =
      (γ₁ * γ₂) • mu F (d + 1) (vertex (Nat.succ_pos d) 0) (tailStart hd) := by
  obtain ⟨hv₁, hv₂, hentry⟩ := standard_twoCycle_active_data
    (n₁ := n₁) (n₂ := n₂) (r := r) hd
  have heval := wordEvalPm_twoCycle_aligned_full (F := F)
    (vertex (d := d + 1) (Nat.succ_pos d))
    (fun k => vertex (Nat.succ_pos d) (n₁ / 2 + 1 + k))
    γ₁ γ₂ hn₁ hn₂ hv₁ hv₂ hentry
  have htarget : vertex (d := d + 1) (Nat.succ_pos d) (n₁ / 2 + 1 + n₂ / 2) =
      tailStart hd := by
    exact vertex_activeTerminal_eq_tailStart hd
  rw [htarget] at heval
  exact heval

/-- Aligned evaluation factors into the active and rigid-tail evaluations. -/
lemma wordEvalPm_twoCycleTail_aligned {n₁ n₂ d r : ℕ}
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) (γ₁ γ₂ : F)
    (ρ : Equiv.Perm (Fin (n₁ + n₂))) (τ : Equiv.Perm (Fin (r + 1))) :
    wordEvalPm F (n₁ + n₂ + (r + 1)) (d + 1) (alignedPerm ρ τ)
      (twoCycleTailTuple hd γ₁ γ₂) =
      wordEvalPm F (n₁ + n₂) (d + 1) ρ
        (standardTwoCycleTuple (n₁ := n₁) (n₂ := n₂) (d := d + 1)
          (Nat.succ_pos d) γ₁ γ₂) *
      wordEvalPm F (r + 1) (d + 1) τ
        (tailMatrix (activeTerminal n₁ n₂) d r hd) := by
  unfold twoCycleTailTuple
  rw [wordEvalPm_alignedPerm, listProd_ofFn_eq_wordEvalPm,
    listProd_ofFn_eq_wordEvalPm]

/-- Identity evaluation of the complete fixed-tail tuple. -/
theorem wordEvalPm_twoCycleTail_identity {n₁ n₂ d r : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) (γ₁ γ₂ : F) :
    wordEvalPm F (n₁ + n₂ + (r + 1)) (d + 1)
      (alignedPerm (1 : Equiv.Perm (Fin (n₁ + n₂))) (1 : Equiv.Perm (Fin (r + 1))))
      (twoCycleTailTuple hd γ₁ γ₂) = twoCycleTailUnit hd := by
  rw [wordEvalPm_twoCycleTail_aligned, ← alignedPerm_one_one,
    wordEvalPm_standardTwoCycle_identity_tailDim hn₁ hn₂ hd,
    wordEvalPm_tailMatrix, ite_eq_left rfl]
  unfold twoCycleTailUnit tailStart tailFinish
  rw [Zpd.PaperM2.mu_mul, ite_eq_left rfl]

/-- Full-cycle evaluation of the complete fixed-tail tuple. -/
theorem wordEvalPm_twoCycleTail_full {n₁ n₂ d r : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) (γ₁ γ₂ : F) :
    wordEvalPm F (n₁ + n₂ + (r + 1)) (d + 1)
      (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r))
      (twoCycleTailTuple hd γ₁ γ₂) =
      (γ₁ * γ₂) • twoCycleTailUnit hd := by
  unfold twoCycleTailFull
  rw [wordEvalPm_twoCycleTail_aligned,
    wordEvalPm_standardTwoCycle_full_tailDim hn₁ hn₂ hd,
    wordEvalPm_tailMatrix, ite_eq_left rfl, smul_mul_assoc]
  unfold twoCycleTailUnit tailStart tailFinish
  rw [Zpd.PaperM2.mu_mul, ite_eq_left rfl]

/-- Once all nonendpoint terms vanish, fixed-tail evaluation is the displayed
scalar multiple of one matrix unit. -/
theorem evalPm_twoCycleTail_eq_endpoints {n₁ n₂ d r : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d) (γ₁ γ₂ : F)
    (δ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))) → F)
    (hzero : ∀ σ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))), σ ≠ 1 →
      σ ≠ twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r) →
      wordEvalPm F (n₁ + n₂ + (r + 1)) (d + 1) σ
        (twoCycleTailTuple hd γ₁ γ₂) ≠ 0 → δ σ = 0) :
    evalPm F (n₁ + n₂ + (r + 1)) (d + 1) δ (twoCycleTailTuple hd γ₁ γ₂) =
      (δ 1 + δ (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) * (γ₁ * γ₂)) •
        twoCycleTailUnit hd := by
  let T := twoCycleTailTuple (F := F) hd γ₁ γ₂
  have hidfull : (1 : Equiv.Perm (Fin (n₁ + n₂ + (r + 1)))) ≠
      twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r) :=
    (twoCycleTailFull_ne_one (r := r) hn₁).symm
  have hsub : ({1, twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)} :
      Finset (Equiv.Perm (Fin (n₁ + n₂ + (r + 1))))) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum :
      (∑ σ ∈ ({1, twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)} :
          Finset (Equiv.Perm (Fin (n₁ + n₂ + (r + 1))))),
          δ σ • wordEvalPm F (n₁ + n₂ + (r + 1)) (d + 1) σ T) =
        ∑ σ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))),
          δ σ • wordEvalPm F (n₁ + n₂ + (r + 1)) (d + 1) σ T :=
    Finset.sum_subset hsub (fun σ _hσuniv hσpair => by
      have hσid : σ ≠ 1 := by
        intro h
        subst σ
        exact hσpair (Finset.mem_insert_self 1 {twoCycleTailFull})
      have hσfull : σ ≠ twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r) := by
        intro h
        subst σ
        exact hσpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      by_cases hprod : wordEvalPm F (n₁ + n₂ + (r + 1)) (d + 1) σ T = 0
      · rw [hprod, smul_zero]
      · rw [hzero σ hσid hσfull hprod, zero_smul])
  have hidEval : wordEvalPm F (n₁ + n₂ + (r + 1)) (d + 1) 1 T =
      twoCycleTailUnit hd := by
    dsimp only [T]
    rw [← alignedPerm_one_one]
    exact wordEvalPm_twoCycleTail_identity hn₁ hn₂ hd γ₁ γ₂
  have hfullEval : wordEvalPm F (n₁ + n₂ + (r + 1)) (d + 1)
      (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) T =
      (γ₁ * γ₂) • twoCycleTailUnit hd := by
    dsimp only [T]
    exact wordEvalPm_twoCycleTail_full hn₁ hn₂ hd γ₁ γ₂
  rw [evalPm, ← hsum, Finset.sum_pair hidfull, hidEval, hfullEval,
    smul_smul, ← add_smul]

/-- Zero-locus inclusion synchronizes the identity and full-cycle scalars in
the presence of an arbitrary rigid fixed tail. -/
theorem lam_eq_of_zeroLocus_twoCycleTail {n₁ n₂ d r : ℕ}
    (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) ≠ 0)
    (hzero : ∀ (γ₁ γ₂ : F) (σ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1)))), σ ≠ 1 →
      σ ≠ twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r) →
      wordEvalPm F (n₁ + n₂ + (r + 1)) (d + 1) σ
        (twoCycleTailTuple hd γ₁ γ₂) ≠ 0 → α σ = 0)
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F (n₁ + n₂ + (r + 1)) (d + 1) α ⊆
      ZPm F (n₁ + n₂ + (r + 1)) (d + 1) β) :
    lam 1 = lam (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) := by
  let γ₁ : F := 1
  let γ₂ : F := -(α 1 / α (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)))
  let T := twoCycleTailTuple (F := F) hd γ₁ γ₂
  have hscalarα : α 1 + α (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) *
      (γ₁ * γ₂) = 0 := by
    dsimp only [γ₁, γ₂]
    field_simp [hαfull]
    ring
  have hαzero : evalPm F (n₁ + n₂ + (r + 1)) (d + 1) α T = 0 := by
    rw [evalPm_twoCycleTail_eq_endpoints hn₁ hn₂ hd γ₁ γ₂ α
      (hzero γ₁ γ₂), hscalarα, zero_smul]
  have hβzero : evalPm F (n₁ + n₂ + (r + 1)) (d + 1) β T = 0 := hZ hαzero
  have hzeroβ : ∀ σ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))), σ ≠ 1 →
      σ ≠ twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r) →
      wordEvalPm F (n₁ + n₂ + (r + 1)) (d + 1) σ T ≠ 0 → β σ = 0 := by
    intro σ hσid hσfull hprod
    rw [hβ σ, hzero γ₁ γ₂ σ hσid hσfull hprod, mul_zero]
  rw [evalPm_twoCycleTail_eq_endpoints hn₁ hn₂ hd γ₁ γ₂ β hzeroβ] at hβzero
  have hscalarβ : β 1 + β (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) *
      (γ₁ * γ₂) = 0 := smul_mu_eq_zero F hβzero
  rw [hβ 1, hβ (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r))] at hscalarβ
  have hfactor : (lam 1 - lam (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r))) *
      (α (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) * (γ₁ * γ₂)) = 0 := by
    linear_combination lam 1 * hscalarα - hscalarβ
  have hαγ : α (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) * (γ₁ * γ₂) ≠ 0 := by
    intro hzeroFactor
    have hsum : α 1 = 0 := by
      rw [hzeroFactor, add_zero] at hscalarα
      exact hscalarα
    exact hαid hsum
  have hdiff : lam 1 - lam (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hαγ
  exact sub_eq_zero.mp hdiff

/-- **Two-cycle minimal-pair exclusion with an arbitrary fixed tail.**  The
only dimension premise is the explicit budget for the active cycles and the
rigid staircase; no source-zero tuple or nonendpoint support is assumed. -/
theorem false_of_minimal_scalar_pair_twoCycleTail_exactDistance
    {n₁ n₂ d r : ℕ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (hd : activeTerminal n₁ n₂ + (r + 2) / 2 ≤ d)
    (α β lam : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))) → F)
    (hαid : α 1 ≠ 0)
    (hαfull : α (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) ≠ 0)
    (hst : lam 1 ≠ lam (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)))
    (hmin : ∀ π₁ π₂ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1))),
      α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
        JoinDistance.transpositionRank
          (twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r)) ≤
            JoinDistance.transpositionRank (π₂ * π₁⁻¹))
    (hβ : ∀ σ, β σ = lam σ * α σ)
    (hZ : ZPm F (n₁ + n₂ + (r + 1)) (d + 1) α ⊆
      ZPm F (n₁ + n₂ + (r + 1)) (d + 1) β) : False := by
  have hzero : ∀ (γ₁ γ₂ : F) (σ : Equiv.Perm (Fin (n₁ + n₂ + (r + 1)))), σ ≠ 1 →
      σ ≠ twoCycleTailFull (n₁ := n₁) (n₂ := n₂) (r := r) →
      wordEvalPm F (n₁ + n₂ + (r + 1)) (d + 1) σ
        (twoCycleTailTuple hd γ₁ γ₂) ≠ 0 → α σ = 0 := by
    intro γ₁ γ₂ σ hσid hσfull hprod
    exact eq_zero_of_minimal_scalar_pair_twoCycleTail_word
      hn₁ hn₂ hd γ₁ γ₂ α lam hαid hαfull hst hmin σ hσid hσfull hprod
  have hsame := lam_eq_of_zeroLocus_twoCycleTail hn₁ hn₂ hd α β lam
    hαid hαfull hzero hβ hZ
  exact hst hsame

end

end Zpd.PaperM2.TwoCycleFixedTail
