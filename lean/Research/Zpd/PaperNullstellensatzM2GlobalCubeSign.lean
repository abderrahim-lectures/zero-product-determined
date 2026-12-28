import Research.Zpd.PaperNullstellensatzM2MixedRankScalar
import Research.Zpd.PaperNullstellensatzM2TwoCubeConnectivity
import Research.Zpd.PaperNullstellensatzM2CubeSurvival

/-!
# Global signed-cube refinement at the first mixed stratum

A covered cube has at most one support word in a staircase block.  Hence its
signed contribution at a support word is unchanged by passing to any smaller
covered retained set.  We package finite depth-four cube expansions and use
this observation at an inclusion-minimal detected five-set.  Isolation supplies
a genuine constituent coefficient at the isolated word; a minimum transversal
then supplies a four-subset where exactly the same signed contribution must
cancel in the full vector.  This is a cancellation reduction, not a claim that
constituent transversals survive in the full vector.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.GlobalCubeSign

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.CubeBlockSign
open Zpd.PaperM2.ComplementBoundary

variable {F : Type*} [Field F]

/-- One signed generator in a finite fixed-depth cube expansion. -/
structure CubeTerm (F : Type*) [Field F] (m t : ℕ) where
  /-- The scalar multiplying the cube. -/
  coeff : F
  /-- The disjoint adjacent-position edges of the cube. -/
  edges : List (Edge m)
  /-- The base word of the cube. -/
  base : Equiv.Perm (Fin m)
  /-- The edges form a matching. -/
  disjoint : DisjointEdges edges
  /-- The cube has the prescribed depth. -/
  length_eq : edges.length = t

/-- Evaluate one signed cube term as a coefficient vector. -/
noncomputable def eval {m t : ℕ} (C : CubeTerm F m t) : Equiv.Perm (Fin m) → F :=
  C.coeff • cubeVec (F := F) C.edges C.base

/-- Evaluate a finite list of signed cube terms. -/
noncomputable def evalList {m t : ℕ} (Cs : List (CubeTerm F m t)) : Equiv.Perm (Fin m) → F :=
  (Cs.map eval).sum

/-- The empty expansion is the zero vector. -/
@[simp] lemma evalList_nil {m t : ℕ} :
    evalList (F := F) (m := m) (t := t) [] = 0 := rfl

/-- Evaluation of a cons expansion is addition of its head and tail. -/
@[simp] lemma evalList_cons {m t : ℕ} (C : CubeTerm F m t)
    (Cs : List (CubeTerm F m t)) :
    evalList (C :: Cs) = eval C + evalList Cs := rfl

/-- Evaluation turns append of expansions into addition of vectors. -/
lemma evalList_append {m t : ℕ} (Cs Ds : List (CubeTerm F m t)) :
    evalList (Cs ++ Ds) = evalList Cs + evalList Ds := by
  unfold evalList
  rw [List.map_append, List.sum_append]

/-- Multiply every coefficient in an expansion by a fixed scalar. -/
def scale {m t : ℕ} (a : F) (C : CubeTerm F m t) : CubeTerm F m t :=
  { C with coeff := a * C.coeff }

/-- Scaling a term scales its evaluated vector. -/
lemma eval_scale {m t : ℕ} (a : F) (C : CubeTerm F m t) :
    eval (scale a C) = a • eval C := by
  unfold eval scale
  rw [smul_smul]

/-- Scaling every term scales the whole finite expansion. -/
lemma evalList_map_scale {m t : ℕ} (a : F) (Cs : List (CubeTerm F m t)) :
    evalList (Cs.map (scale a)) = a • evalList Cs := by
  induction Cs with
  | nil =>
      rw [List.map_nil, evalList_nil, smul_zero]
  | cons C Cs ih =>
      rw [List.map_cons, evalList_cons, evalList_cons, eval_scale, ih, smul_add]

/-- Every member of fixed-depth `cubeSpan` has an explicit finite signed-cube
expansion.  The proof is induction on the generating submodule span. -/
theorem exists_evalList_of_mem_cubeSpan {m t : ℕ}
    {α : Equiv.Perm (Fin m) → F} (hα : α ∈ cubeSpan F m t) :
    ∃ Cs : List (CubeTerm F m t), α = evalList Cs := by
  unfold cubeSpan at hα
  induction hα using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨l, w, hlen, hl, rfl⟩ := hx
      let C : CubeTerm F m t :=
        { coeff := 1, edges := l, base := w, disjoint := hl, length_eq := hlen }
      refine ⟨[C], ?_⟩
      rw [evalList_cons, evalList_nil, add_zero]
      change cubeVec (F := F) l w = (1 : F) • cubeVec (F := F) l w
      rw [one_smul]
  | zero => exact ⟨[], rfl⟩
  | add x y hx hy ihx ihy =>
      obtain ⟨Cs, rfl⟩ := ihx
      obtain ⟨Ds, rfl⟩ := ihy
      exact ⟨Cs ++ Ds, (evalList_append Cs Ds).symm⟩
  | smul a x hx ih =>
      obtain ⟨Cs, rfl⟩ := ih
      exact ⟨Cs.map (scale a), (evalList_map_scale a Cs).symm⟩

/-- The label matching of a disjoint-edge cube has exactly one pair per edge. -/
lemma card_cubePairs {m : ℕ} {l : List (Edge m)} (hl : DisjointEdges l)
    (w : Equiv.Perm (Fin m)) : (cubePairs l w).card = l.length := by
  calc
    (cubePairs l w).card = l.toFinset.card := by
      apply Finset.card_image_of_injOn
      intro e he f hf heq
      by_contra hne
      have hd : Disjoint (edgeLabelPair w e) (edgeLabelPair w f) :=
        (Finset.disjoint_map w.toEmbedding).mpr
          (disjoint_positionPairs_of_edgeDisjoint
            (edgeDisjoint_of_disjointEdges_of_mem hl (List.mem_toFinset.mp he)
              (List.mem_toFinset.mp hf) hne))
      have hx : w e.pos ∈ edgeLabelPair w e := by
        rw [edgeLabelPair_eq_pair]
        exact Finset.mem_insert_self (w e.pos) {w e.succ}
      have hxf : w e.pos ∈ edgeLabelPair w f := by rw [← heq]; exact hx
      exact (Finset.disjoint_left.mp hd hx) hxf
    _ = l.length := List.toFinset_card_of_nodup
      (Zpd.PaperM2.TwoCubeConnectivity.nodup_of_disjointEdges hl)

/-- A minimum transversal refines a covered block without changing the cube's
signed contribution at a prescribed support word. -/
theorem exists_minimum_cover_partSum_cubeVec {m : ℕ} {l : List (Edge m)}
    (hl : DisjointEdges l) (w : Equiv.Perm (Fin m)) {U : Finset (Fin m)}
    (hcover : EdgeCover l w U) {σ : Equiv.Perm (Fin m)}
    (hσ : cubeVec (F := F) l w σ ≠ 0) :
    ∃ S : Finset (Fin m), S ⊆ U ∧ S.card = l.length ∧ EdgeCover l w S ∧
      partSum (cubeVec (F := F) l w) S σ = partSum (cubeVec (F := F) l w) U σ ∧
      partSum (cubeVec (F := F) l w) U σ = cubeVec (F := F) l w σ := by
  have hUdet : Detected (cubeVec (F := F) l w) U :=
    (detected_cubeVec_iff_edgeCover l hl w U).mpr hcover
  have hUpair : PairCover (cubePairs l w) U :=
    (matchingDetected_cubeVec hl w U).mp hUdet
  obtain ⟨S, hSU, hScard, hSpair⟩ :=
    Zpd.PaperM2.CubeSurvival.exists_pairCover_subset_card
      (pairMatching_cubePairs hl w) hUpair
  have hScover : EdgeCover l w S :=
    Zpd.PaperM2.TwoCubeCancellation.edgeCover_of_pairCover_cubePairs hSpair
  refine ⟨S, hSU, hScard.trans (card_cubePairs hl w), hScover, ?_, ?_⟩
  · rw [partSum_cubeVec_eq_apply_of_support hl w σ S hScover hσ,
      partSum_cubeVec_eq_apply_of_support hl w σ U hcover hσ]
  · exact partSum_cubeVec_eq_apply_of_support hl w σ U hcover hσ

/-- Block sums distribute over a finite signed-cube list. -/
lemma partSum_evalList {m t : ℕ} (Cs : List (CubeTerm F m t))
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum (evalList Cs) U σ =
      (Cs.map (fun C => C.coeff * partSum (cubeVec (F := F) C.edges C.base) U σ)).sum := by
  induction Cs with
  | nil => exact partSum_zero U σ
  | cons C Cs ih =>
      rw [evalList_cons]
      simp only [eval]
      rw [partSum_add, partSum_smul, ih, List.map_cons, List.sum_cons]

/-- A nonzero sum of field elements has a nonzero summand. -/
lemma exists_mem_of_list_sum_ne_zero {xs : List F} (hx : xs.sum ≠ 0) :
    ∃ x ∈ xs, x ≠ 0 := by
  by_contra hn
  push Not at hn
  apply hx
  apply List.sum_eq_zero
  intro x hxmem
  exact hn x hxmem

/-- **Four-subset cancellation at a minimal detected five-set.**  Let `α` be
an explicit depth-four cube expansion.  At a word isolated by a minimal
five-set `T`, some constituent has a genuine signed coefficient at that word
and a four-subset `S ⊂ T` where its block contribution is identical.  Yet `S`
is undetected by `α`, so that contribution cancels with the other constituents. -/
theorem exists_four_cancellation_of_minimalDetected_five_of_evalList
    {α : Equiv.Perm (Fin 10) → F} {Cs : List (CubeTerm F 10 4)}
    (hα : α = evalList Cs) {T : Finset (Fin 10)} (hTmin : MinimalDetected α T)
    (hTcard : T.card = 5) {σ : Equiv.Perm (Fin 10)}
    (hTisol : Isolates T σ) (hσ : partSum α T σ ≠ 0) :
    ∃ C ∈ Cs, ∃ S : Finset (Fin 10), S ⊂ T ∧ S.card = 4 ∧
      ¬ Detected α S ∧ cubeVec (F := F) C.edges C.base σ ≠ 0 ∧
      C.coeff * partSum (cubeVec (F := F) C.edges C.base) T σ ≠ 0 ∧
      partSum (cubeVec (F := F) C.edges C.base) S σ =
        partSum (cubeVec (F := F) C.edges C.base) T σ ∧
      partSum (cubeVec (F := F) C.edges C.base) T σ =
        cubeVec (F := F) C.edges C.base σ ∧
      2 ≤ Cs.length ∧
      (Cs.map (fun D => D.coeff *
        partSum (cubeVec (F := F) D.edges D.base) S σ)).sum = 0 := by
  rw [hα, partSum_evalList] at hσ
  obtain ⟨x, hxmem, hx⟩ := exists_mem_of_list_sum_ne_zero hσ
  obtain ⟨C, hCCs, rfl⟩ := List.mem_map.mp hxmem
  have hCpart : partSum (cubeVec (F := F) C.edges C.base) T σ ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hx
    exact hx rfl
  have hCcover : EdgeCover C.edges C.base T :=
    (detected_cubeVec_iff_edgeCover C.edges C.disjoint C.base T).mp ⟨σ, hCpart⟩
  obtain ⟨τ, hblock, hτ⟩ :=
    Zpd.PaperM2.MixedDepthCubes.exists_support_of_partSum_ne_zero hCpart
  have hτσ : τ = σ := hTisol τ hblock
  subst τ
  obtain ⟨S, hST, hScard, hScover, hSeq, hT_eq⟩ :=
    exists_minimum_cover_partSum_cubeVec C.disjoint C.base hCcover hτ
  have hSproper : S ⊂ T := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hST, ?_⟩
    intro heq
    have hc := congrArg Finset.card heq
    rw [hScard, C.length_eq, hTcard] at hc
    exact (of_decide_eq_true rfl : (4 : ℕ) ≠ 5) hc
  have hSundet : ¬ Detected α S := hTmin.2 S hSproper
  have hSsum : (Cs.map (fun D => D.coeff *
      partSum (cubeVec (F := F) D.edges D.base) S σ)).sum = 0 := by
    have hzero : partSum α S σ = 0 := by
      by_contra hne
      exact hSundet ⟨σ, hne⟩
    rw [hα, partSum_evalList] at hzero
    exact hzero
  have hCS : C.coeff * partSum (cubeVec (F := F) C.edges C.base) S σ ≠ 0 := by
    rw [hSeq]
    exact hx
  have hlen : 2 ≤ Cs.length := by
    cases Cs with
    | nil => exact (List.not_mem_nil hCCs).elim
    | cons D Ds =>
        cases Ds with
        | nil =>
            have hCD : C = D := by simpa using hCCs
            subst D
            simp only [List.map_singleton, List.sum_singleton] at hSsum
            exact (hCS hSsum).elim
        | cons E Es =>
            exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le Es.length))
  exact ⟨C, hCCs, S, hSproper, hScard.trans C.length_eq,
    hSundet, hτ, hx, hSeq, hT_eq, hlen, hSsum⟩

/-- Unconditional low-margin form: the canonical cube-filtration theorem
supplies the finite expansion, and the balanced minimal-complement theorem
supplies the isolated detecting word. -/
theorem exists_four_cancellation_of_minimalDetected_five
    {α : Equiv.Perm (Fin 10) → F} (hK : LowMarginKernel α 4)
    {T : Finset (Fin 10)} (hTmin : MinimalDetected α T) (hTcard : T.card = 5) :
    ∃ (Cs : List (CubeTerm F 10 4)) (σ : Equiv.Perm (Fin 10)),
      α = evalList Cs ∧ Isolates T σ ∧ Isolates Tᶜ σ ∧ α σ ≠ 0 ∧
      ∃ C ∈ Cs, ∃ S : Finset (Fin 10), S ⊂ T ∧ S.card = 4 ∧
        ¬ Detected α S ∧ cubeVec (F := F) C.edges C.base σ ≠ 0 ∧
        C.coeff * partSum (cubeVec (F := F) C.edges C.base) T σ ≠ 0 ∧
        partSum (cubeVec (F := F) C.edges C.base) S σ =
          partSum (cubeVec (F := F) C.edges C.base) T σ ∧
        partSum (cubeVec (F := F) C.edges C.base) T σ =
          cubeVec (F := F) C.edges C.base σ ∧
        2 ≤ Cs.length ∧
        (Cs.map (fun D => D.coeff *
          partSum (cubeVec (F := F) D.edges D.base) S σ)).sum = 0 := by
  obtain ⟨σ, hTisol, hTCisol, hTsum, _hTCsum⟩ :=
    exists_isolates_compl_of_minimalDetected_balanced
      (q := 5) hTcard hTmin.1 (not_detected_erase_of_minimalDetected hTmin)
  have hασ : α σ ≠ 0 := by
    intro hzero
    apply hTsum
    rw [partSum_of_singleton α hTisol, hzero]
  obtain ⟨Cs, hα⟩ := exists_evalList_of_mem_cubeSpan
    (lowMarginKernel_le_cubeSpan (F := F) (m := 10) (t := 4) (by exact of_decide_eq_true rfl) hK)
  obtain ⟨C, hCCs, S, hSproper, hScard, hSundet, hCσ, hCT, hSeq, hT_eq, hlen, hSsum⟩ :=
    exists_four_cancellation_of_minimalDetected_five_of_evalList
      hα hTmin hTcard hTisol hTsum
  exact ⟨Cs, σ, hα, hTisol, hTCisol, hασ, C, hCCs, S, hSproper,
    hScard, hSundet, hCσ, hCT, hSeq, hT_eq, hlen, hSsum⟩


/-- **Split-two maximal-run and cube-cancellation certificate.**  Unequal
scalars at a minimal four-set `A` and a minimal five-set `T` give one word
carrying the entire P128 split-two residual certificate and, simultaneously,
a depth-four constituent whose identical signed contribution cancels in the
zero block sum of an undetected four-subset of `T`.  This sharpens the exact
remaining mixed-rank equality case; it does not yet rule that case out. -/
theorem exists_splitTwo_four_cancellation_of_scalar_ne
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) {A T : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hAcard : A.card = 4) (hTcard : T.card = 5)
    {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamA ≠ lamT) :
    ∃ (Cs : List (CubeTerm F 10 4)) (σ : Equiv.Perm (Fin 10)) (C : CubeTerm F 10 4),
      C ∈ Cs ∧ ∃ S : Finset (Fin 10),
      (A ∩ T).card = 2 ∧ α = evalList Cs ∧
      Isolates T σ ∧ Isolates Tᶜ σ ∧ α σ ≠ 0 ∧ residual α β lamA σ ≠ 0 ∧
      runCoverBound σ A = 7 ∧ oddGapCount A σ = 0 ∧
      Isolates (A ∪ T) σ ∧ (A ∪ T).card = 7 ∧
      Detected (residual α β lamA) (A ∪ T) ∧
      S ⊂ T ∧ S.card = 4 ∧ ¬ Detected α S ∧
      cubeVec (F := F) C.edges C.base σ ≠ 0 ∧
      C.coeff * partSum (cubeVec (F := F) C.edges C.base) T σ ≠ 0 ∧
      partSum (cubeVec (F := F) C.edges C.base) S σ =
        partSum (cubeVec (F := F) C.edges C.base) T σ ∧
      partSum (cubeVec (F := F) C.edges C.base) T σ =
        cubeVec (F := F) C.edges C.base σ ∧
      2 ≤ Cs.length ∧
      (Cs.map (fun D => D.coeff *
        partSum (cubeVec (F := F) D.edges D.base) S σ)).sum = 0 := by
  have hinter : (A ∩ T).card = 2 := by
    by_contra hnot
    exact hne (Zpd.PaperM2.MixedRankScalar.scalar_eq_of_card_inter_ne_two
      hP hAmin hTmin hAcard hTcard hnot hA hT)
  obtain ⟨Cs, σ, hαexp, hTisol, hTCisol, hασ, C, hCCs, S,
    hSproper, hScard, hSundet, hCσ, hCT, hSeq, hT_eq, hlen, hSsum⟩ :=
    exists_four_cancellation_of_minimalDetected_five hK hTmin hTcard
  have hβσ : β σ = lamT * α σ := by
    have heq := hT σ
    rw [partSum_of_singleton β hTisol, partSum_of_singleton α hTisol] at heq
    exact heq
  have hres : residual α β lamA σ ≠ 0 := by
    change β σ - lamA * α σ ≠ 0
    rw [hβσ]
    apply sub_ne_zero.mpr
    intro heq
    exact hne (mul_right_cancel₀ hασ heq).symm
  have hoddLe := Zpd.PaperM2.RunGap.oddGapCount_add_four_le_card_of_residual_apply_ne_zero
    (q := 5) hP hAmin.1 hA hres
  rw [hAcard] at hoddLe
  have hoddLe' : oddGapCount A σ + 4 ≤ 0 + 4 := by
    rw [Nat.zero_add]
    exact hoddLe
  have hodd : oddGapCount A σ = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_right hoddLe')
  have hboundGe := Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
    hP hAmin.1 hA hres
  have hboundLe := runCoverBound_le_parity σ A
  rw [hAcard] at hboundLe
  have hparity : (10 + 4) / 2 = 7 := rfl
  rw [hparity] at hboundLe
  have hbound : runCoverBound σ A = 7 := Nat.le_antisymm hboundLe hboundGe
  have hUnionIsol : Isolates (A ∪ T) σ :=
    hTisol.mono (Finset.subset_union_right : T ⊆ A ∪ T)
  have hUnionCard : (A ∪ T).card = 7 := by
    have hc := Finset.card_union_add_card_inter A T
    rw [hAcard, hTcard, hinter] at hc
    have hc' : (A ∪ T).card + 2 = 7 + 2 := by
      calc
        (A ∪ T).card + 2 = 4 + 5 := hc
        _ = 7 + 2 := rfl
    exact Nat.add_right_cancel hc' 
  have hUnionDet : Detected (residual α β lamA) (A ∪ T) := by
    refine ⟨σ, ?_⟩
    rw [partSum_of_singleton _ hUnionIsol]
    exact hres
  exact ⟨Cs, σ, C, hCCs, S, hinter, hαexp, hTisol, hTCisol, hασ,
    hres, hbound, hodd, hUnionIsol, hUnionCard, hUnionDet, hSproper,
    hScard, hSundet, hCσ, hCT, hSeq, hT_eq, hlen, hSsum⟩

end Zpd.PaperM2.GlobalCubeSign
