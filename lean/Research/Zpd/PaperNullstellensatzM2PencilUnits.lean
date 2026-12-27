import Research.Zpd.PaperNullstellensatzM2PencilTrails
import Research.Zpd.PaperNullstellensatzM2PencilRanks

/-!
# Linear staircase-pencil matrices

Every label receives a vector in `Fin (|U|+1) → F`.  Retained labels use the
first `|U|` coordinates as forward edges and ignore the last coordinate;
other labels use all coordinates as diagonal loops.  Thus all parameter
spaces are identical, while basis vectors indexed by `before U σ` recover the
matrix-unit tuple of `σ` exactly.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.StaircasePencil

open Zpd.PaperM2.PartitionKernel

noncomputable section

variable {F : Type*} [Field F]
variable {m d : ℕ}

/-- The product of a finite tuple as a list agrees with `wordProd`. -/
lemma listProd_eq_wordProd (m : ℕ) (x : Fin m → Matrix (Fin d) (Fin d) F) :
    (List.ofFn x).prod = wordProd m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.ofFn_succ]
      simp only [List.prod_cons]
      rw [wordProd_succ]
      congr 1
      exact ih (fun i => x i.succ)

/-- A coordinate rank as a vertex of `M_d`, using `|U| < d`. -/
def rankVertex (U : Finset (Fin m)) (hs : U.card < d)
    (r : Fin (U.card + 1)) : Fin d :=
  ⟨r.val, lt_of_le_of_lt (Nat.le_of_lt_succ r.isLt) hs⟩

@[simp] lemma rankVertex_val (U : Finset (Fin m)) (hs : U.card < d)
    (r : Fin (U.card + 1)) : (rankVertex U hs r).val = r.val := rfl

/-- The matrix unit selected by one coordinate of one label.  The last
coordinate of a retained label selects zero; all other retained coordinates
select a forward edge, and complement coordinates select diagonal loops. -/
def pencilUnit (U : Finset (Fin m)) (hs : U.card < d) (i : Fin m)
    (r : Fin (U.card + 1)) : Matrix (Fin d) (Fin d) F :=
  if i ∈ U then
    if hr : r.val < U.card then
      mu F d (rankVertex U hs r) ⟨r.val + 1, by omega⟩
    else 0
  else
    mu F d (rankVertex U hs r) (rankVertex U hs r)

/-- The linear map from one label's parameter vector to its pencil matrix. -/
def pencilMatrixLM (U : Finset (Fin m)) (hs : U.card < d) (i : Fin m) :
    (Fin (U.card + 1) → F) →ₗ[F] Matrix (Fin d) (Fin d) F where
  toFun v := ∑ r : Fin (U.card + 1), v r • pencilUnit U hs i r
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]

@[simp] lemma pencilMatrixLM_apply (U : Finset (Fin m)) (hs : U.card < d)
    (i : Fin m) (v : Fin (U.card + 1) → F) :
    pencilMatrixLM U hs i v = ∑ r : Fin (U.card + 1), v r • pencilUnit U hs i r := rfl

/-- The selected unit at the ordered-gap coordinate is exactly the unit in
`unitPoint U σ`. -/
lemma pencilUnit_rankIdx (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m))
    (hs : U.card < d) (i : Fin m) :
    pencilUnit U hs i (rankIdx U σ i) = unitPoint F U σ hs i := by
  by_cases hi : i ∈ U
  · have hr : (rankIdx U σ i).val < U.card := by
      rw [rankIdx_val]
      exact before_lt_card_of_mem hi
    simp only [pencilUnit, if_pos hi, dif_pos hr]
    apply congrArg₂ (mu F d)
    · apply Fin.ext
      rfl
    · apply Fin.ext
      simp only [rankIdx_val, tgtIdx, after, step, if_pos hi]
  · simp only [pencilUnit, if_neg hi]
    apply congrArg₂ (mu F d)
    · apply Fin.ext
      rfl
    · apply Fin.ext
      simp only [rankVertex_val, rankIdx_val, tgtIdx, after, step, if_neg hi, Nat.add_zero]

/-- Basis vectors indexed by the ordered-gap ranks of `σ`. -/
def rankPoint (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    Fin m → (Fin (U.card + 1) → F) :=
  fun i => Pi.single (M := fun _ : Fin (U.card + 1) => F) (rankIdx U σ i) (1 : F)

/-- Evaluating the linear pencil matrices at `rankPoint σ` recovers
`unitPoint U σ`, coordinate by coordinate. -/
lemma pencilMatrixLM_rankPoint (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m))
    (hs : U.card < d) (i : Fin m) :
    pencilMatrixLM U hs i (rankPoint U σ i) = unitPoint F U σ hs i := by
  classical
  rw [pencilMatrixLM_apply]
  rw [Finset.sum_eq_single (rankIdx U σ i)]
  · have hone : rankPoint U σ i (rankIdx U σ i) = (1 : F) := by
      exact Pi.single_eq_same _ _
    rw [hone, one_smul, pencilUnit_rankIdx]
  · intro r _ hr
    have hzero : rankPoint U σ i r = (0 : F) := by
      change Pi.single (M := fun _ : Fin (U.card + 1) => F)
        (rankIdx U σ i) (1 : F) r = (0 : F)
      rw [Pi.single_apply, if_neg hr]
    rw [hzero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ (rankIdx U σ i)) h

/-- An arbitrary coordinate choice gives `E_{0,|U|}` exactly when every
selected rank is the ordered-gap rank in the word, and gives zero otherwise. -/
lemma wordEval_pencilUnit {m : ℕ} (U : Finset (Fin (m + 1)))
    (r : Fin (m + 1) → Fin (U.card + 1)) (τ : Equiv.Perm (Fin (m + 1)))
    (hs : U.card < d) :
    wordEvalPm F (m + 1) d τ (fun i => pencilUnit U hs i (r i)) =
      if (∀ i, r i = rankIdx U τ i) then mu F d (zeroIdx U hs) (cardIdx U hs) else 0 := by
  classical
  by_cases hgood : ∀ i, r i = rankIdx U τ i
  · have hunit : (fun i => pencilUnit U hs i (r i)) = unitPoint F U τ hs := by
      funext i
      rw [← pencilUnit_rankIdx U τ hs i, hgood i]
    rw [hunit, wordEval_unitPoint U τ τ hs, if_pos hgood,
      if_pos (sameBlock_refl U τ)]
  · by_cases hzero : ∃ i : Fin (m + 1), i ∈ U ∧ ¬ (r i).val < U.card
    · obtain ⟨i, hi, hr⟩ := hzero
      have hunit0 : pencilUnit U hs i (r i) = (0 : Matrix (Fin d) (Fin d) F) := by
        simp only [pencilUnit, if_pos hi, dif_neg hr]
      have hword0 : wordEvalPm F (m + 1) d τ
          (fun k => pencilUnit U hs k (r k)) = 0 := by
        rw [wordEvalPm, ← listProd_eq_wordProd]
        apply List.prod_eq_zero
        rw [List.mem_ofFn]
        refine ⟨τ.symm i, ?_⟩
        rw [Equiv.apply_symm_apply]
        exact hunit0
      rw [hword0, if_neg hgood]
    · have hranks : ∀ i : Fin (m + 1), i ∈ U → (r i).val < U.card := by
        intro i hi
        by_contra hri
        exact hzero ⟨i, hi, hri⟩
      let p : Fin (m + 1) → Fin d := fun i => rankVertex U hs (r i)
      let q : Fin (m + 1) → Fin d := fun i =>
        if hi : i ∈ U then
          ⟨(r i).val + 1, by have := hranks i hi; omega⟩
        else rankVertex U hs (r i)
      have hunits : (fun i => pencilUnit U hs i (r i)) =
          (fun i => mu F d (p i) (q i)) := by
        funext i
        by_cases hi : i ∈ U
        · have hri := hranks i hi
          simp only [pencilUnit, if_pos hi, dif_pos hri, p, q, dif_pos hi]
        · simp only [pencilUnit, if_neg hi, p, q, dif_neg hi]
      rw [hunits, wordEvalPm_mu_trail F (by omega : 1 ≤ m + 1) p q τ]
      have htrail : ¬ (∀ j : Fin (m + 1), ∀ hj : j.val + 1 < m + 1,
          q (τ j) = p (τ ⟨j.val + 1, hj⟩)) := by
        intro h
        apply hgood
        have hrankTrail : RankTrail U r τ := by
          intro j hj
          have hh := congrArg Fin.val (h j hj)
          by_cases hjU : τ j ∈ U
          · simpa only [q, p, dif_pos hjU, rankVertex_val, step, if_pos hjU,
              Fin.val_mk] using hh
          · simpa only [q, p, dif_neg hjU, rankVertex_val, step, if_neg hjU,
              Nat.add_zero] using hh
        have heq := rank_eq_before_of_rankTrail U r hranks τ hrankTrail
        intro i
        apply Fin.ext
        have hi := heq (τ.symm i)
        simpa only [Equiv.apply_symm_apply, rankIdx_val] using hi
      rw [if_neg htrail, if_neg hgood]

/-- Evaluation on one arbitrary coordinate choice is a scalar multiple of the
single staircase matrix unit. -/
lemma evalPm_pencilUnit_exists_smul {m : ℕ} (h : Equiv.Perm (Fin (m + 1)) → F)
    (U : Finset (Fin (m + 1))) (r : Fin (m + 1) → Fin (U.card + 1))
    (hs : U.card < d) :
    ∃ a : F, evalPm F (m + 1) d h (fun i => pencilUnit U hs i (r i)) =
      a • mu F d (zeroIdx U hs) (cardIdx U hs) := by
  classical
  let a : F := ∑ τ : Equiv.Perm (Fin (m + 1)),
    if (∀ i, r i = rankIdx U τ i) then h τ else 0
  refine ⟨a, ?_⟩
  unfold evalPm
  calc
    (∑ τ : Equiv.Perm (Fin (m + 1)), h τ •
        wordEvalPm F (m + 1) d τ (fun i => pencilUnit U hs i (r i))) =
        ∑ τ : Equiv.Perm (Fin (m + 1)),
          (if (∀ i, r i = rankIdx U τ i) then h τ else 0) •
            mu F d (zeroIdx U hs) (cardIdx U hs) := by
      apply Finset.sum_congr rfl
      intro τ _
      by_cases hτ : ∀ i, r i = rankIdx U τ i
      · rw [wordEval_pencilUnit U r τ hs, if_pos hτ, if_pos hτ]
      · rw [wordEval_pencilUnit U r τ hs, if_neg hτ, if_neg hτ, smul_zero, zero_smul]
    _ = a • mu F d (zeroIdx U hs) (cardIdx U hs) := by
      dsimp only [a]
      rw [Finset.sum_smul]

/-- Evaluation on the matrix-unit tuple of `σ` is its staircase block sum
times `E_{0,|U|}`. -/
lemma evalPm_unitPoint {m : ℕ} (h : Equiv.Perm (Fin (m + 1)) → F)
    (U : Finset (Fin (m + 1))) (σ : Equiv.Perm (Fin (m + 1))) (hs : U.card < d) :
    evalPm F (m + 1) d h (unitPoint F U σ hs) =
      partSum h U σ • mu F d (zeroIdx U hs) (cardIdx U hs) := by
  classical
  unfold evalPm partSum
  calc
    (∑ τ : Equiv.Perm (Fin (m + 1)), h τ •
        wordEvalPm F (m + 1) d τ (unitPoint F U σ hs)) =
        ∑ τ ∈ Finset.univ.filter (fun τ => SameBlock U σ τ),
          h τ • mu F d (zeroIdx U hs) (cardIdx U hs) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro τ _
      by_cases hτ : SameBlock U σ τ
      · rw [wordEval_unitPoint U σ τ hs, if_pos hτ, if_pos hτ]
      · rw [wordEval_unitPoint U σ τ hs, if_neg hτ, if_neg hτ, smul_zero]
    _ = (∑ τ ∈ Finset.univ.filter (fun τ => SameBlock U σ τ), h τ) •
        mu F d (zeroIdx U hs) (cardIdx U hs) := by
      rw [Finset.sum_smul]

/-- Evaluation at the basis-vector point `rankPoint σ` is the staircase block
sum times `E_{0,|U|}`. -/
lemma evalPm_rankPoint {m : ℕ} (h : Equiv.Perm (Fin (m + 1)) → F)
    (U : Finset (Fin (m + 1))) (σ : Equiv.Perm (Fin (m + 1))) (hs : U.card < d) :
    evalPm F (m + 1) d h (fun i => pencilMatrixLM U hs i (rankPoint U σ i)) =
      partSum h U σ • mu F d (zeroIdx U hs) (cardIdx U hs) := by
  have hfun : (fun i => pencilMatrixLM U hs i (rankPoint U σ i)) =
      unitPoint F U σ hs := by
    funext i
    exact pencilMatrixLM_rankPoint U σ hs i
  rw [hfun]
  exact evalPm_unitPoint h U σ hs

end

end Zpd.PaperM2.StaircasePencil
