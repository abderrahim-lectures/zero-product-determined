import Research.Zpd.PaperNullstellensatzM2SourceTranspositionJoin

/-!
# Two fixed labels appended to the all-transposition joining gadget

This module adds two fixed labels to the contiguous all-transposition
construction. Two fresh matrix vertices force the new labels into an ordered
prefix. The remaining word is exactly the old `Allowed` language. The two
new endpoints are right translates of the old endpoints, rather than the
literal identity and full permutation; their relative transposition distance
is unchanged.
-/

open scoped BigOperators
open Matrix
open Classical

namespace Zpd.PaperM2.FixedTailIntegration

open Zpd.PaperM2.RepairedJoinGadget
open Zpd.PaperM2.LongJoin
open Zpd.PaperM2.SourceTranspositionJoin

noncomputable section

set_option linter.unusedTactic false

variable {F : Type*} [Field F]

/-- Cross-annihilation alone forces a block product to split into an old
prefix and a new suffix. Unlike `LongJoin`, no common avoided vertex or
column-support hypothesis is needed. -/
theorem exists_prefix_suffix_of_blockProd_ne_zero_of_cross
    {α β : Type*} {d : ℕ}
    {x : α → Matrix (Fin d) (Fin d) F}
    {y : β → Matrix (Fin d) (Fin d) F}
    (hcross : ∀ a c, y c * x a = 0)
    {w : List (α ⊕ β)} (hprod : blockProd x y w ≠ 0) :
    ∃ P : List α, ∃ N : List β,
      w = P.map Sum.inl ++ N.map Sum.inr ∧
      blockProd x y w = (P.map x).prod * (N.map y).prod := by
  induction w with
  | nil =>
      refine ⟨[], [], rfl, ?_⟩
      change (1 : Matrix (Fin d) (Fin d) F) = 1 * 1
      rw [mul_one]
  | cons z zs ih =>
      have htail : blockProd x y zs ≠ 0 := by
        intro hz
        apply hprod
        change blockMatrix x y z * blockProd x y zs = 0
        rw [hz, mul_zero]
      obtain ⟨P, N, hsplit, hproduct⟩ := ih htail
      cases z with
      | inl a =>
          refine ⟨a :: P, N, ?_, ?_⟩
          · rw [hsplit]
            rfl
          · change x a * blockProd x y zs = ((a :: P).map x).prod * (N.map y).prod
            rw [hproduct]
            change x a * ((P.map x).prod * (N.map y).prod) =
              (x a * (P.map x).prod) * (N.map y).prod
            rw [mul_assoc]
      | inr c =>
          have hP : P = [] := by
            cases P with
            | nil => rfl
            | cons a P =>
                exfalso
                apply hprod
                change y c * blockProd x y zs = 0
                rw [hproduct]
                change y c * ((x a * (P.map x).prod) * (N.map y).prod) = 0
                have hzero : y c * x a = 0 := hcross a c
                rw [← mul_assoc, ← mul_assoc, hzero, zero_mul, zero_mul]
          subst P
          refine ⟨[], c :: N, ?_, ?_⟩
          · rw [hsplit]
            rfl
          · change y c * blockProd x y zs = (1 : Matrix (Fin d) (Fin d) F) *
                ((c :: N).map y).prod
            rw [hproduct]
            change y c * ((1 : Matrix (Fin d) (Fin d) F) * (N.map y).prod) =
              1 * (y c * (N.map y).prod)
            rw [one_mul, one_mul]

/-- The first new fixed-label matrix, with two fresh vertices `c,b`. -/
def fixedPrefixFirst {d : ℕ} (c b : Fin d) : Matrix (Fin d) (Fin d) F :=
  mu F d c b

/-- The second new fixed-label matrix. -/
def fixedPrefixSecond {d : ℕ} [NeZero d] (b : Fin d) : Matrix (Fin d) (Fin d) F :=
  mu F d b 0

/-- The Boolean-indexed fixed-prefix pair. -/
def fixedPrefixPair {d : ℕ} [NeZero d] (c b : Fin d) : Bool → Matrix (Fin d) (Fin d) F
  | false => fixedPrefixFirst c b
  | true => fixedPrefixSecond b

/-- Active labels retain P140's matrices; out-of-range labels are assigned
zero so the cross-annihilation theorem has no side conditions. -/
def activeMatrix (γ : F) (d k i : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  if i < 2 * (k + 2) then joinMatrix γ d i else 0

/-- Separate the two largest labels from the active labels. -/
def splitFixed (k i : ℕ) : Bool ⊕ ℕ :=
  if i < 2 * (k + 2) then Sum.inr i
  else Sum.inl (if i = 2 * (k + 2) + 1 then true else false)

/-- Reassemble fixed and active labels. -/
def unsplitFixed (k : ℕ) : Bool ⊕ ℕ → ℕ
  | Sum.inl false => 2 * (k + 2)
  | Sum.inl true => 2 * (k + 2) + 1
  | Sum.inr i => i

/-- The ordered prefix occupied by the two fixed labels. -/
def fixedPrefix (k : ℕ) (w : List ℕ) : List ℕ :=
  [2 * (k + 2), 2 * (k + 2) + 1] ++ w

/-- Matrix assignment with the fixed-prefix pair and all active labels. -/
def fixedTailMatrix (γ : F) (d k i : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  blockMatrix
    (fixedPrefixPair (vtx d (k + 2)) (vtx d (k + 3)))
    (activeMatrix γ d k) (splitFixed k i)

/-- Natural-label word evaluation for the fixed-tail assignment. -/
def fixedTailEval (γ : F) (d k : ℕ) (w : List ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) F :=
  joinEval (fixedTailMatrix γ d k) w

/-- Splitting and reassembling is the identity on every valid label. -/
theorem unsplit_splitFixed_of_lt {k i : ℕ} (hi : i < 2 * (k + 2) + 2) :
    unsplitFixed k (splitFixed k i) = i := by
  by_cases hold : i < 2 * (k + 2)
  · simp [splitFixed, unsplitFixed, hold]
  · have hcases : i = 2 * (k + 2) ∨ i = 2 * (k + 2) + 1 := by
      omega; done
    rcases hcases with rfl | rfl <;> simp [splitFixed, unsplitFixed, hold]

/-- An active label in a split word comes from exactly that old label. -/
theorem mem_inr_splitFixed {k a : ℕ} {w : List ℕ}
    (ha : Sum.inr a ∈ w.map (splitFixed k)) : a ∈ w ∧ a < 2 * (k + 2) := by
  obtain ⟨i, hi, heq⟩ := List.mem_map.mp ha
  by_cases hold : i < 2 * (k + 2)
  · simp [splitFixed, hold] at heq
    subst i
    exact ⟨hi, hold⟩
  · simp [splitFixed, hold] at heq

/-- The split block product agrees with the fixed-tail evaluation. -/
theorem blockProd_splitFixed (γ : F) {d k : ℕ} {w : List ℕ}
    (hw : Complete (2 * (k + 2) + 2) w) :
    blockProd (fixedPrefixPair (vtx d (k + 2)) (vtx d (k + 3)))
      (activeMatrix γ d k) (w.map (splitFixed k)) = fixedTailEval γ d k w := by
  unfold blockProd fixedTailEval joinEval fixedTailMatrix
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  have hvalid := (hw.2 i).mp hi
  rfl

/-- Active matrices kill both fixed-prefix matrices on the right. -/
theorem activeMatrix_mul_fixedPrefixPair (γ : F) {d k : ℕ} (hd : k + 3 ≤ d)
    (i : ℕ) (flag : Bool) :
    activeMatrix γ d k i * fixedPrefixPair (vtx d (k + 2)) (vtx d (k + 3)) flag = 0 := by
  have hk2lo : 2 ≤ k + 2 := by
    omega; done
  have hk2d : k + 2 ≤ d := by
    omega; done
  have hk3lo : 2 ≤ k + 3 := by
    omega; done
  cases flag
  · by_cases hi : i < 2 * (k + 2)
    · rw [show fixedPrefixPair (vtx d (k + 2)) (vtx d (k + 3)) false =
          fixedPrefixFirst (vtx d (k + 2)) (vtx d (k + 3)) from rfl]
      rw [activeMatrix, if_pos hi]
      exact mul_mu_eq_zero_of_col
        (avoid_joinMatrix γ (h := k + 2) hk2lo hk2d hi).2
    · rw [activeMatrix, if_neg hi, zero_mul]
  · by_cases hi : i < 2 * (k + 2)
    · rw [show fixedPrefixPair (vtx d (k + 2)) (vtx d (k + 3)) true =
          fixedPrefixSecond (vtx d (k + 3)) from rfl]
      rw [activeMatrix, if_pos hi]
      have hi3 : i < 2 * (k + 3) := by
        omega; done
      exact mul_mu_eq_zero_of_col
        (avoid_joinMatrix γ (h := k + 3) hk3lo hd hi3).2
    · rw [activeMatrix, if_neg hi, zero_mul]

/-- The ordered fixed pair collapses to one matrix unit entering vertex zero. -/
theorem fixedPrefixPair_forward {d : ℕ} [NeZero d] (c b : Fin d) :
    fixedPrefixPair (F := F) c b false * fixedPrefixPair c b true = mu F d c 0 := by
  simp [fixedPrefixPair, fixedPrefixFirst, fixedPrefixSecond, mu_mul]

/-- The reversed fixed pair vanishes when the first fresh vertex is nonzero. -/
theorem fixedPrefixPair_reverse {d : ℕ} [NeZero d] {c b : Fin d} (hc : 0 ≠ c) :
    fixedPrefixPair (F := F) c b true * fixedPrefixPair c b false = 0 := by
  simp [fixedPrefixPair, fixedPrefixFirst, fixedPrefixSecond, mu_mul, hc]

/-- On a complete active word, the active matrices are exactly P140's. -/
theorem listProd_activeMatrix_eq_evalWord (γ : F) {d k : ℕ} {w : List ℕ}
    (hw : Complete (2 * (k + 2)) w) :
    (w.map (activeMatrix γ d k)).prod = evalWord γ d w := by
  unfold evalWord joinEval
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  rw [activeMatrix, if_pos ((hw.2 i).mp hi)]

/-- Moving the fresh pair across the active word preserves completeness. -/
theorem complete_fixedPrefix {k : ℕ} {w : List ℕ}
    (hw : Complete (2 * (k + 2)) w) :
    Complete (2 * (k + 2) + 2) (fixedPrefix k w) := by
  have hp : (fixedPrefix k w).Perm (w ++ [2 * (k + 2), 2 * (k + 2) + 1]) :=
    List.perm_append_comm
  exact Complete.of_perm hp.symm (complete_append_pair hw)

/-- **Two-fixed-label language classifier.** Every nonzero complete word is
an ordered fixed prefix followed by an old `Allowed` word, and its evaluation
is the old evaluation left-multiplied by one entering matrix unit. -/
theorem exists_allowed_of_fixedTailEval_ne_zero (γ : F) {k d : ℕ}
    (hd : k + 3 ≤ d) {w : List ℕ}
    (hw : Complete (2 * (k + 2) + 2) w)
    (hprod : fixedTailEval γ d k w ≠ 0) :
    ∃ p : List ℕ, Allowed k p ∧ w = fixedPrefix k p ∧
      fixedTailEval γ d k w =
        mu F (d + 1) (vtx d (k + 2)) 0 * evalWord γ d p := by
  have hblock : blockProd (fixedPrefixPair (vtx d (k + 2)) (vtx d (k + 3)))
      (activeMatrix γ d k) (w.map (splitFixed k)) ≠ 0 := by
    rw [blockProd_splitFixed γ hw]
    exact hprod
  obtain ⟨P, N, hsplit, hproduct⟩ :=
    exists_prefix_suffix_of_blockProd_ne_zero_of_cross
      (x := fixedPrefixPair (vtx d (k + 2)) (vtx d (k + 3)))
      (y := activeMatrix γ d k)
      (fun flag i => activeMatrix_mul_fixedPrefixPair γ hd i flag) hblock
  rw [blockProd_splitFixed γ hw] at hproduct
  have hnodupMap : (w.map (splitFixed k)).Nodup := by
    apply hw.1.map_on
    intro x hx y hy heq
    have hu := congrArg (unsplitFixed k) heq
    rw [unsplit_splitFixed_of_lt ((hw.2 x).mp hx),
      unsplit_splitFixed_of_lt ((hw.2 y).mp hy)] at hu
    exact hu
  have hnodupSplit : (P.map Sum.inl ++ N.map Sum.inr).Nodup := by
    rwa [← hsplit]
  have hnodupParts := List.nodup_append.mp hnodupSplit
  have hPnodup : P.Nodup := List.Nodup.of_map Sum.inl hnodupParts.1
  have hNnodup : N.Nodup := List.Nodup.of_map Sum.inr hnodupParts.2.1
  have hNcomplete : Complete (2 * (k + 2)) N := by
    refine ⟨hNnodup, ?_⟩
    intro i
    constructor
    · intro hiN
      have ha : Sum.inr i ∈ w.map (splitFixed k) := by
        rw [hsplit]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨i, hiN, rfl⟩)
      exact (mem_inr_splitFixed ha).2
    · intro hi
      have hiTotal : i < 2 * (k + 2) + 2 := by
        omega; done
      have hiw : i ∈ w := (hw.2 i).mpr hiTotal
      have hsplitValue : splitFixed k i = Sum.inr i := by
        simp [splitFixed, hi]
        done
      have ha : Sum.inr i ∈ w.map (splitFixed k) :=
        List.mem_map.mpr ⟨i, hiw, hsplitValue⟩
      rw [hsplit] at ha
      rcases List.mem_append.mp ha with hp | hn
      · obtain ⟨b, _hb, heq⟩ := List.mem_map.mp hp
        cases heq
      · obtain ⟨j, hj, heq⟩ := List.mem_map.mp hn
        cases heq
        exact hj
  have hPall : ∀ flag, flag ∈ P := by
    intro flag
    cases flag with
    | false =>
        have hnBound : 2 * (k + 2) < 2 * (k + 2) + 2 := by
          omega; done
        have hiw : 2 * (k + 2) ∈ w := (hw.2 _).mpr hnBound
        have hc : Sum.inl false ∈ w.map (splitFixed k) := by
          apply List.mem_map.mpr
          refine ⟨2 * (k + 2), hiw, ?_⟩
          simp [splitFixed]
        rw [hsplit] at hc
        rcases List.mem_append.mp hc with hp | hn
        · obtain ⟨b, hb, heq⟩ := List.mem_map.mp hp
          cases heq
          exact hb
        · obtain ⟨j, _hj, heq⟩ := List.mem_map.mp hn
          cases heq
    | true =>
        have hn1Bound : 2 * (k + 2) + 1 < 2 * (k + 2) + 2 := by
          omega; done
        have hiw : 2 * (k + 2) + 1 ∈ w := (hw.2 _).mpr hn1Bound
        have hc : Sum.inl true ∈ w.map (splitFixed k) := by
          apply List.mem_map.mpr
          refine ⟨2 * (k + 2) + 1, hiw, ?_⟩
          simp [splitFixed]
        rw [hsplit] at hc
        rcases List.mem_append.mp hc with hp | hn
        · obtain ⟨b, hb, heq⟩ := List.mem_map.mp hp
          cases heq
          exact hb
        · obtain ⟨j, _hj, heq⟩ := List.mem_map.mp hn
          cases heq
  have hwEq : w = P.map (fun flag => unsplitFixed k (Sum.inl flag)) ++ N := by
    have hu := congrArg (fun L => L.map (unsplitFixed k)) hsplit
    have hleft : (w.map (splitFixed k)).map (unsplitFixed k) = w := by
      rw [List.map_map]
      calc
        w.map (unsplitFixed k ∘ splitFixed k) = w.map id := by
          apply List.map_congr_left
          intro i hi
          exact unsplit_splitFixed_of_lt ((hw.2 i).mp hi)
        _ = w := List.map_id w
    rw [hleft] at hu
    simpa [List.map_map, Function.comp_def, unsplitFixed] using hu
  rcases bool_pair_of_nodup_of_forall_mem hPnodup hPall with hPpair | hPpair
  · subst P
    have hactive : (N.map (activeMatrix γ d k)).prod = evalWord γ d N :=
      listProd_activeMatrix_eq_evalWord γ hNcomplete
    have heval : fixedTailEval γ d k w =
        mu F (d + 1) (vtx d (k + 2)) 0 * evalWord γ d N := by
      rw [hproduct]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [fixedPrefixPair_forward, hactive]
    have hNprod : evalWord γ d N ≠ 0 := by
      intro hzero
      apply hprod
      rw [heval, hzero, mul_zero]
    have hdold : k + 2 ≤ d := by
      omega; done
    have hNallowed : Allowed k N :=
      allowed_of_eval_ne_zero γ k hdold hNcomplete hNprod
    refine ⟨N, hNallowed, ?_, heval⟩
    simpa [fixedPrefix, unsplitFixed] using hwEq
  · subst P
    exfalso
    apply hprod
    rw [hproduct]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hc : (0 : Fin (d + 1)) ≠ vtx d (k + 2) := by
      rw [← vtx_zero d]
      have hdpos : 0 < d + 1 := by
        omega; done
      have hkBound : k + 2 < d + 1 := by
        omega; done
      have hkNe : 0 ≠ k + 2 := by
        omega; done
      exact vtx_ne_vtx_of_lt hdpos hkBound hkNe
    rw [fixedPrefixPair_reverse hc, zero_mul]

/-- Evaluation of a permutation word agrees with `fixedTailEval`. -/
theorem fixedTailEval_ofFn (γ : F) (d k : ℕ)
    (σ : Equiv.Perm (Fin (2 * (k + 2) + 2))) :
    fixedTailEval γ d k (List.ofFn (fun i => (σ i).val)) =
      Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + 2) (d + 1) σ
        (fun i => fixedTailMatrix γ d k i.val) := by
  unfold fixedTailEval joinEval Zpd.PaperM2.wordEvalPm
  rw [← List.ofFn_comp']
  exact listProd_ofFn_eq_wordProd (2 * (k + 2) + 2)
    (fun i => fixedTailMatrix γ d k (σ i).val)

/-- Evaluation of the permutation represented by a complete word. -/
theorem wordEval_fixedTail_wordPerm (γ : F) {d k : ℕ} {w : List ℕ}
    (hw : Complete (2 * (k + 2) + 2) w) :
    Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + 2) (d + 1)
      (wordPerm (2 * (k + 2) + 2) w) (fun i => fixedTailMatrix γ d k i.val) =
        fixedTailEval γ d k w := by
  have h := fixedTailEval_ofFn γ d k (wordPerm (2 * (k + 2) + 2) w)
  rw [← wordPerm_spec hw] at h
  exact h.symm

/-- Direct evaluation of a fixed prefix followed by a complete active word. -/
theorem fixedTailEval_fixedPrefix (γ : F) {d k : ℕ} {w : List ℕ}
    (hw : Complete (2 * (k + 2)) w) :
    fixedTailEval γ d k (fixedPrefix k w) =
      mu F (d + 1) (vtx d (k + 2)) 0 * evalWord γ d w := by
  have hfirst : fixedTailMatrix γ d k (2 * (k + 2)) =
      fixedPrefixPair (vtx d (k + 2)) (vtx d (k + 3)) false := by
    simp [fixedTailMatrix, splitFixed, blockMatrix]
  have hsecond : fixedTailMatrix γ d k (2 * (k + 2) + 1) =
      fixedPrefixPair (vtx d (k + 2)) (vtx d (k + 3)) true := by
    simp [fixedTailMatrix, splitFixed, blockMatrix]
  have htail : (w.map (fixedTailMatrix γ d k)).prod = evalWord γ d w := by
    calc
      (w.map (fixedTailMatrix γ d k)).prod =
          (w.map (activeMatrix γ d k)).prod := by
        apply congrArg List.prod
        apply List.map_congr_left
        intro i hi
        simp [fixedTailMatrix, splitFixed, blockMatrix, (hw.2 i).mp hi]
      _ = evalWord γ d w := listProd_activeMatrix_eq_evalWord γ hw
  unfold fixedTailEval fixedPrefix joinEval
  rw [List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [hfirst, hsecond, fixedPrefixPair_forward, htail]

/-- The right-translated identity endpoint. -/
def fixedTailId (k : ℕ) : Equiv.Perm (Fin (2 * (k + 2) + 2)) :=
  wordPerm (2 * (k + 2) + 2) (fixedPrefix k (idWord k))

/-- The right-translated full-transposition endpoint. -/
def fixedTailFull (k : ℕ) : Equiv.Perm (Fin (2 * (k + 2) + 2)) :=
  wordPerm (2 * (k + 2) + 2) (fixedPrefix k (fullWord k))

/-- Exact evaluation at the right-translated identity endpoint. -/
theorem wordEval_fixedTail_id (γ : F) {k d : ℕ} (hd : k + 2 ≤ d) :
    Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + 2) (d + 1) (fixedTailId k)
      (fun i => fixedTailMatrix γ d k i.val) =
        γ • mu F (d + 1) (vtx d (k + 2)) (vtx d (k + 1)) := by
  unfold fixedTailId
  rw [wordEval_fixedTail_wordPerm (d := d) (k := k) γ
      (complete_fixedPrefix (complete_idWord k)),
    fixedTailEval_fixedPrefix γ (complete_idWord k), evalWord_id γ k hd,
    Matrix.mul_smul, mu_mul]
  rw [vtx_zero, if_pos rfl]

/-- Exact evaluation at the right-translated full endpoint. -/
theorem wordEval_fixedTail_full (γ : F) {k d : ℕ} (hd : k + 2 ≤ d) :
    Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + 2) (d + 1) (fixedTailFull k)
      (fun i => fixedTailMatrix γ d k i.val) =
        mu F (d + 1) (vtx d (k + 2)) (vtx d (k + 1)) := by
  unfold fixedTailFull
  rw [wordEval_fixedTail_wordPerm (d := d) (k := k) γ
      (complete_fixedPrefix (complete_fullWord k)),
    fixedTailEval_fixedPrefix γ (complete_fullWord k), evalWord_full γ k hd, mu_mul]
  rw [vtx_zero, if_pos rfl]

/-- Old swaps fix a fresh prefix and act only on the active suffix. -/
theorem swapWords_prepend_fresh {n : ℕ} {ps : List (ℕ × ℕ)} {v w : List ℕ}
    (hp : ∀ p ∈ ps, p.1 < n ∧ p.2 < n) (hv : ∀ x ∈ v, n ≤ x) :
    swapWords ps (v ++ w) = v ++ swapWords ps w := by
  induction ps generalizing w with
  | nil => rfl
  | cons p ps ih =>
      have hpTail : ∀ q ∈ ps, q.1 < n ∧ q.2 < n := by
        intro q hq
        exact hp q (List.mem_cons_of_mem p hq)
      change swapWord p (swapWords ps (v ++ w)) = _
      rw [ih hpTail]
      unfold swapWord
      rw [List.map_append]
      have hfresh : v.map (Equiv.swap p.1 p.2) = v := by
        calc
          v.map (Equiv.swap p.1 p.2) = v.map id := by
            apply List.map_congr_left
            intro x hx
            apply Equiv.swap_apply_of_ne_of_ne
            · have hx' := hv x hx
              have hp' := (hp p List.mem_cons_self).1
              have hxne : x ≠ p.1 := by
                omega; done
              exact hxne
            · have hx' := hv x hx
              have hp' := (hp p List.mem_cons_self).2
              have hxne : x ≠ p.2 := by
                omega; done
              exact hxne
          _ = v := List.map_id v
      rw [hfresh]
      rfl

/-- Old swaps act componentwise on a fixed-prefix word. -/
theorem swapWords_fixedPrefix {k : ℕ} {ps : List (ℕ × ℕ)} {w : List ℕ}
    (hp : ∀ p ∈ ps, p.1 < 2 * (k + 2) ∧ p.2 < 2 * (k + 2)) :
    swapWords ps (fixedPrefix k w) = fixedPrefix k (swapWords ps w) := by
  apply swapWords_prepend_fresh hp
  intro x hx
  simp only [fixedPrefix, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  have hfresh : x = 2 * (k + 2) ∨ x = 2 * (k + 2) + 1 := by
    simpa using hx
  have hbound : 2 * (k + 2) ≤ x := by
    omega; done
  exact hbound

/-- The enlarged symmetric group is nontrivial. -/
theorem fixedTail_pos (k : ℕ) : 0 < 2 * (k + 2) + 2 := by
  omega; done

/-- A displayed active swap program bounds distance after adding the two
fixed labels. -/
theorem transpositionDistance_fixedPrefix_le {k : ℕ} {w v : List ℕ}
    (hw : Complete (2 * (k + 2)) w) {ps : List (ℕ × ℕ)}
    (hps : GoodSwaps (2 * (k + 2)) ps) (hswap : swapWords ps w = v) :
    Zpd.PaperM2.JoinDistance.transpositionDistance
      (wordPerm (2 * (k + 2) + 2) (fixedPrefix k w))
      (wordPerm (2 * (k + 2) + 2) (fixedPrefix k v)) ≤ ps.length := by
  letI : NeZero (2 * (k + 2) + 2) := ⟨Nat.ne_of_gt (fixedTail_pos k)⟩
  have hnN : 2 * (k + 2) ≤ 2 * (k + 2) + 2 := by
    omega; done
  have hgood : GoodSwaps (2 * (k + 2) + 2) ps :=
    goodSwaps_lift hnN hps
  have hdist := transpositionDistance_wordPerm_swapWords
    (complete_fixedPrefix hw) hgood.1 hgood.2
  rw [swapWords_fixedPrefix (k := k) hps.1, hswap] at hdist
  exact hdist

/-- The canonical adjacent-transposition program still transforms the
right-translated identity endpoint into the full endpoint. -/
theorem transpositionDistance_fixedTail_le (k : ℕ) :
    Zpd.PaperM2.JoinDistance.transpositionDistance (fixedTailId k) (fixedTailFull k) ≤
      k + 2 := by
  have hdist := transpositionDistance_fixedPrefix_le (k := k)
    (w := idWord k) (v := fullWord k) (complete_idWord k)
    (goodSwaps_pairProgram k) (swapWords_pairProgram_id k)
  rw [pairProgram_length] at hdist
  exact hdist

/-- A product of swaps bounded by `n` fixes every label at least `n`. -/
theorem swapProgram_apply_of_fresh {n N : ℕ} [NeZero N] {ps : List (ℕ × ℕ)}
    (hp : ∀ p ∈ ps, p.1 < n ∧ p.2 < n) {x : Fin N} (hx : n ≤ x.val) :
    ((ps.map (finSwapPair N)).prod) x = x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      have hpTail : ∀ q ∈ ps, q.1 < n ∧ q.2 < n := by
        intro q hq
        exact hp q (List.mem_cons_of_mem p hq)
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      rw [ih hpTail]
      apply Fin.ext
      have hxN := x.isLt
      have hp0 := hp p List.mem_cons_self
      have hp1 : p.1 < N := by
        omega; done
      have hp2 : p.2 < N := by
        omega; done
      have hpN : p.1 < N ∧ p.2 < N := ⟨hp1, hp2⟩
      rw [finSwapPair_val (n := N) hpN]
      have hxp1 : x.val ≠ p.1 := by
        omega; done
      have hxp2 : x.val ≠ p.2 := by
        omega; done
      exact Equiv.swap_apply_of_ne_of_ne hxp1 hxp2

/-- The relative endpoint permutation is exactly the active adjacent-swap
product inside the enlarged symmetric group. -/
theorem fixedTailFull_mul_fixedTailId_inv (k : ℕ) :
    letI : NeZero (2 * (k + 2) + 2) := ⟨Nat.ne_of_gt (fixedTail_pos k)⟩
    fixedTailFull k * (fixedTailId k)⁻¹ =
      ((pairProgram k).map (finSwapPair (2 * (k + 2) + 2))).prod := by
  letI : NeZero (2 * (k + 2) + 2) := ⟨Nat.ne_of_gt (fixedTail_pos k)⟩
  have hnN : 2 * (k + 2) ≤ 2 * (k + 2) + 2 := by
    omega; done
  have hgood : GoodSwaps (2 * (k + 2) + 2) (pairProgram k) :=
    goodSwaps_lift hnN (goodSwaps_pairProgram k)
  have hperm := wordPerm_swapWords (complete_fixedPrefix (complete_idWord k)) hgood.1
  rw [swapWords_fixedPrefix (k := k) (goodSwaps_pairProgram k).1,
    swapWords_pairProgram_id] at hperm
  change wordPerm (2 * (k + 2) + 2) (fixedPrefix k (fullWord k)) *
    (wordPerm (2 * (k + 2) + 2) (fixedPrefix k (idWord k)))⁻¹ = _
  rw [hperm]
  group

/-- **The two added labels are fixed by the relative permutation.** -/
theorem fixedTailRelative_apply_of_fresh {k : ℕ}
    {x : Fin (2 * (k + 2) + 2)} (hx : 2 * (k + 2) ≤ x.val) :
    (fixedTailFull k * (fixedTailId k)⁻¹) x = x := by
  letI : NeZero (2 * (k + 2) + 2) := ⟨Nat.ne_of_gt (fixedTail_pos k)⟩
  rw [fixedTailFull_mul_fixedTailId_inv]
  exact swapProgram_apply_of_fresh (n := 2 * (k + 2))
    (goodSwaps_pairProgram k).1 hx

/-- **Strict lens with two fixed labels.** Every nonzero nonendpoint word is
strictly closer than `k+2` to both right-translated endpoints. -/
theorem strict_lens_of_fixedTail_wordEval_ne_zero (γ : F) {k d : ℕ}
    (hd : k + 3 ≤ d) (σ : Equiv.Perm (Fin (2 * (k + 2) + 2)))
    (hprod : Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + 2) (d + 1) σ
      (fun i => fixedTailMatrix γ d k i.val) ≠ 0)
    (hid : σ ≠ fixedTailId k) (hfull : σ ≠ fixedTailFull k) :
    Zpd.PaperM2.JoinDistance.transpositionDistance σ (fixedTailId k) < k + 2 ∧
      Zpd.PaperM2.JoinDistance.transpositionDistance σ (fixedTailFull k) < k + 2 := by
  let w := List.ofFn (fun i => (σ i).val)
  have hw : Complete (2 * (k + 2) + 2) w := complete_ofFn σ
  have hprod' : fixedTailEval γ d k w ≠ 0 := by
    rw [fixedTailEval_ofFn]
    exact hprod
  obtain ⟨p, hp, hwEq, _heval⟩ :=
    exists_allowed_of_fixedTailEval_ne_zero γ hd hw hprod'
  have hσperm : wordPerm (2 * (k + 2) + 2) w = σ := wordPerm_ofFn σ
  have hσEq : σ = wordPerm (2 * (k + 2) + 2) (fixedPrefix k p) := by
    rw [← hσperm, hwEq]
  have hpId : p ≠ idWord k := by
    intro heq
    apply hid
    rw [hσEq, heq]
    rfl
  have hpFull : p ≠ fullWord k := by
    intro heq
    apply hfull
    rw [hσEq, heq]
    rfl
  constructor
  · obtain ⟨ps, hps, hgood, _hlen, hlt⟩ := exists_swaps_to_id hp
    have hdist := transpositionDistance_fixedPrefix_le hp.complete hgood hps
    have hfinal : Zpd.PaperM2.JoinDistance.transpositionDistance
        (wordPerm (2 * (k + 2) + 2) (fixedPrefix k p)) (fixedTailId k) ≤ ps.length := by
      exact hdist
    rw [← hσEq] at hfinal
    exact lt_of_le_of_lt hfinal (hlt hpFull)
  · obtain ⟨ps, hps, hgood, _hlen, hlt⟩ := exists_swaps_to_full hp
    have hdist := transpositionDistance_fixedPrefix_le hp.complete hgood hps
    have hfinal : Zpd.PaperM2.JoinDistance.transpositionDistance
        (wordPerm (2 * (k + 2) + 2) (fixedPrefix k p)) (fixedTailFull k) ≤ ps.length := by
      exact hdist
    rw [← hσEq] at hfinal
    exact lt_of_le_of_lt hfinal (hlt hpId)

/-- If all nonendpoint terms vanish, fixed-tail evaluation is one matrix unit
with the displayed endpoint coefficient. -/
theorem evalPm_fixedTail_eq_endpoint_of_extra (γ : F) {k d : ℕ} (hd : k + 2 ≤ d)
    (hne : fixedTailId k ≠ fixedTailFull k)
    (δ : Equiv.Perm (Fin (2 * (k + 2) + 2)) → F)
    (hzero : ∀ η, η ≠ fixedTailId k → η ≠ fixedTailFull k →
      δ η • Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + 2) (d + 1) η
        (fun i => fixedTailMatrix γ d k i.val) = 0) :
    Zpd.PaperM2.evalPm F (2 * (k + 2) + 2) (d + 1) δ
        (fun i => fixedTailMatrix γ d k i.val) =
      (δ (fixedTailId k) * γ + δ (fixedTailFull k)) •
        mu F (d + 1) (vtx d (k + 2)) (vtx d (k + 1)) := by
  have hsum : (∑ η, δ η • Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + 2) (d + 1) η
      (fun i => fixedTailMatrix γ d k i.val)) =
      δ (fixedTailId k) • Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + 2) (d + 1)
          (fixedTailId k) (fun i => fixedTailMatrix γ d k i.val) +
        δ (fixedTailFull k) • Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + 2) (d + 1)
          (fixedTailFull k) (fun i => fixedTailMatrix γ d k i.val) := by
    have hsub : ({fixedTailId k, fixedTailFull k} :
        Finset (Equiv.Perm (Fin (2 * (k + 2) + 2)))) ⊆ Finset.univ := Finset.subset_univ _
    have htwo := Finset.sum_subset hsub (fun η _hηuniv hηpair => by
      have hη1 : η ≠ fixedTailId k := by
        intro h
        subst η
        exact hηpair (Finset.mem_insert_self (fixedTailId k) {fixedTailFull k})
      have hητ : η ≠ fixedTailFull k := by
        intro h
        subst η
        exact hηpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact hzero η hη1 hητ)
    rw [Finset.sum_pair hne] at htwo
    exact htwo.symm
  unfold Zpd.PaperM2.evalPm
  rw [hsum, wordEval_fixedTail_id γ hd, wordEval_fixedTail_full γ hd,
    smul_smul, add_smul]

/-- **All-transposition minimal-pair exclusion with two fixed labels.**  No
closest unequal-scalar pair can have the two right-translated endpoints.
The active transposition distance `k+2` is unchanged. -/
theorem false_of_minimal_scalar_pair_allTranspositions_twoFixedPoints
    {k d : ℕ} (hd : k + 3 ≤ d)
    (α β lam : Equiv.Perm (Fin (2 * (k + 2) + 2)) → F)
    (hσ : α (fixedTailId k) ≠ 0) (hτ : α (fixedTailFull k) ≠ 0)
    (hst : lam (fixedTailId k) ≠ lam (fixedTailFull k))
    (hmin : ∀ π₁ π₂, α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
      k + 2 ≤ Zpd.PaperM2.JoinDistance.transpositionDistance π₁ π₂)
    (hβ : ∀ η, β η = lam η * α η)
    (hZ : Zpd.PaperM2.ZPm F (2 * (k + 2) + 2) (d + 1) α ⊆
      Zpd.PaperM2.ZPm F (2 * (k + 2) + 2) (d + 1) β) : False := by
  let γ : F := -(α (fixedTailFull k) / α (fixedTailId k))
  have hne : fixedTailId k ≠ fixedTailFull k := by
    intro heq
    apply hst
    rw [heq]
  have hcoef : ∀ η, η ≠ fixedTailId k → η ≠ fixedTailFull k →
      Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + 2) (d + 1) η
        (fun i => fixedTailMatrix γ d k i.val) ≠ 0 → α η = 0 := by
    intro η hη1 hητ hEval
    have hlens := strict_lens_of_fixedTail_wordEval_ne_zero γ hd η hEval hη1 hητ
    exact Zpd.PaperM2.TranspositionSync.eq_zero_of_minimal_scalar_pair_of_dist_lt_of_dist_lt
      α lam (fun σ τ => Zpd.PaperM2.JoinDistance.transpositionDistance σ τ)
      hmin hσ hτ hst hlens.1 hlens.2
  have hzeroα : ∀ η, η ≠ fixedTailId k → η ≠ fixedTailFull k →
      α η • Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + 2) (d + 1) η
        (fun i => fixedTailMatrix γ d k i.val) = 0 := by
    intro η hη1 hητ
    by_cases hEval : Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + 2) (d + 1) η
        (fun i => fixedTailMatrix γ d k i.val) = 0
    · rw [hEval, smul_zero]
    · rw [hcoef η hη1 hητ hEval, zero_smul]
  have hzeroβ : ∀ η, η ≠ fixedTailId k → η ≠ fixedTailFull k →
      β η • Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + 2) (d + 1) η
        (fun i => fixedTailMatrix γ d k i.val) = 0 := by
    intro η hη1 hητ
    by_cases hEval : Zpd.PaperM2.wordEvalPm F (2 * (k + 2) + 2) (d + 1) η
        (fun i => fixedTailMatrix γ d k i.val) = 0
    · rw [hEval, smul_zero]
    · rw [hβ η, hcoef η hη1 hητ hEval, mul_zero, zero_smul]
  have hdold : k + 2 ≤ d := by
    omega; done
  have hscalarα : α (fixedTailId k) * γ + α (fixedTailFull k) = 0 := by
    dsimp [γ]
    field_simp [hσ]
    ring
  have hαzero : Zpd.PaperM2.evalPm F (2 * (k + 2) + 2) (d + 1) α
      (fun i => fixedTailMatrix γ d k i.val) = 0 := by
    rw [evalPm_fixedTail_eq_endpoint_of_extra γ hdold hne α hzeroα,
      hscalarα, zero_smul]
  have hβzero : Zpd.PaperM2.evalPm F (2 * (k + 2) + 2) (d + 1) β
      (fun i => fixedTailMatrix γ d k i.val) = 0 := hZ hαzero
  rw [evalPm_fixedTail_eq_endpoint_of_extra γ hdold hne β hzeroβ] at hβzero
  have hscalarβ : β (fixedTailId k) * γ + β (fixedTailFull k) = 0 :=
    smul_mu_eq_zero F hβzero
  rw [hβ (fixedTailId k), hβ (fixedTailFull k)] at hscalarβ
  have hfactor : (lam (fixedTailId k) - lam (fixedTailFull k)) *
      (α (fixedTailId k) * γ) = 0 := by
    linear_combination hscalarβ - lam (fixedTailFull k) * hscalarα
  have hαγ : α (fixedTailId k) * γ ≠ 0 := by
    intro hzero
    have hzeroτ : α (fixedTailFull k) = 0 := by
      rw [hzero, zero_add] at hscalarα
      exact hscalarα
    exact hτ hzeroτ
  have hdiff : lam (fixedTailId k) - lam (fixedTailFull k) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hαγ
  exact hst (sub_eq_zero.mp hdiff)

/-- Source-range form of the two-fixed-point exclusion.  The displayed
inequality is exactly `m < 2*D-3` for `m=2*(k+2)+2` and matrix dimension
`D=d+1`; it supplies the two fresh vertices used by the construction. -/
theorem false_of_minimal_scalar_pair_allTranspositions_twoFixedPoints_of_sourceRange
    {k d : ℕ} (hsource : 2 * (k + 2) + 2 < 2 * (d + 1) - 3)
    (α β lam : Equiv.Perm (Fin (2 * (k + 2) + 2)) → F)
    (hσ : α (fixedTailId k) ≠ 0) (hτ : α (fixedTailFull k) ≠ 0)
    (hst : lam (fixedTailId k) ≠ lam (fixedTailFull k))
    (hmin : ∀ π₁ π₂, α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
      k + 2 ≤ Zpd.PaperM2.JoinDistance.transpositionDistance π₁ π₂)
    (hβ : ∀ η, β η = lam η * α η)
    (hZ : Zpd.PaperM2.ZPm F (2 * (k + 2) + 2) (d + 1) α ⊆
      Zpd.PaperM2.ZPm F (2 * (k + 2) + 2) (d + 1) β) : False := by
  have hd : k + 3 ≤ d := by
    omega; done
  exact false_of_minimal_scalar_pair_allTranspositions_twoFixedPoints hd
    α β lam hσ hτ hst hmin hβ hZ

end

end Zpd.PaperM2.FixedTailIntegration
