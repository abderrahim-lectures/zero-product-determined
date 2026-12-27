import Research.Zpd.PaperNullstellensatzM2ResidualRunCover
import Research.Zpd.PaperNullstellensatzM2OddGapGeneral

/-!
# Run-cover cost and odd staircase gaps

This module proves the exact identity
`2 * runCoverBound σ T + oddGapCount T σ = m + T.card` and derives the
resulting lower bound on odd gaps at every nonzero residual coefficient.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.RunGap

open Zpd.PaperM2.PartitionKernel

open Zpd.PaperM2.PartitionKernel

variable {m : ℕ}

/-- Number of retained labels before `x` in a finite word. -/
def beforeList (T : Finset (Fin m)) : List (Fin m) → Fin m → ℕ
  | [], _ => 0
  | a :: l, x =>
      if a = x then 0
      else (if a ∈ T then 1 else 0) + beforeList T l x

/-- Number of odd unforced runs, including an initial run of length `k`. -/
def oddRunCount (T : Finset (Fin m)) : List (Fin m) → ℕ → ℕ
  | [], k => k % 2
  | a :: l, k =>
      if a ∈ T then k % 2 + oddRunCount T l 0
      else oddRunCount T l (k + 1)

/-- The recursive run cost and odd-run count account exactly for all labels,
all retained labels, and the initial run length. -/
lemma two_mul_runCoverCost_add_oddRunCount (T : Finset (Fin m)) :
    ∀ (l : List (Fin m)) (k : ℕ),
      2 * runCoverCost T l k + oddRunCount T l k =
        l.length + l.countP (fun a => decide (a ∈ T)) + k := by
  intro l
  induction l with
  | nil =>
      intro k
      have hdiv := Nat.mod_add_div k 2
      simp only [runCoverCost, oddRunCount, List.length_nil, List.countP_nil,
        Nat.zero_add]
      have hfinal : 2 * (k / 2) + k % 2 = k := by omega
      exact hfinal
  | cons a l ih =>
      intro k
      by_cases ha : a ∈ T
      · have hih := ih 0
        have hdiv := Nat.mod_add_div k 2
        rw [runCoverCost, oddRunCount, if_pos ha, if_pos ha, List.countP_cons]
        simp only [ha, decide_true, if_true, List.length_cons]
        have hfinal : 2 * (k / 2 + 1 + runCoverCost T l 0) +
            (k % 2 + oddRunCount T l 0) =
            (l.length + 1) + (l.countP (fun x => decide (x ∈ T)) + 1) + k := by omega
        exact hfinal
      · have hih := ih (k + 1)
        have hcount : (a :: l).countP (fun x => decide (x ∈ T)) =
            l.countP (fun x => decide (x ∈ T)) := by
          rw [List.countP_cons]
          simp only [ha, decide_false, Bool.false_eq_true, if_false, Nat.add_zero]
        rw [runCoverCost, oddRunCount, if_neg ha, if_neg ha, hcount]
        simp only [List.length_cons]
        have hfinal : 2 * runCoverCost T l (k + 1) + oddRunCount T l (k + 1) =
            (l.length + 1) + l.countP (fun x => decide (x ∈ T)) + k := by omega
        exact hfinal

/-- `beforeList` is the retained-label count in the prefix before the first
occurrence of `x`. -/
lemma beforeList_eq_countP_take_idxOf (T : Finset (Fin m)) :
    ∀ (l : List (Fin m)) (x : Fin m),
      beforeList T l x =
        (l.take (l.idxOf x)).countP (fun a => decide (a ∈ T)) := by
  intro l
  induction l with
  | nil =>
      intro x
      rfl
  | cons a l ih =>
      intro x
      by_cases hax : a = x
      · subst x
        simp [beforeList, List.idxOf_cons_eq]
      · rw [beforeList, if_neg hax, ih, List.idxOf_cons_ne _ hax,
          List.take_succ_cons, List.countP_cons]
        by_cases ha : a ∈ T <;> simp [ha, Nat.add_comm]

end Zpd.PaperM2.RunGap

namespace Zpd.PaperM2.RunGap

open Zpd.PaperM2.PartitionKernel

/-- Gap counts for a word with an initial run of length `k`. -/
def gapCardFrom (T : Finset (Fin m)) (l : List (Fin m)) (k j : ℕ) : ℕ :=
  (if j = 0 then k else 0) +
    l.countP (fun x => decide (x ∉ T ∧ beforeList T l x = j))

/-- Sum of the residues of all gap counts, including the initial run. -/
def oddGapFrom (T : Finset (Fin m)) (l : List (Fin m)) (k : ℕ) : ℕ :=
  ∑ j : Fin (l.countP (fun a => decide (a ∈ T)) + 1),
    gapCardFrom T l k j.val % 2

/-- A retained head creates a new empty-first-gap boundary: the initial run is
the new zeroth gap and all old gaps shift by one. -/
lemma gapCardFrom_cons_mem_zero {T : Finset (Fin m)} {a : Fin m}
    (ha : a ∈ T) (l : List (Fin m)) (k : ℕ) :
    gapCardFrom T (a :: l) k 0 = k := by
  unfold gapCardFrom
  have hcount : (a :: l).countP
      (fun x => decide (x ∉ T ∧ beforeList T (a :: l) x = 0)) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [ha]
    · simp only [decide_eq_true_eq]
      rintro ⟨hxT, hb⟩
      have hax : a ≠ x := by
        intro h
        subst x
        exact hxT ha
      rw [beforeList, if_neg hax, if_pos ha] at hb
      have hpos : 0 < 1 + beforeList T l x := by omega
      have hfinal : False := by omega
      exact hfinal
  rw [if_pos rfl, hcount, Nat.add_zero]

/-- The successor-gap formula after a retained head. -/
lemma gapCardFrom_cons_mem_succ {T : Finset (Fin m)} {a : Fin m}
    (ha : a ∈ T) (l : List (Fin m)) (k j : ℕ) :
    gapCardFrom T (a :: l) k (j + 1) = gapCardFrom T l 0 j := by
  unfold gapCardFrom
  have hjs : ¬j + 1 = 0 := by omega
  have hinit : (if j = 0 then 0 else 0) = 0 := by
    by_cases hj : j = 0
    · rw [if_pos hj]
    · rw [if_neg hj]
  rw [if_neg hjs, hinit, Nat.add_zero, Nat.add_zero, Nat.zero_add, Nat.zero_add,
    List.countP_cons]
  have htail : l.countP
      (fun x => decide (x ∉ T ∧ beforeList T (a :: l) x = j + 1)) =
      l.countP (fun x => decide (x ∉ T ∧ beforeList T l x = j)) := by
    apply List.countP_congr
    intro x hx
    by_cases hax : a = x
    · subst x
      simp [ha]
    · rw [beforeList, if_neg hax, if_pos ha]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨hxT, hb⟩
        have hbefore : beforeList T l x = j := by omega
        exact ⟨hxT, hbefore⟩
      · rintro ⟨hxT, hb⟩
        have hbefore : 1 + beforeList T l x = j + 1 := by omega
        exact ⟨hxT, hbefore⟩
  rw [htail]
  simp [ha]

/-- An outside head merely joins the initial run.  Nonrecurrence of the head
is needed so that `beforeList` on the tail is unchanged. -/
lemma gapCardFrom_cons_notMem {T : Finset (Fin m)} {a : Fin m} {l : List (Fin m)}
    (ha : a ∉ T) (haL : a ∉ l) (k j : ℕ) :
    gapCardFrom T (a :: l) k j = gapCardFrom T l (k + 1) j := by
  have hcount : (a :: l).countP
      (fun x => decide (x ∉ T ∧ beforeList T (a :: l) x = j)) =
      l.countP (fun x => decide (x ∉ T ∧ beforeList T l x = j)) +
        (if j = 0 then 1 else 0) := by
    rw [List.countP_cons]
    have htail : l.countP
        (fun x => decide (x ∉ T ∧ beforeList T (a :: l) x = j)) =
        l.countP (fun x => decide (x ∉ T ∧ beforeList T l x = j)) := by
      apply List.countP_congr
      intro x hx
      have hax : a ≠ x := by
        intro h
        subst x
        exact haL hx
      rw [beforeList, if_neg hax, if_neg ha, Nat.zero_add]
    rw [htail]
    by_cases hj : j = 0
    · subst j
      simp [beforeList, ha]
    · simp [beforeList, ha, hj, eq_comm]
  unfold gapCardFrom
  rw [hcount]
  by_cases hj : j = 0
  · subst j
    rw [if_pos rfl, if_pos rfl]
    have h : k + (l.countP (fun x => decide (x ∉ T ∧ beforeList T l x = 0)) + 1) =
        k + 1 + l.countP (fun x => decide (x ∉ T ∧ beforeList T l x = 0)) := by omega
    exact h
  · simp only [if_neg hj, Nat.add_zero, Nat.zero_add]

/-- Odd run count agrees with the sum of gap residues for nodup words. -/
lemma oddRunCount_eq_oddGapFrom (T : Finset (Fin m)) :
    ∀ (l : List (Fin m)), l.Nodup → ∀ (k : ℕ),
      oddRunCount T l k = oddGapFrom T l k := by
  intro l
  induction l with
  | nil =>
      intro _hnodup k
      rw [oddRunCount]
      unfold oddGapFrom
      rw [List.countP_nil, Nat.zero_add, Fin.sum_univ_succ]
      simp [gapCardFrom]
  | cons a l ih =>
      intro hnodup k
      rw [List.nodup_cons] at hnodup
      by_cases ha : a ∈ T
      · have hcount : (a :: l).countP (fun x => decide (x ∈ T)) =
            l.countP (fun x => decide (x ∈ T)) + 1 := by
          rw [List.countP_cons]
          simp only [ha, decide_true, if_true]
        have hgap : oddGapFrom T (a :: l) k = k % 2 + oddGapFrom T l 0 := by
          unfold oddGapFrom
          rw [hcount, Fin.sum_univ_succ, Fin.val_zero, gapCardFrom_cons_mem_zero ha]
          congr 1
          apply Finset.sum_congr rfl
          intro j _hj
          rw [Fin.val_succ, gapCardFrom_cons_mem_succ ha]
        rw [oddRunCount, if_pos ha, ih hnodup.2 0, hgap]
      · have hcount : (a :: l).countP (fun x => decide (x ∈ T)) =
            l.countP (fun x => decide (x ∈ T)) := by
          rw [List.countP_cons]
          simp only [ha, decide_false, Bool.false_eq_true, if_false, Nat.add_zero]
        have hgap : oddGapFrom T (a :: l) k = oddGapFrom T l (k + 1) := by
          unfold oddGapFrom
          rw [hcount]
          apply Finset.sum_congr rfl
          intro j _hj
          rw [gapCardFrom_cons_notMem ha hnodup.1]
        rw [oddRunCount, if_neg ha, ih hnodup.2 (k + 1), hgap]

end Zpd.PaperM2.RunGap

namespace Zpd.PaperM2.RunGap

open Zpd.PaperM2.PartitionKernel

/-- The index of a label in the word of a permutation is its inverse position. -/
lemma idxOf_ofFn_perm (σ : Equiv.Perm (Fin m)) (x : Fin m) :
    (List.ofFn σ).idxOf x = (σ.symm x).val := by
  have hnodup : (List.ofFn σ).Nodup :=
    List.nodup_ofFn_ofInjective σ.injective
  have hpos : (σ.symm x).val < (List.ofFn σ).length := by
    rw [List.length_ofFn]
    exact (σ.symm x).isLt
  have h := hnodup.idxOf_getElem (σ.symm x).val hpos
  have hget : (List.ofFn σ)[(σ.symm x).val] = x := by
    rw [List.getElem_ofFn]
    exact σ.apply_symm_apply x
  rw [hget] at h
  exact h

/-- Membership in the positional prefix is exactly inverse-position order. -/
lemma mem_take_ofFn_perm_iff (σ : Equiv.Perm (Fin m)) (x u : Fin m) :
    u ∈ (List.ofFn σ).take (σ.symm x).val ↔
      (σ.symm u).val < (σ.symm x).val := by
  have hnodup : (List.ofFn σ).Nodup :=
    List.nodup_ofFn_ofInjective σ.injective
  have hlen : (σ.symm x).val ≤ (List.ofFn σ).length := by
    rw [List.length_ofFn]
    exact Nat.le_of_lt (σ.symm x).isLt
  constructor
  · intro hu
    rw [List.mem_iff_getElem] at hu
    obtain ⟨i, hi, hget⟩ := hu
    rw [List.length_take, Nat.min_eq_left hlen] at hi
    have hilt : i < (List.ofFn σ).length := lt_of_lt_of_le hi hlen
    rw [List.getElem_take] at hget
    have hiIdx := hnodup.idxOf_getElem i hilt
    rw [hget] at hiIdx
    have hiu : (σ.symm u).val = i :=
      (idxOf_ofFn_perm σ u).symm.trans hiIdx
    have hfinal : (σ.symm u).val < (σ.symm x).val := by omega
    exact hfinal
  · intro hlt
    rw [List.mem_iff_getElem]
    have hilt : (σ.symm u).val < (List.ofFn σ).length := by
      rw [List.length_ofFn]
      exact (σ.symm u).isLt
    have hiTake : (σ.symm u).val <
        ((List.ofFn σ).take (σ.symm x).val).length := by
      rw [List.length_take, Nat.min_eq_left hlen]
      exact hlt
    refine ⟨(σ.symm u).val, hiTake, ?_⟩
    rw [List.getElem_take, List.getElem_ofFn]
    exact σ.apply_symm_apply u

/-- The recursive list count agrees with canonical `before` on permutation
words. -/
lemma beforeList_ofFn (T : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) (x : Fin m) :
    beforeList T (List.ofFn σ) x = before T σ x := by
  have hnodup : (List.ofFn σ).Nodup :=
    List.nodup_ofFn_ofInjective σ.injective
  have htakeNodup : ((List.ofFn σ).take (σ.symm x).val).Nodup :=
    List.Nodup.sublist (List.take_sublist _ _) hnodup
  have hcard := htakeNodup.card_eq_countP (P := fun u => u ∈ T)
  have hset : ((List.ofFn σ).take (σ.symm x).val).toFinset.filter
      (fun u => u ∈ T) = T.filter (fun u => (σ.symm u).val < (σ.symm x).val) := by
    ext u
    simp only [Finset.mem_filter, List.mem_toFinset]
    rw [mem_take_ofFn_perm_iff]
    exact and_comm
  rw [beforeList_eq_countP_take_idxOf, idxOf_ofFn_perm, ← hcard, hset]
  rfl

/-- At initial offset zero, the list gap count is the canonical staircase gap
count on a permutation word. -/
lemma gapCardFrom_zero_ofFn (T : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) (j : ℕ) :
    gapCardFrom T (List.ofFn σ) 0 j = gapCard T σ j := by
  have hnodup : (List.ofFn σ).Nodup :=
    List.nodup_ofFn_ofInjective σ.injective
  have hto : (List.ofFn σ).toFinset = (Finset.univ : Finset (Fin m)) := by
    ext x
    simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_univ, iff_true]
    exact ⟨σ.symm x, σ.apply_symm_apply x⟩
  have hcard := hnodup.card_eq_countP
    (P := fun x => x ∉ T ∧ before T σ x = j)
  rw [hto] at hcard
  have hzero : (if j = 0 then 0 else 0) = 0 := by
    by_cases hj : j = 0
    · rw [if_pos hj]
    · rw [if_neg hj]
  unfold gapCardFrom gapCard
  rw [hzero, Nat.zero_add, hcard]
  apply List.countP_congr
  intro x _hx
  rw [beforeList_ofFn]

/-- The list odd-gap sum specializes to `oddGapCount`. -/
lemma oddGapFrom_zero_ofFn (T : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    oddGapFrom T (List.ofFn σ) 0 = oddGapCount T σ := by
  unfold oddGapFrom oddGapCount gapVector
  rw [countP_ofFn_forced]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [gapCardFrom_zero_ofFn]

/-- **Exact run-cover/odd-gap identity.**  Doubling the run-cover cost and
adding the number of odd staircase gaps accounts for every label once and
every retained label once more. -/
lemma two_mul_runCoverBound_add_oddGapCount (σ : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) :
    2 * runCoverBound σ T + oddGapCount T σ = m + T.card := by
  have hnodup : (List.ofFn σ).Nodup :=
    List.nodup_ofFn_ofInjective σ.injective
  have hcost := two_mul_runCoverCost_add_oddRunCount T (List.ofFn σ) 0
  have hodd : oddRunCount T (List.ofFn σ) 0 = oddGapCount T σ :=
    (oddRunCount_eq_oddGapFrom T (List.ofFn σ) hnodup 0).trans
      (oddGapFrom_zero_ofFn T σ)
  rw [runCoverBound, ← hodd]
  have hright : (List.ofFn σ).length +
      (List.ofFn σ).countP (fun a => decide (a ∈ T)) + 0 = m + T.card := by
    rw [List.length_ofFn, countP_ofFn_forced, Nat.add_zero]
  rw [hright] at hcost
  exact hcost

/-- Every nonzero residual coefficient obeys the corresponding odd-gap
upper bound. -/
lemma two_mul_add_oddGapCount_le_of_residual_apply_ne_zero
    {d : ℕ} {F : Type*} [Field F]
    {α β : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)} {lam : F}
    {σ : Equiv.Perm (Fin m)}
    (hP : PartitionProp α β d) (hTdet : Detected α T)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    (hσ : residual α β lam σ ≠ 0) :
    2 * d + oddGapCount T σ ≤ m + T.card := by
  have hbound := Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
    hP hTdet hT hσ
  have hid := two_mul_runCoverBound_add_oddGapCount σ T
  have hmul : 2 * d ≤ 2 * runCoverBound σ T := Nat.mul_le_mul_left 2 hbound
  have hfinal : 2 * d + oddGapCount T σ ≤ m + T.card := by omega
  exact hfinal

/-- At the even boundary `m = 2*q`, `d = q+2`, every nonzero residual
coefficient has at most `|T|-4` odd gaps, written without truncated
subtraction. -/
lemma oddGapCount_add_four_le_card_of_residual_apply_ne_zero
    {q : ℕ} {F : Type*} [Field F]
    {α β : Equiv.Perm (Fin (2 * q)) → F} {T : Finset (Fin (2 * q))} {lam : F}
    {σ : Equiv.Perm (Fin (2 * q))}
    (hP : PartitionProp α β (q + 2)) (hTdet : Detected α T)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    (hσ : residual α β lam σ ≠ 0) :
    oddGapCount T σ + 4 ≤ T.card := by
  have h := two_mul_add_oddGapCount_le_of_residual_apply_ne_zero hP hTdet hT hσ
  have hfinal : oddGapCount T σ + 4 ≤ T.card := by omega
  exact hfinal

end Zpd.PaperM2.RunGap
