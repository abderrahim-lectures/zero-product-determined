import Research.Zpd.PaperNullstellensatzM2ResidualRunCover
import Research.Zpd.PaperNullstellensatzM2NearTopOddGap

/-!
# Exact parity defect of the run-cover bound

The run-cover bound counts every forced label and half of every maximal
unforced run, rounded down.  `oddRunCount` records the corresponding rounding
defect.  The exact identity proved here is

  `2 * runCoverBound σ T + oddRunCount T (List.ofFn σ) 0 = m + T.card`.

Consequently, when `m + T.card = 2 * d`, every support word of a residual has
zero odd-run defect.  This is the list-run form of the equality case at the
first open even stratum `(m,q,t) = (10,5,4)`, where `d = q + 2` and
`|T| = 4`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m d : ℕ} {F : Type*} [Field F]

/-- The number of odd maximal unforced runs, with `k` the length of the
currently open run.  At a forced label the current run is completed; at the
end of the word the final run is completed. -/
def oddRunCount {m : ℕ} (T : Finset (Fin m)) : List (Fin m) → ℕ → ℕ
  | [], k => k % 2
  | x :: xs, k =>
      if x ∈ T then k % 2 + oddRunCount T xs 0
      else oddRunCount T xs (k + 1)

/-- Exact generalized run-cost identity.  The right-hand side counts forced
and unforced entries separately, so no permutation hypothesis is needed. -/
lemma two_mul_runCoverCost_add_oddRunCount {m : ℕ} (T : Finset (Fin m)) :
    ∀ (l : List (Fin m)) (k : ℕ),
      2 * runCoverCost T l k + oddRunCount T l k =
        2 * l.countP (fun x => decide (x ∈ T)) + k +
          l.countP (fun x => decide (x ∉ T)) := by
  intro l
  induction l with
  | nil =>
      intro k
      simp only [runCoverCost, oddRunCount, List.countP_nil, Nat.mul_zero,
        Nat.add_zero, Nat.zero_add]
      have hclose : 2 * (k / 2) + k % 2 = k := by omega
      exact hclose
  | cons x xs ih =>
      intro k
      by_cases hx : x ∈ T
      · have htail := ih 0
        have hforced :
            (x :: xs).countP (fun y => decide (y ∈ T)) =
              xs.countP (fun y => decide (y ∈ T)) + 1 := by
          simp [List.countP_cons, hx]
        have hunforced :
            (x :: xs).countP (fun y => decide (y ∉ T)) =
              xs.countP (fun y => decide (y ∉ T)) := by
          simp [List.countP_cons, hx]
        rw [runCoverCost, oddRunCount, hforced, hunforced]
        simp only [if_pos hx]
        have hclose :
            2 * (k / 2 + 1 + runCoverCost T xs 0) +
                (k % 2 + oddRunCount T xs 0) =
              2 * (xs.countP (fun y => decide (y ∈ T)) + 1) + k +
                xs.countP (fun y => decide (y ∉ T)) := by
          exact by omega
        exact hclose
      · have htail := ih (k + 1)
        have hforced :
            (x :: xs).countP (fun y => decide (y ∈ T)) =
              xs.countP (fun y => decide (y ∈ T)) := by
          simp [List.countP_cons, hx]
        have hunforced :
            (x :: xs).countP (fun y => decide (y ∉ T)) =
              xs.countP (fun y => decide (y ∉ T)) + 1 := by
          simp [List.countP_cons, hx]
        rw [runCoverCost, oddRunCount, hforced, hunforced]
        simp only [if_neg hx]
        have hclose :
            2 * runCoverCost T xs (k + 1) + oddRunCount T xs (k + 1) =
              2 * xs.countP (fun y => decide (y ∈ T)) + k +
                (xs.countP (fun y => decide (y ∉ T)) + 1) := by
          exact by omega
        exact hclose

/-- The number of unforced positions in a permutation word is `m - |T|`. -/
lemma countP_ofFn_unforced {m : ℕ} (σ : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) :
    (List.ofFn σ).countP (fun x => decide (x ∉ T)) = m - T.card := by
  rw [List.countP_ofFn]
  simp only [decide_eq_true_eq]
  have hbij :
      (Finset.univ.filter (fun i : Fin m => σ i ∉ T)).card = Tᶜ.card := by
    apply Finset.card_bij (fun i _ => σ i)
    · intro i hi
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl] using hi
    · intro i _hi j _hj hij
      exact σ.injective hij
    · intro j hj
      refine ⟨σ.symm j, ?_, Equiv.apply_symm_apply σ j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Equiv.apply_symm_apply]
      simpa only [Finset.mem_compl] using hj
  rw [hbij, Finset.card_compl, Fintype.card_fin]

/-- The exact parity defect of the run-cover bound on a permutation word. -/
theorem two_mul_runCoverBound_add_oddRunCount {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    2 * runCoverBound σ T + oddRunCount T (List.ofFn σ) 0 = m + T.card := by
  have h := two_mul_runCoverCost_add_oddRunCount T (List.ofFn σ) 0
  rw [countP_ofFn_forced, countP_ofFn_unforced] at h
  have hcard : T.card ≤ m := by
    have hle := Finset.card_le_card (Finset.subset_univ T)
    simpa only [Finset.card_univ, Fintype.card_fin] using hle
  unfold runCoverBound
  have hclose :
      2 * runCoverCost T (List.ofFn σ) 0 + oddRunCount T (List.ofFn σ) 0 =
        m + T.card := by
    exact by omega
  exact hclose

/-- Maximal run-cover cost forces every maximal unforced run to have even
length. -/
theorem oddRunCount_eq_zero_of_two_mul_runCoverBound_eq {m : ℕ}
    {σ : Equiv.Perm (Fin m)} {T : Finset (Fin m)}
    (h : 2 * runCoverBound σ T = m + T.card) :
    oddRunCount T (List.ofFn σ) 0 = 0 := by
  have hid := two_mul_runCoverBound_add_oddRunCount σ T
  have hclose : oddRunCount T (List.ofFn σ) 0 = 0 := by omega
  exact hclose

/-- Residual support has no odd-run defect when the global parity bound is
exactly `d`.  In particular this applies to every residual support word at
`(m,d,|T|) = (10,7,4)`, the equality case of the first intermediate even
stratum. -/
theorem oddRunCount_eq_zero_of_residual_support_of_two_mul
    {m d : ℕ} {F : Type*} [Field F]
    {α β : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)} {lam : F}
    {σ : Equiv.Perm (Fin m)}
    (hP : PartitionProp α β d) (hTdet : Detected α T)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    (hσ : residual α β lam σ ≠ 0) (hbalance : m + T.card = 2 * d) :
    oddRunCount T (List.ofFn σ) 0 = 0 := by
  have hlo : d ≤ runCoverBound σ T :=
    ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hTdet hT hσ
  have hhi := runCoverBound_le_parity σ T
  have hhalf : (m + T.card) / 2 = d := by omega
  rw [hhalf] at hhi
  have hcost : runCoverBound σ T = d := Nat.le_antisymm hhi hlo
  apply oddRunCount_eq_zero_of_two_mul_runCoverBound_eq
  have hclose : 2 * runCoverBound σ T = m + T.card := by
    rw [hcost, hbalance]
  exact hclose


/-! ### Run lengths and staircase gap counts -/

/-- Number of forced labels before the first occurrence of `x` in a word
list.  For a permutation this agrees with `PartitionKernel.before`. -/
noncomputable def wordBefore {m : ℕ} (T : Finset (Fin m))
    (l : List (Fin m)) (x : Fin m) : ℕ :=
  (l.take (l.idxOf x)).countP (fun y => decide (y ∈ T))

/-- Number of unforced entries having gap rank `r` in a word list. -/
noncomputable def wordGapCard {m : ℕ} (T : Finset (Fin m))
    (l : List (Fin m)) (r : ℕ) : ℕ :=
  (l.filter (fun x => decide (x ∉ T ∧ wordBefore T l x = r))).length

lemma wordBefore_cons_of_mem {m : ℕ} (T : Finset (Fin m))
    {x y : Fin m} {xs : List (Fin m)} (hy : y ∈ xs)
    (hl : (x :: xs).Nodup) :
    wordBefore T (x :: xs) y =
      (if x ∈ T then 1 else 0) + wordBefore T xs y := by
  have hxy : x ≠ y := by
    intro heq
    subst y
    exact (List.nodup_cons.mp hl).1 hy
  unfold wordBefore
  rw [List.idxOf_cons_ne xs hxy, List.take_succ_cons, List.countP_cons]
  by_cases hx : x ∈ T
  · simp [hx, Nat.add_comm]
  · simp [hx]

lemma wordGapCard_cons_forced_zero {m : ℕ} (T : Finset (Fin m))
    {x : Fin m} {xs : List (Fin m)} (hx : x ∈ T)
    (hl : (x :: xs).Nodup) :
    wordGapCard T (x :: xs) 0 = 0 := by
  unfold wordGapCard
  have hnil : (x :: xs).filter
      (fun y => decide (y ∉ T ∧ wordBefore T (x :: xs) y = 0)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    simp only [decide_eq_true_eq]
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp [hx]
    · have hb := wordBefore_cons_of_mem T hy hl
      simp [hx, hb]
  rw [hnil, List.length_nil]

lemma wordGapCard_cons_forced_succ {m : ℕ} (T : Finset (Fin m))
    {x : Fin m} {xs : List (Fin m)} (hx : x ∈ T)
    (hl : (x :: xs).Nodup) (r : ℕ) :
    wordGapCard T (x :: xs) (r + 1) = wordGapCard T xs r := by
  unfold wordGapCard
  have hhead : ¬ decide (x ∉ T ∧ wordBefore T (x :: xs) x = r + 1) = true := by
    simp [hx]
  rw [List.filter_cons, if_neg hhead]
  congr 1
  apply List.filter_congr
  intro y hy
  have hb := wordBefore_cons_of_mem T hy hl
  have heq : 1 + wordBefore T xs y = r + 1 ↔ wordBefore T xs y = r := by
    exact by omega
  simp [hx, hb, heq]

lemma wordBefore_cons_self {m : ℕ} (T : Finset (Fin m))
    (x : Fin m) (xs : List (Fin m)) :
    wordBefore T (x :: xs) x = 0 := by
  simp [wordBefore]

lemma wordGapCard_cons_unforced_zero {m : ℕ} (T : Finset (Fin m))
    {x : Fin m} {xs : List (Fin m)} (hx : x ∉ T)
    (hl : (x :: xs).Nodup) :
    wordGapCard T (x :: xs) 0 = wordGapCard T xs 0 + 1 := by
  unfold wordGapCard
  have hhead : decide (x ∉ T ∧ wordBefore T (x :: xs) x = 0) = true := by
    simp [hx, wordBefore_cons_self]
  rw [List.filter_cons, if_pos hhead, List.length_cons]
  congr 1
  congr 1
  apply List.filter_congr
  intro y hy
  have hb := wordBefore_cons_of_mem T hy hl
  simp [hx, hb]

lemma wordGapCard_cons_unforced_succ {m : ℕ} (T : Finset (Fin m))
    {x : Fin m} {xs : List (Fin m)} (hx : x ∉ T)
    (hl : (x :: xs).Nodup) (r : ℕ) :
    wordGapCard T (x :: xs) (r + 1) = wordGapCard T xs (r + 1) := by
  unfold wordGapCard
  have hhead : ¬ decide (x ∉ T ∧ wordBefore T (x :: xs) x = r + 1) = true := by
    simp [wordBefore_cons_self]
  rw [List.filter_cons, if_neg hhead]
  congr 1
  apply List.filter_congr
  intro y hy
  have hb := wordBefore_cons_of_mem T hy hl
  simp [hx, hb]


/-- Lengths of the maximal unforced runs, with `k` the length of the
currently open run. -/
def unforcedRunLengths {m : ℕ} (T : Finset (Fin m)) :
    List (Fin m) → ℕ → List ℕ
  | [], k => [k]
  | x :: xs, k =>
      if x ∈ T then k :: unforcedRunLengths T xs 0
      else unforcedRunLengths T xs (k + 1)

/-- The `r`-th unforced run length, or zero beyond the last run. -/
noncomputable def runLengthAt {m : ℕ} (T : Finset (Fin m))
    (l : List (Fin m)) (k r : ℕ) : ℕ :=
  (unforcedRunLengths T l k).getD r 0

lemma length_unforcedRunLengths {m : ℕ} (T : Finset (Fin m)) :
    ∀ (l : List (Fin m)) (k : ℕ),
      (unforcedRunLengths T l k).length =
        l.countP (fun x => decide (x ∈ T)) + 1 := by
  intro l
  induction l with
  | nil =>
      intro k
      simp [unforcedRunLengths]
  | cons x xs ih =>
      intro k
      by_cases hx : x ∈ T
      · simpa [unforcedRunLengths, hx] using ih 0
      · simpa [unforcedRunLengths, hx] using ih (k + 1)

/-- A run length is the corresponding gap cardinality, with the currently
open run contributing its already-traversed length `k` to gap zero. -/
lemma runLengthAt_eq_wordGapCard {m : ℕ} (T : Finset (Fin m)) :
    ∀ (l : List (Fin m)), l.Nodup → ∀ (k r : ℕ),
      runLengthAt T l k r =
        (if r = 0 then k else 0) + wordGapCard T l r := by
  intro l
  induction l with
  | nil =>
      intro _hl k r
      cases r <;> simp [runLengthAt, unforcedRunLengths, wordGapCard]
  | cons x xs ih =>
      intro hl k r
      have hl' := List.nodup_cons.mp hl
      by_cases hx : x ∈ T
      · cases r with
        | zero =>
            simp [runLengthAt, unforcedRunLengths, hx,
              wordGapCard_cons_forced_zero T hx hl]
        | succ r =>
            simp only [runLengthAt, unforcedRunLengths, if_pos hx,
              List.getD_cons_succ]
            change runLengthAt T xs 0 r =
              (if r + 1 = 0 then k else 0) + wordGapCard T (x :: xs) (r + 1)
            rw [ih hl'.2 0 r, wordGapCard_cons_forced_succ T hx hl]
            simp only [Nat.add_zero, Nat.zero_add, Nat.succ_ne_zero, ite_self, ↓reduceIte]
      · cases r with
        | zero =>
            simp only [runLengthAt, unforcedRunLengths, if_neg hx]
            change runLengthAt T xs (k + 1) 0 =
              (if 0 = 0 then k else 0) + wordGapCard T (x :: xs) 0
            rw [ih hl'.2 (k + 1) 0, wordGapCard_cons_unforced_zero T hx hl]
            have hclose : k + 1 + wordGapCard T xs 0 =
                k + (wordGapCard T xs 0 + 1) := by
              exact by omega
            exact hclose
        | succ r =>
            simp only [runLengthAt, unforcedRunLengths, if_neg hx]
            change runLengthAt T xs (k + 1) (r + 1) =
              (if r + 1 = 0 then k else 0) + wordGapCard T (x :: xs) (r + 1)
            rw [ih hl'.2 (k + 1) (r + 1),
              wordGapCard_cons_unforced_succ T hx hl]
            simp only [Nat.add_zero, Nat.zero_add, Nat.succ_ne_zero, ite_self, ↓reduceIte]

/-- In a permutation word, `idxOf` is the inverse-position map. -/
lemma idxOf_ofFn_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin m) :
    (List.ofFn σ).idxOf x = (σ.symm x).val := by
  have hnodup : (List.ofFn σ).Nodup := List.nodup_ofFn.mpr σ.injective
  have hlen : (σ.symm x).val < (List.ofFn σ).length := by
    exact by simp
  have hget := hnodup.idxOf_getElem (σ.symm x).val hlen
  simpa only [List.getElem_ofFn, Fin.eta, Equiv.apply_symm_apply] using hget

/-- The list-prefix count agrees with the canonical staircase `before`. -/
lemma wordBefore_ofFn {m : ℕ} (σ : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) (x : Fin m) :
    wordBefore T (List.ofFn σ) x = before T σ x := by
  have hn : (σ.symm x).val ≤ m := Nat.le_of_lt (σ.symm x).isLt
  unfold wordBefore
  rw [idxOf_ofFn_perm, ← Fin.ofFn_take_eq_take_ofFn hn σ,
    List.countP_ofFn]
  simp only [decide_eq_true_eq]
  unfold before
  apply Finset.card_bij (fun i _ => σ (Fin.castLE hn i))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨?_, ?_⟩
    · simpa only [Fin.take_apply] using hi
    · rw [Equiv.symm_apply_apply]
      exact i.isLt
  · intro i _hi j _hj hij
    have heq : Fin.castLE hn i = Fin.castLE hn j := σ.injective hij
    have hval : i.val = j.val := congrArg (fun z : Fin m => z.val) heq
    exact Fin.ext hval
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨⟨(σ.symm y).val, hy.2⟩, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Fin.take_apply]
      rw [show Fin.castLE hn ⟨(σ.symm y).val, hy.2⟩ = σ.symm y from rfl,
        Equiv.apply_symm_apply]
      exact hy.1
    · exact Equiv.apply_symm_apply σ y

/-- The list gap counts agree with the canonical staircase gap counts. -/
lemma wordGapCard_ofFn {m : ℕ} (σ : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) (r : ℕ) :
    wordGapCard T (List.ofFn σ) r = gapCard T σ r := by
  unfold wordGapCard gapCard
  rw [← List.countP_eq_length_filter, List.countP_ofFn]
  simp only [decide_eq_true_eq, wordBefore_ofFn]
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi
  · intro i _hi j _hj hij
    exact σ.injective hij
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨σ.symm y, ?_, Equiv.apply_symm_apply σ y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.apply_symm_apply]
    exact hy

/-- The run-length list of a permutation is exactly its gap vector. -/
lemma unforcedRunLengths_ofFn {m : ℕ} (σ : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) :
    unforcedRunLengths T (List.ofFn σ) 0 = List.ofFn (gapVector T σ) := by
  have hlen : (unforcedRunLengths T (List.ofFn σ) 0).length =
      (List.ofFn (gapVector T σ)).length := by
    rw [length_unforcedRunLengths, countP_ofFn_forced,
      List.length_ofFn]
  apply List.ext_getElem hlen
  intro r hr₁ hr₂
  have hleft : (unforcedRunLengths T (List.ofFn σ) 0)[r] =
      runLengthAt T (List.ofFn σ) 0 r := by
    unfold runLengthAt
    rw [List.getD_eq_getElem _ _ hr₁]
  have hnodup : (List.ofFn σ).Nodup := List.nodup_ofFn.mpr σ.injective
  rw [hleft, runLengthAt_eq_wordGapCard T (List.ofFn σ) hnodup 0 r,
    wordGapCard_ofFn]
  simp only [List.getElem_ofFn, gapVector, ite_self, Nat.zero_add]

lemma oddRunCount_eq_sum_runLengths {m : ℕ} (T : Finset (Fin m)) :
    ∀ (l : List (Fin m)) (k : ℕ),
      oddRunCount T l k = ((unforcedRunLengths T l k).map (· % 2)).sum := by
  intro l
  induction l with
  | nil =>
      intro k
      simp [oddRunCount, unforcedRunLengths]
  | cons x xs ih =>
      intro k
      by_cases hx : x ∈ T
      · simp [oddRunCount, unforcedRunLengths, hx, ih]
      · simp [oddRunCount, unforcedRunLengths, hx, ih]

/-- The recursive odd-run defect is the canonical odd-gap count. -/
theorem oddRunCount_eq_oddGapCount {m : ℕ} (σ : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) :
    oddRunCount T (List.ofFn σ) 0 = oddGapCount T σ := by
  rw [oddRunCount_eq_sum_runLengths, unforcedRunLengths_ofFn]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  rfl

/-- Exact run-cover/gap identity, matching the identity previously checked
only by exact Python enumeration. -/
theorem two_mul_runCoverBound_add_oddGapCount {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    2 * runCoverBound σ T + oddGapCount T σ = m + T.card := by
  rw [← oddRunCount_eq_oddGapCount]
  exact two_mul_runCoverBound_add_oddRunCount σ T

/-- At maximal global run-cover cost, every residual support word has zero
canonical odd-gap count. -/
theorem oddGapCount_eq_zero_of_residual_support_of_two_mul
    {m d : ℕ} {F : Type*} [Field F]
    {α β : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)} {lam : F}
    {σ : Equiv.Perm (Fin m)}
    (hP : PartitionProp α β d) (hTdet : Detected α T)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    (hσ : residual α β lam σ ≠ 0) (hbalance : m + T.card = 2 * d) :
    oddGapCount T σ = 0 := by
  rw [← oddRunCount_eq_oddGapCount]
  exact oddRunCount_eq_zero_of_residual_support_of_two_mul
    hP hTdet hT hσ hbalance


/-- The floor halves of the gap vector satisfy the complementary exact
identity to the run-cover identity. -/
lemma two_mul_sum_gapVector_div_two_add_oddGapCount {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    2 * (∑ j : Fin (T.card + 1), gapVector T σ j / 2) + oddGapCount T σ =
      m - T.card := by
  rw [Finset.mul_sum]
  unfold oddGapCount
  rw [← Finset.sum_add_distrib]
  have hsum := sum_gapVector T σ
  have hclose :
      (∑ j : Fin (T.card + 1),
        (2 * (gapVector T σ j / 2) + gapVector T σ j % 2)) = m - T.card := by
    calc
      (∑ j : Fin (T.card + 1),
          (2 * (gapVector T σ j / 2) + gapVector T σ j % 2)) =
          ∑ j : Fin (T.card + 1), gapVector T σ j := by
        apply Finset.sum_congr rfl
        intro j _hj
        have hpoint : 2 * (gapVector T σ j / 2) + gapVector T σ j % 2 =
            gapVector T σ j := by
          exact by omega
        exact hpoint
      _ = m - T.card := hsum
  exact hclose

/-- Closed form of the run-cover bound: every forced label contributes one,
and every gap contributes half its length rounded down. -/
theorem runCoverBound_eq_card_add_sum_gapVector_div_two {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    runCoverBound σ T =
      T.card + ∑ j : Fin (T.card + 1), gapVector T σ j / 2 := by
  have h₁ := two_mul_runCoverBound_add_oddGapCount σ T
  have h₂ := two_mul_sum_gapVector_div_two_add_oddGapCount σ T
  have hcard : T.card ≤ m := by
    have hle := Finset.card_le_card (Finset.subset_univ T)
    simpa only [Finset.card_univ, Fintype.card_fin] using hle
  have hclose : runCoverBound σ T =
      T.card + ∑ j : Fin (T.card + 1), gapVector T σ j / 2 := by
    exact by omega
  exact hclose

/-- Zero odd-gap count implies that every individual gap is even. -/
lemma gapVector_mod_two_eq_zero_of_oddGapCount_eq_zero {m : ℕ}
    {σ : Equiv.Perm (Fin m)} {T : Finset (Fin m)}
    (h : oddGapCount T σ = 0) (j : Fin (T.card + 1)) :
    gapVector T σ j % 2 = 0 := by
  unfold oddGapCount at h
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (T.card + 1))),
      0 ≤ gapVector T σ i % 2 := by
    intro i _hi
    exact Nat.zero_le _
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h
  exact hz j (Finset.mem_univ j)

/-- Every gap of a residual support word is even at the balanced global
run-cover bound. -/
theorem gapVector_mod_two_eq_zero_of_residual_support_of_two_mul
    {m d : ℕ} {F : Type*} [Field F]
    {α β : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)} {lam : F}
    {σ : Equiv.Perm (Fin m)}
    (hP : PartitionProp α β d) (hTdet : Detected α T)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    (hσ : residual α β lam σ ≠ 0) (hbalance : m + T.card = 2 * d)
    (j : Fin (T.card + 1)) :
    gapVector T σ j % 2 = 0 := by
  apply gapVector_mod_two_eq_zero_of_oddGapCount_eq_zero
  exact oddGapCount_eq_zero_of_residual_support_of_two_mul
    hP hTdet hT hσ hbalance

/-- The gap-half sum on residual support at the balanced bound is exactly
`d - |T|`.  At `(m,d,|T|) = (10,7,4)`, this is `3`.  Evenness alone
does not determine the gap pattern: `(6,0,0,0,0)` and `(0,0,0,2,4)` also
satisfy these two numerical conditions. -/
theorem sum_gapVector_div_two_eq_of_residual_support_of_two_mul
    {m d : ℕ} {F : Type*} [Field F]
    {α β : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)} {lam : F}
    {σ : Equiv.Perm (Fin m)}
    (hP : PartitionProp α β d) (hTdet : Detected α T)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    (hσ : residual α β lam σ ≠ 0) (hbalance : m + T.card = 2 * d) :
    (∑ j : Fin (T.card + 1), gapVector T σ j / 2) = d - T.card := by
  have hlo : d ≤ runCoverBound σ T :=
    ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hTdet hT hσ
  have hhi := runCoverBound_le_parity σ T
  have hhalf : (m + T.card) / 2 = d := by omega
  rw [hhalf] at hhi
  have hcost : runCoverBound σ T = d := Nat.le_antisymm hhi hlo
  have hformula := runCoverBound_eq_card_add_sum_gapVector_div_two σ T
  rw [hcost] at hformula
  have hclose : (∑ j : Fin (T.card + 1), gapVector T σ j / 2) =
      d - T.card := by
    exact by omega
  exact hclose

end Zpd.PaperM2.PartitionKernel
