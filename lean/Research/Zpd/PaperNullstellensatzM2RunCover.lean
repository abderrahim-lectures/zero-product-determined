import Research.Zpd.PaperNullstellensatzM2ParityIntegration

/-!
# Run-refined position covers and support-sensitive synchronization

The global even/odd parity covers are refined by splitting the positions outside
a forced label set `T` into maximal runs.  Forced positions are selected, and
odd offsets inside each unforced run are selected.  This module develops that
construction and uses it only on support words; zero-coefficient words are
handled by an arbitrary singleton cover and need no scalar synchronization.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m u d : ℕ} {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-- Labels selected by the run cover.  The natural number is the zero-based
offset in the current unforced run.  A forced label is selected and resets the
offset; an unforced label is selected exactly at odd offsets. -/
def runCoverLabels (T : Finset (Fin m)) : List (Fin m) → ℕ → List (Fin m)
  | [], _ => []
  | x :: xs, k =>
      if x ∈ T then
        x :: runCoverLabels T xs 0
      else
        (if k % 2 = 1 then [x] else []) ++ runCoverLabels T xs (k + 1)

/-- Closed-form cost of the run cover.  At a forced label or at the end of the
list, the preceding unforced run of length `k` contributes `k / 2`; each forced
label contributes one. -/
def runCoverCost (T : Finset (Fin m)) : List (Fin m) → ℕ → ℕ
  | [], k => k / 2
  | x :: xs, k =>
      if x ∈ T then
        k / 2 + 1 + runCoverCost T xs 0
      else
        runCoverCost T xs (k + 1)

/-- The run-cover bound for a permutation word and a forced label set. -/
def runCoverBound (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) : ℕ :=
  runCoverCost T (List.ofFn σ) 0

/-- The explicit label set supplied by the run-cover construction. -/
def runCoverSet (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) : Finset (Fin m) :=
  (runCoverLabels T (List.ofFn σ) 0).toFinset

/-- The selected-list length and closed-form cost differ only by the cost
already accumulated before offset `k`.  This generalized statement makes the
recursive parity arithmetic induction straightforward. -/
lemma runCoverCost_eq_length_add (T : Finset (Fin m)) (l : List (Fin m)) (k : ℕ) :
    runCoverCost T l k = (runCoverLabels T l k).length + k / 2 := by
  induction l generalizing k with
  | nil => simp only [runCoverCost, runCoverLabels, List.length_nil, Nat.zero_add]
  | cons x xs ih =>
      by_cases hx : x ∈ T
      · rw [runCoverCost, runCoverLabels, if_pos hx, if_pos hx, List.length_cons, ih 0]
        rw [Nat.zero_div, Nat.add_zero]
        ac_rfl
      · rw [runCoverCost, runCoverLabels, if_neg hx, if_neg hx]
        by_cases hk : k % 2 = 1
        · rw [if_pos hk, List.length_append, List.length_singleton, ih (k + 1)]
          have hdiv : (k + 1) / 2 = k / 2 + 1 := by
            rw [Nat.add_comm k 1, Nat.add_div (by decide : 0 < 2), hk,
              Nat.div_eq_of_lt (by decide : 1 < 2),
              Nat.mod_eq_of_lt (by decide : 1 < 2)]
            rw [if_pos (by decide : 2 ≤ 1 + 1), Nat.zero_add]
          rw [hdiv]
          ac_rfl
        · rw [if_neg hk, List.length_append, List.length_nil, ih (k + 1)]
          have hk0 : k % 2 = 0 := by
            rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
            · exact h0
            · exact absurd h1 hk
          have hdiv : (k + 1) / 2 = k / 2 := by
            rw [Nat.add_comm k 1, Nat.add_div (by decide : 0 < 2), hk0,
              Nat.div_eq_of_lt (by decide : 1 < 2),
              Nat.mod_eq_of_lt (by decide : 1 < 2)]
            rw [if_neg (by decide : ¬ 2 ≤ 1 + 0), Nat.zero_add, Nat.add_zero]
          rw [hdiv, Nat.zero_add]

/-- At offset zero the explicit selected list has exactly the closed-form run
cost as its length. -/
lemma runCoverCost_eq_length (T : Finset (Fin m)) (l : List (Fin m)) :
    runCoverCost T l 0 = (runCoverLabels T l 0).length := by
  rw [runCoverCost_eq_length_add]
  exact Nat.add_zero _

/-- Membership in a recursive tail implies membership in the full selected
list; the optional head only adds a possible extra element. -/
lemma mem_runCoverLabels_tail (T : Finset (Fin m)) (x : Fin m)
    (xs : List (Fin m)) (k : ℕ) (a : Fin m)
    (ha : a ∈ runCoverLabels T xs (if x ∈ T then 0 else k + 1)) :
    a ∈ runCoverLabels T (x :: xs) k := by
  by_cases hx : x ∈ T
  · rw [runCoverLabels, if_pos hx]
    exact List.mem_cons_of_mem x (by simpa [hx] using ha)
  · rw [runCoverLabels, if_neg hx]
    apply List.mem_append_right
    simpa [hx] using ha

/-- Two consecutive input labels have at least one selected endpoint.  If one
is forced this is immediate; if both are unforced their offsets are consecutive,
so exactly one offset is odd. -/
lemma consecutive_mem_runCoverLabels (T : Finset (Fin m)) (x y : Fin m)
    (xs : List (Fin m)) (k : ℕ) :
    x ∈ runCoverLabels T (x :: y :: xs) k ∨
      y ∈ runCoverLabels T (x :: y :: xs) k := by
  by_cases hx : x ∈ T
  · left
    rw [runCoverLabels, if_pos hx]
    exact List.mem_cons_self
  · by_cases hy : y ∈ T
    · right
      rw [runCoverLabels, if_neg hx]
      apply List.mem_append_right
      rw [runCoverLabels, if_pos hy]
      exact List.mem_cons_self
    · by_cases hk : k % 2 = 1
      · left
        rw [runCoverLabels, if_neg hx, if_pos hk]
        exact List.mem_append_left _ (List.mem_singleton_self x)
      · right
        rw [runCoverLabels, if_neg hx]
        apply List.mem_append_right
        rw [runCoverLabels, if_neg hy]
        have hk' : (k + 1) % 2 = 1 := by omega
        rw [if_pos hk']
        exact List.mem_append_left _ (List.mem_singleton_self y)

/-- The input list is a chain for the relation "at least one endpoint is
selected".  The tail relation lifts because the recursive tail list is contained
in the full selected list; the head relation is the consecutive-endpoint lemma. -/
lemma isChain_runCoverLabels (T : Finset (Fin m)) :
    ∀ (l : List (Fin m)) (k : ℕ),
      l.IsChain (fun x y =>
        x ∈ runCoverLabels T l k ∨ y ∈ runCoverLabels T l k) := by
  intro l
  induction l with
  | nil =>
      intro k
      exact List.IsChain.nil
  | cons x xs ih =>
      intro k
      cases xs with
      | nil => exact List.IsChain.singleton _
      | cons y ys =>
          apply List.IsChain.cons ?_ ?_
          · apply (ih (if x ∈ T then 0 else k + 1)).imp
            intro a b hab
            rcases hab with ha | hb
            · exact Or.inl (mem_runCoverLabels_tail T x (y :: ys) k a ha)
            · exact Or.inr (mem_runCoverLabels_tail T x (y :: ys) k b hb)
          · intro z hz
            rw [List.head?_cons] at hz
            have hzy : y = z := by simpa only [Option.mem_some_iff] using hz
            subst z
            exact consecutive_mem_runCoverLabels T x y ys k

/-- Every forced label occurring in the input list is selected. -/
lemma mem_runCoverLabels_of_mem (T : Finset (Fin m)) {x : Fin m}
    (hxT : x ∈ T) : ∀ (l : List (Fin m)) (k : ℕ),
      x ∈ l → x ∈ runCoverLabels T l k := by
  intro l
  induction l with
  | nil =>
      intro k hxl
      cases hxl
  | cons a xs ih =>
      intro k hxl
      by_cases hxa : x = a
      · subst a
        rw [runCoverLabels, if_pos hxT]
        exact List.mem_cons_self
      · have hxs : x ∈ xs := by
          rcases List.mem_cons.mp hxl with h | h
          · exact (hxa h).elim
          · exact h
        by_cases ha : a ∈ T
        · rw [runCoverLabels, if_pos ha]
          exact List.mem_cons_of_mem a (ih 0 hxs)
        · rw [runCoverLabels, if_neg ha]
          apply List.mem_append_right
          exact ih (k + 1) hxs

/-- The explicit run cover is a position cover.  `List.isChain_ofFn` converts
the list-chain statement exactly to adjacent positions of the permutation. -/
lemma positionCover_runCoverSet (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    PositionCover σ (runCoverSet σ T) := by
  have hchain := isChain_runCoverLabels T (List.ofFn σ) 0
  rw [List.isChain_ofFn] at hchain
  intro i hi
  have h := hchain i.val hi
  simpa only [runCoverSet, List.mem_toFinset, Fin.eta] using h

/-- Every forced label belongs to the explicit run cover: its position occurs
in `List.ofFn σ`, and forced membership selects it. -/
lemma subset_runCoverSet (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    T ⊆ runCoverSet σ T := by
  intro j hj
  rw [runCoverSet, List.mem_toFinset]
  apply mem_runCoverLabels_of_mem T hj (List.ofFn σ) 0
  apply (List.mem_ofFn' σ j).mpr
  exact ⟨σ.symm j, Equiv.apply_symm_apply σ j⟩

/-- The finset cardinality is at most the selected-list length, hence at most
the closed-form run-cover bound. -/
lemma card_runCoverSet_le (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    (runCoverSet σ T).card ≤ runCoverBound σ T := by
  rw [runCoverBound, runCoverCost_eq_length]
  exact List.toFinset_card_le (l := runCoverLabels T (List.ofFn σ) 0)

/-- Package the run construction in the form needed by staircase
synchronization: a forced superset, an isolating partition, and the explicit
cardinality bound. -/
lemma exists_isolating_superset_runCover (σ : Equiv.Perm (Fin m))
    (T : Finset (Fin m)) :
    ∃ U : Finset (Fin m), T ⊆ U ∧ Isolates U σ ∧ U.card ≤ runCoverBound σ T := by
  refine ⟨runCoverSet σ T, subset_runCoverSet σ T, ?_, card_runCoverSet_le σ T⟩
  exact isolates_of_positionCover (positionCover_runCoverSet σ T)

/-- Generalized comparison with the global parity bound.  The countP term is
the number of forced entries in the remaining list, and `k` is the length of
the unforced run already traversed. -/
lemma runCoverCost_le_parity_aux (T : Finset (Fin m)) :
    ∀ (l : List (Fin m)) (k : ℕ),
      runCoverCost T l k ≤
        (l.length + k + l.countP (fun x => decide (x ∈ T))) / 2 := by
  intro l
  induction l with
  | nil =>
      intro k
      simp only [runCoverCost, List.length_nil, List.countP_nil, Nat.add_zero]
      rw [Nat.zero_add]
  | cons x xs ih =>
      intro k
      by_cases hx : x ∈ T
      · rw [runCoverCost, if_pos hx]
        have h := ih 0
        simp [hx] at h ⊢
        have hR : 2 * runCoverCost T xs 0 ≤
            xs.length + List.countP (fun x => decide (x ∈ T)) xs := by
          have h2 : runCoverCost T xs 0 * 2 ≤
              xs.length + List.countP (fun x => decide (x ∈ T)) xs :=
            (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp h
          rw [Nat.mul_comm]
          exact h2
        have hk2 : 2 * (k / 2) ≤ k := by
          calc 2 * (k / 2) ≤ 2 * (k / 2) + k % 2 := Nat.le_add_right _ _
            _ = k := Nat.div_add_mod k 2
        have hn2 : 2 * ((xs.length + List.countP (fun x => decide (x ∈ T)) xs) / 2) ≤
            xs.length + List.countP (fun x => decide (x ∈ T)) xs := by
          calc 2 * ((xs.length + List.countP (fun x => decide (x ∈ T)) xs) / 2)
              ≤ 2 * ((xs.length + List.countP (fun x => decide (x ∈ T)) xs) / 2) +
                  (xs.length + List.countP (fun x => decide (x ∈ T)) xs) % 2 :=
                Nat.le_add_right _ _
            _ = xs.length + List.countP (fun x => decide (x ∈ T)) xs :=
                Nat.div_add_mod _ 2
        have hnum : xs.length + 1 + k +
              (List.countP (fun x => decide (x ∈ T)) xs + 1) =
            xs.length + List.countP (fun x => decide (x ∈ T)) xs + k + 2 := by
          ac_rfl
        rw [hnum, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
        have hexp : (k / 2 + 1 + runCoverCost T xs 0) * 2 =
            2 * (k / 2) + 2 + 2 * runCoverCost T xs 0 := by ring
        rw [hexp]
        linarith
      · rw [runCoverCost, if_neg hx]
        have h := ih (k + 1)
        simp [hx] at h ⊢
        have hnum : xs.length + (k + 1) +
              List.countP (fun x => decide (x ∈ T)) xs =
            xs.length + 1 + k + List.countP (fun x => decide (x ∈ T)) xs := by
          ac_rfl
        rw [hnum] at h
        exact h

/-- The forced positions in a permutation word are in bijection with `T` via
`σ`, so their countP cardinality is exactly `T.card`. -/
lemma countP_ofFn_forced (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    (List.ofFn σ).countP (fun x => decide (x ∈ T)) = T.card := by
  rw [List.countP_ofFn]
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] using hi
  · intro i _hi j _hj hij
    exact σ.injective hij
  · intro j hj
    refine ⟨σ.symm j, ?_, Equiv.apply_symm_apply σ j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    rw [Equiv.apply_symm_apply]
    exact hj

/-- The run-refined bound is never worse than the previous global parity
bound `(m + T.card) / 2`. -/
lemma runCoverBound_le_parity (σ : Equiv.Perm (Fin m)) (T : Finset (Fin m)) :
    runCoverBound σ T ≤ (m + T.card) / 2 := by
  have h := runCoverCost_le_parity_aux T (List.ofFn σ) 0
  simpa only [runCoverBound, List.length_ofFn, countP_ofFn_forced, Nat.zero_add,
    Nat.add_zero] using h

/-- A detected set with a support-sensitive run-cover bound.  The cardinality
field allows the root partition equation to be extracted immediately. -/
def SupportRunCover (α : Equiv.Perm (Fin m) → F) (d : ℕ)
    (T : Finset (Fin m)) : Prop :=
  T.card < d ∧ Detected α T ∧
    ∀ σ : Equiv.Perm (Fin m), α σ ≠ 0 → runCoverBound σ T < d

/-- The old division-free small-detected bound implies the support-run
predicate, since the run bound is at most the global parity bound on every
word, hence in particular on support words. -/
lemma supportRunCover_of_two_mul_bound {T : Finset (Fin m)}
    (hTdet : Detected α T) (hcard : m + T.card < 2 * d) :
    SupportRunCover α d T := by
  have hTm : T.card ≤ m := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ T)
  refine ⟨by omega, hTdet, ?_⟩
  intro σ _hσ
  exact lt_of_le_of_lt (runCoverBound_le_parity σ T) (by omega)

/-- Support-sensitive synchronization.  At a nonzero coefficient, the run
cover contains the detected root, so refinement identifies its scalar with the
root scalar and isolation reads off the coefficient.  At a zero coefficient,
any singleton cover suffices: its block equation forces the corresponding
coefficient of `β` to vanish, with no comparison of partition scalars needed. -/
theorem exists_smul_of_supportRunCover {T : Finset (Fin m)} {u : ℕ}
    (hcover : SingletonCover m u) (hu : u < d)
    (hT : SupportRunCover α d T) (hP : PartitionProp α β d) :
    ∃ lam : F, β = lam • α := by
  rcases hT with ⟨hTcard, hTdet, hbound⟩
  obtain ⟨lamT, hT⟩ := hP T hTcard
  obtain ⟨σ₀, hσ₀⟩ := hTdet
  refine ⟨lamT, ?_⟩
  funext σ
  by_cases hσ : α σ = 0
  · obtain ⟨U, hUcard, hUisol⟩ := hcover σ
    obtain ⟨lamU, hU⟩ := hP U (by rw [hUcard]; exact hu)
    have h := hU σ
    rw [partSum_of_singleton β hUisol, partSum_of_singleton α hUisol, hσ, mul_zero] at h
    simpa only [Pi.smul_apply, smul_eq_mul, hσ, mul_zero] using h
  · obtain ⟨U, hTU, hUisol, hUbound⟩ := exists_isolating_superset_runCover σ T
    have hUcard : U.card < d := lt_of_le_of_lt hUbound (hbound σ hσ)
    obtain ⟨lamU, hU⟩ := hP U hUcard
    have hlam : lamT = lamU := lam_eq_of_subset hTU hT hU σ₀ hσ₀
    have h := hU σ
    rw [partSum_of_singleton β hUisol, partSum_of_singleton α hUisol] at h
    rw [← hlam] at h
    simpa only [Pi.smul_apply, smul_eq_mul] using h

end Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.Integration

open Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F] {m d : ℕ}

/-- The support-run residual predicate.  It is formally weaker than
`SmallDetectedSourceProperty`: the detected set and its root cardinality are
unchanged, but the cover bound is required only on support words and uses the
run-refined estimate. -/
def SupportRunCoverSourceProperty (F : Type*) [Field F] (d m : ℕ) : Prop :=
  ∀ f : Zpd.PaperM2.Pm F m, (∑ σ : Equiv.Perm (Fin m), f σ) = 0 → f ≠ 0 →
    ∃ T : Finset (Fin m), SupportRunCover f d T

/-- The previous small-detected predicate implies the support-run predicate.
This is the formal comparison showing that the new reduction is no stronger
than the old one. -/
theorem supportRunCoverSourceProperty_of_smallDetected
    (h : SmallDetectedSourceProperty F d m) :
    SupportRunCoverSourceProperty F d m := by
  intro f hfTotal hf
  obtain ⟨T, hTdet, hcard⟩ := h f hfTotal hf
  exact ⟨T, supportRunCover_of_two_mul_bound hTdet hcard⟩

/-- Support-run coverage closes the both-total-sums-zero residual.  The zero
vector is handled by the vacuous active graph, exactly as in the canonical
small-detected proof; a nonzero vector uses its supplied detected run cover. -/
theorem zeroTotalSourceProperty_of_supportRunCover
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (h : SupportRunCoverSourceProperty F d m) :
    ZeroTotalSourceProperty F d m := by
  intro f g hZ hfTotal _hgTotal
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  have hu : min (d - 1) m < d :=
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) Nat.zero_lt_one)
  by_cases hf : f = 0
  · subst f
    have hconn : ActiveConnected (0 : Equiv.Perm (Fin m) → F) (min (d - 1) m) := by
      intro W V _hWcard _hVcard hWdet _hVdet
      obtain ⟨σ, hσ⟩ := hWdet
      rw [partSum_zero] at hσ
      exact (hσ rfl).elim
    exact exists_smul_of_activeConnected hu
      (singletonCover_source hd hm hsource) hconn hP
  · obtain ⟨T, hT⟩ := h f hfTotal hf
    exact exists_smul_of_supportRunCover
      (singletonCover_source hd hm hsource) hu hT hP

/-- The support-run predicate implies the full source statement.  Nonzero
total sums use the existing canonical closures; the both-zero branch is the
theorem above. -/
theorem paper_thm_source_of_supportRunCover
    (h : SupportRunCoverSourceProperty F d m) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  intro hd hsource f g hZ
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst m
    exact partitionProp_of_lt (by omega) hP
  · by_cases hf : (∑ σ : Equiv.Perm (Fin m), f σ) = 0
    · by_cases hg : (∑ σ : Equiv.Perm (Fin m), g σ) = 0
      · exact zeroTotalSourceProperty_of_supportRunCover hd hm hsource h
          f g hZ hf hg
      · exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_g_ne_zero
          f g hd hm hsource hP hg
    · exact Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
        f g hd hm hsource hP hf

end Zpd.PaperM2.Integration
