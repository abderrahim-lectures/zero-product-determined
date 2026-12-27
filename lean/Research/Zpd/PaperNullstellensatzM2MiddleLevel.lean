import Research.Zpd.PaperNullstellensatzM2Coarsening

/-!
# Middle-level reduction of the detected maximal graph

This module isolates a combinatorial sufficient condition for
`ActiveConnected`.  A detected middle subset is lifted to every maximal set
containing it.  Two consecutive middle subsets are joined through a maximal
set containing their union; detection of that union's subsets supplies the
required detected intersections.  No cut-vanishing, cube-spanning, or matrix
evaluation hypothesis is used.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m u q : ℕ} {F : Type*} [Field F]
variable {α : Equiv.Perm (Fin m) → F}

/-- One middle-level step joins detected `q`-subsets whose union fits in a
maximal `u`-subset.  The cardinality and detection fields are kept in the
relation so that path induction needs no separate invariants. -/
def MiddleStep (α : Equiv.Perm (Fin m) → F) (q u : ℕ)
    (T V : Finset (Fin m)) : Prop :=
  T.card = q ∧ V.card = q ∧ Detected α T ∧ Detected α V ∧ (T ∪ V).card ≤ u

/-- Connectivity of the detected `q`-subsets under `MiddleStep`. -/
def MiddleConnected (α : Equiv.Perm (Fin m) → F) (q u : ℕ) : Prop :=
  ∀ T V : Finset (Fin m), T.card = q → V.card = q →
    Detected α T → Detected α V →
      Relation.ReflTransGen (MiddleStep α q u) T V

/-- Every detected maximal set contains a detected `q`-subset.  This is the
only covering property needed below; in the staircase application it follows
from repeated immediate-deletion spanning above the middle level. -/
def DetectedSubsetCover (α : Equiv.Perm (Fin m) → F) (q u : ℕ) : Prop :=
  ∀ W : Finset (Fin m), W.card = u → Detected α W →
    ∃ T : Finset (Fin m), T.card = q ∧ Detected α T ∧ T ⊆ W

/-- Two detected maximal sets sharing a detected subset form an active edge.
The target and the intersection are detected by upward closure. -/
lemma activeStep_of_detected_subset {W V T : Finset (Fin m)}
    (hWcard : W.card = u) (hVcard : V.card = u)
    (hWdet : Detected α W) (hTdet : Detected α T)
    (hTW : T ⊆ W) (hTV : T ⊆ V) : ActiveStep α u W V := by
  refine
    { card_source := hWcard
      card_target := hVcard
      detected_source := hWdet
      detected_target := ?_
      detected_inter := ?_ }
  · exact Detected.mono hTV hTdet
  · exact Detected.mono (Finset.subset_inter hTW hTV) hTdet

/-- Lift a middle-level path to an active path.  Starting with a maximal set
`W` containing the initial middle set `T`, the result ends at a maximal set
containing the final middle set.  At a head step `T → U`, choose a `u`-set `X`
containing `T ∪ U`; then `W → X` has detected intersection containing `T`, and
the induction hypothesis continues from `X` and `U`. -/
lemma exists_activePath_of_middlePath (hu : u ≤ m)
    {W T V : Finset (Fin m)}
    (hWcard : W.card = u) (hWdet : Detected α W)
    (hTcard : T.card = q) (hTdet : Detected α T) (hTW : T ⊆ W)
    (hpath : Relation.ReflTransGen (MiddleStep α q u) T V) :
    ∃ X : Finset (Fin m), X.card = u ∧ Detected α X ∧ V ⊆ X ∧
      Relation.ReflTransGen (ActiveStep α u) W X := by
  induction hpath using Relation.ReflTransGen.head_induction_on generalizing W with
  | refl =>
      exact ⟨W, hWcard, hWdet, hTW, Relation.ReflTransGen.refl⟩
  | @head T U hTU hUV ih =>
      rcases hTU with ⟨hTcard, hUcard, hTdet, hUdet, hunion⟩
      obtain ⟨X, hTXunion, _hXuniv, hXcard⟩ :=
        Finset.exists_subsuperset_card_eq (s := T ∪ U) (t := Finset.univ) (n := u)
          (Finset.subset_univ _) hunion (by simpa using hu)
      have hTX : T ⊆ X := Finset.subset_union_left.trans hTXunion
      have hUX : U ⊆ X := Finset.subset_union_right.trans hTXunion
      have hXdet : Detected α X := Detected.mono hTX hTdet
      have hWX : ActiveStep α u W X :=
        activeStep_of_detected_subset hWcard hXcard hWdet hTdet hTW hTX
      obtain ⟨Y, hYcard, hYdet, hVY, hXY⟩ :=
        ih hXcard hXdet hUcard hUdet hUX
      exact ⟨Y, hYcard, hYdet, hVY,
        (Relation.ReflTransGen.single hWX).trans hXY⟩

/-- A detected-subset cover and middle-level connectivity imply connectivity
of the original detected maximal graph.  After lifting the middle path from
`W` to a maximal `X` containing the final middle set `S`, one final active
edge `X → V` uses the detected intersection containing `S`. -/
theorem activeConnected_of_detectedSubsetCover_of_middleConnected
    (hu : u ≤ m) (hcover : DetectedSubsetCover α q u)
    (hmiddle : MiddleConnected α q u) : ActiveConnected α u := by
  intro W V hWcard hVcard hWdet hVdet
  obtain ⟨T, hTcard, hTdet, hTW⟩ := hcover W hWcard hWdet
  obtain ⟨S, hScard, hSdet, hSV⟩ := hcover V hVcard hVdet
  have hTS : Relation.ReflTransGen (MiddleStep α q u) T S :=
    hmiddle T S hTcard hScard hTdet hSdet
  obtain ⟨X, hXcard, hXdet, hSX, hWX⟩ :=
    exists_activePath_of_middlePath hu hWcard hWdet hTcard hTdet hTW hTS
  have hXV : ActiveStep α u X V :=
    activeStep_of_detected_subset hXcard hVcard hXdet hSdet hSX hSV
  exact hWX.tail hXV

/-- The immediate-deletion input above the middle level.  The inequality
`m < 2 * W.card` is exactly the hypothesis under which the staircase
hyperplane-deletion theorem expresses the row space at `W` using its immediate
subsets. -/
def ImmediateDetectedDeletion (α : Equiv.Perm (Fin m) → F) (q u : ℕ) : Prop :=
  ∀ W : Finset (Fin m), W.card ≤ u → q < W.card → m < 2 * W.card →
    Detected α W → ∃ a ∈ W, Detected α (W.erase a)

/-- Repeated immediate deletion supplies the detected-subset cover.  The proof
uses ascending induction on the cardinality from `q` to `u`: at cardinality
`n+1`, delete a detected element supplied by `hdelete`, apply the induction
hypothesis at cardinality `n`, and compose the resulting subset with
`W.erase a ⊆ W`. -/
theorem detectedSubsetCover_of_immediateDetectedDeletion
    (hqu : q ≤ u) (hq : ∀ s : ℕ, q < s → m < 2 * s)
    (hdelete : ImmediateDetectedDeletion α q u) :
    DetectedSubsetCover α q u := by
  have main : ∀ n : ℕ, q ≤ n → n ≤ u →
      ∀ W : Finset (Fin m), W.card = n → Detected α W →
        ∃ T : Finset (Fin m), T.card = q ∧ Detected α T ∧ T ⊆ W := by
    intro n hqn
    induction n, hqn using Nat.le_induction with
    | base =>
        intro _hqu W hWcard hWdet
        exact ⟨W, hWcard, hWdet, Finset.Subset.rfl⟩
    | succ n hqn ih =>
        intro hnu W hWcard hWdet
        have hqW : q < W.card := by
          rw [hWcard]
          exact Nat.lt_succ_of_le hqn
        have hmW : m < 2 * W.card := by
          rw [hWcard]
          exact hq (n + 1) (Nat.lt_succ_of_le hqn)
        obtain ⟨a, haW, hadet⟩ :=
          hdelete W (by rw [hWcard]; exact hnu) hqW hmW hWdet
        have hcardErase : (W.erase a).card = n := by
          rw [Finset.card_erase_of_mem haW, hWcard]
          exact Nat.add_sub_cancel n 1
        have hEraseLe : (W.erase a).card ≤ u := by
          rw [hcardErase]
          exact (Nat.le_succ n).trans hnu
        have hnLe : n ≤ u := hcardErase ▸ hEraseLe
        obtain ⟨T, hTcard, hTdet, hTsub⟩ :=
          ih hnLe (W.erase a) hcardErase hadet
        exact ⟨T, hTcard, hTdet, hTsub.trans (Finset.erase_subset a W)⟩
  intro W hWcard hWdet
  exact main W.card (by rw [hWcard]; exact hqu) (by rw [hWcard]) W rfl hWdet

/-- Combining immediate deletion with middle-level connectivity gives active
connectivity.  This is the exact generic interface for the staircase
hyperplane-deletion theorem; the latter is not assumed or proved here. -/
theorem activeConnected_of_immediateDeletion_of_middleConnected
    (hqu : q ≤ u) (hu : u ≤ m) (hq : ∀ s : ℕ, q < s → m < 2 * s)
    (hdelete : ImmediateDetectedDeletion α q u)
    (hmiddle : MiddleConnected α q u) : ActiveConnected α u := by
  exact activeConnected_of_detectedSubsetCover_of_middleConnected hu
    (detectedSubsetCover_of_immediateDetectedDeletion hqu hq hdelete) hmiddle


end Zpd.PaperM2.PartitionKernel
