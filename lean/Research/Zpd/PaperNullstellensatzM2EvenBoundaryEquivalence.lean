import Research.Zpd.PaperNullstellensatzM2DetectedUnion

/-!
# Active, union, and middle connectivity at the even boundary

At length `2*q` and union budget `q + 2`, every detected set of allowed size
has a fiber of detected `q`-sets.  A small set uses its `q`-supersets; a set of
size `q + 1` uses its detected `q`-subsets supplied by immediate deletion.
Each fiber is connected in the middle graph, and a union step lifts to a
middle path between its fibers.  Thus union connectivity implies middle
connectivity.  Together with the canonical middle-to-active-to-union
implications, this shows that the three direct connectivity formulations are
equivalent (for `q > 0` in the statements involving active maximal sets).

As a corollary, the already-proved union-connectivity theorem for a detected
set of cardinality at most two also closes the middle graph in that case.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F]

/-- The detected `q`-sets attached to an allowed detected set `U` at the even
boundary.  If `U` is small, its fiber consists of `q`-supersets; otherwise it
consists of `q`-subsets. -/
def MiddleFiber {q : ℕ} (α : Equiv.Perm (Fin (2 * q)) → F)
    (U A : Finset (Fin (2 * q))) : Prop :=
  A.card = q ∧ Detected α A ∧
    (U.card ≤ q → U ⊆ A) ∧ (q < U.card → A ⊆ U)

/-- A detected `q`-set belongs to its own fiber. -/
lemma middleFiber_self {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F}
    {T : Finset (Fin (2 * q))} (hTcard : T.card = q) (hTdet : Detected α T) :
    MiddleFiber α T T := by
  exact ⟨hTcard, hTdet, fun _ => Finset.Subset.rfl, fun _ => Finset.Subset.rfl⟩

/-- Every fiber is connected in the middle graph.  For a small `U`, this is
Johnson connectivity of its `q`-supersets.  For a large `U`, any two fiber
elements form one middle step inside `U`. -/
lemma middleFiber_connected {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F}
    {U A B : Finset (Fin (2 * q))} (hUcard : U.card ≤ q + 1)
    (hUdet : Detected α U) (hA : MiddleFiber α U A) (hB : MiddleFiber α U B) :
    Relation.ReflTransGen (MiddleStep α q (q + 1)) A B := by
  rcases hA with ⟨hAcard, hAdet, hAsmall, hAlarge⟩
  rcases hB with ⟨hBcard, hBdet, hBsmall, hBlarge⟩
  by_cases hUq : U.card ≤ q
  · have hcommon : Relation.ReflTransGen (CommonStep U q (q + 1)) A B :=
      johnsonConnected_common U A B (le_refl (q + 1))
        (hAsmall hUq) (hBsmall hUq) hAcard hBcard
    refine Relation.ReflTransGen.mono (r := CommonStep U q (q + 1))
      (p := MiddleStep α q (q + 1)) (fun S R h => ?_) A B hcommon
    rcases h with ⟨⟨hScard, hRcard, hunion⟩, hUS, hUR⟩
    exact ⟨hScard, hRcard, Detected.mono hUS hUdet,
      Detected.mono hUR hUdet, hunion⟩
  · have hUlarge : q < U.card := Nat.lt_of_not_ge hUq
    apply Relation.ReflTransGen.single
    refine ⟨hAcard, hBcard, hAdet, hBdet, ?_⟩
    calc
      (A ∪ B).card ≤ U.card :=
        Finset.card_le_card (Finset.union_subset (hAlarge hUlarge) (hBlarge hUlarge))
      _ ≤ q + 1 := hUcard

/-- Inside any `C` containing `U` and having at least `q` elements, the fiber
of `U` has an element contained in `C`.  The large case uses canonical
immediate deletion down to the middle level. -/
lemma exists_middleFiber_subset {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F}
    {U C : Finset (Fin (2 * q))} (_hUcard : U.card ≤ q + 1)
    (hUdet : Detected α U) (hUC : U ⊆ C) (hqC : q ≤ C.card) :
    ∃ A : Finset (Fin (2 * q)), MiddleFiber α U A ∧ A ⊆ C := by
  by_cases hUq : U.card ≤ q
  · obtain ⟨A, hUA, hAC, hAcard⟩ :=
      Finset.exists_subsuperset_card_eq (s := U) (t := C) (n := q) hUC hUq hqC
    refine ⟨A, ⟨hAcard, Detected.mono hUA hUdet, fun _ => hUA, ?_⟩, hAC⟩
    intro hlarge
    exact (Nat.not_lt_of_ge hUq hlarge).elim
  · have hlarge : q < U.card := Nat.lt_of_not_ge hUq
    obtain ⟨A, hAU, hAcard, hAdet⟩ :=
      exists_detected_q_subset_even hUdet (Nat.le_of_lt hlarge)
    refine ⟨A, ⟨hAcard, hAdet, ?_, fun _ => hAU⟩, hAU.trans hUC⟩
    intro hsmall
    exact (Nat.not_lt_of_ge hsmall hlarge).elim

/-- A union step lifts to a middle path from any element of the source fiber
to some element of the target fiber. -/
lemma exists_middleFiber_path_of_unionStep {q : ℕ}
    {α : Equiv.Perm (Fin (2 * q)) → F} {U W A : Finset (Fin (2 * q))}
    (hstep : UnionStep α (q + 2) U W) (hA : MiddleFiber α U A) :
    ∃ B : Finset (Fin (2 * q)), MiddleFiber α W B ∧
      Relation.ReflTransGen (MiddleStep α q (q + 1)) A B := by
  rcases hstep with ⟨hUcard, hWcard, hUdet, hWdet, hunion⟩
  have hUle : U.card ≤ q + 1 := by omega
  have hWle : W.card ≤ q + 1 := by omega
  have hunionLe : (U ∪ W).card ≤ q + 1 := by omega
  by_cases hunionSmall : (U ∪ W).card ≤ q
  · have hUnionDet : Detected α (U ∪ W) :=
      Detected.mono Finset.subset_union_left hUdet
    have hq_m : q ≤ 2 * q := by omega
    obtain ⟨C, hUnionC, hCcard, hCdet⟩ :=
      exists_detected_superset_card hUnionDet hunionSmall hq_m
    have hUq : U.card ≤ q :=
      (Finset.card_le_card Finset.subset_union_left).trans hunionSmall
    have hWq : W.card ≤ q :=
      (Finset.card_le_card Finset.subset_union_right).trans hunionSmall
    have hUC : U ⊆ C := Finset.subset_union_left.trans hUnionC
    have hWC : W ⊆ C := Finset.subset_union_right.trans hUnionC
    have hCfiberU : MiddleFiber α U C := by
      refine ⟨hCcard, hCdet, fun _ => hUC, ?_⟩
      intro hlarge
      exact (Nat.not_lt_of_ge hUq hlarge).elim
    have hCfiberW : MiddleFiber α W C := by
      refine ⟨hCcard, hCdet, fun _ => hWC, ?_⟩
      intro hlarge
      exact (Nat.not_lt_of_ge hWq hlarge).elim
    exact ⟨C, hCfiberW, middleFiber_connected hUle hUdet hA hCfiberU⟩
  · have hqUnion : q ≤ (U ∪ W).card := by omega
    obtain ⟨A', hA'fiber, hA'C⟩ :=
      exists_middleFiber_subset hUle hUdet Finset.subset_union_left hqUnion
    obtain ⟨B, hBfiber, hBC⟩ :=
      exists_middleFiber_subset hWle hWdet Finset.subset_union_right hqUnion
    have hAA' : Relation.ReflTransGen (MiddleStep α q (q + 1)) A A' :=
      middleFiber_connected hUle hUdet hA hA'fiber
    refine ⟨B, hBfiber, hAA'.tail ?_⟩
    refine ⟨hA'fiber.1, hBfiber.1, hA'fiber.2.1, hBfiber.2.1, ?_⟩
    exact (Finset.card_le_card (Finset.union_subset hA'C hBC)).trans hunionLe

/-- Union connectivity implies middle connectivity at the even boundary.
The induction carries one middle-fiber element through each union edge. -/
theorem middleConnected_of_detectedUnionConnected_even {q : ℕ}
    {α : Equiv.Perm (Fin (2 * q)) → F}
    (hconn : DetectedUnionConnected α (q + 2)) :
    MiddleConnected α q (q + 1) := by
  have liftPath : ∀ {U V : Finset (Fin (2 * q))},
      Relation.ReflTransGen (UnionStep α (q + 2)) U V →
      ∀ {A : Finset (Fin (2 * q))}, MiddleFiber α U A →
        ∃ B : Finset (Fin (2 * q)), MiddleFiber α V B ∧
          Relation.ReflTransGen (MiddleStep α q (q + 1)) A B := by
    intro U V hpath
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl =>
        intro A hA
        exact ⟨A, hA, Relation.ReflTransGen.refl⟩
    | @head U W hUW hWV ih =>
        intro A hA
        obtain ⟨B, hB, hAB⟩ := exists_middleFiber_path_of_unionStep hUW hA
        obtain ⟨C, hC, hBC⟩ := ih hB
        exact ⟨C, hC, hAB.trans hBC⟩
  intro T V hTcard hVcard hTdet hVdet
  have hTallowed : T.card < q + 2 := by omega
  have hVallowed : V.card < q + 2 := by omega
  have hpath : Relation.ReflTransGen (UnionStep α (q + 2)) T V :=
    hconn T V hTallowed hVallowed hTdet hVdet
  obtain ⟨B, hB, hTB⟩ := liftPath hpath (middleFiber_self hTcard hTdet)
  have hVle : V.card ≤ q + 1 := by omega
  exact hTB.trans (middleFiber_connected hVle hVdet hB (middleFiber_self hVcard hVdet))

/-- A detected set of size at most two gives middle connectivity, via the
canonical even-boundary union-connectivity theorem. -/
theorem middleConnected_of_detected_card_le_two_even {q : ℕ}
    {α : Equiv.Perm (Fin (2 * q)) → F} {H : Finset (Fin (2 * q))}
    (hHdet : Detected α H) (hHcard : H.card ≤ 2) :
    MiddleConnected α q (q + 1) := by
  exact middleConnected_of_detectedUnionConnected_even
    (detectedUnionConnected_of_detected_card_le_two_even hHdet hHcard)

/-- Middle connectivity gives active connectivity at the even boundary. -/
theorem activeConnected_of_middleConnected_even {q : ℕ} (hq : 1 ≤ q)
    {α : Equiv.Perm (Fin (2 * q)) → F}
    (hmid : MiddleConnected α q (q + 1)) : ActiveConnected α (q + 1) := by
  have hdel : ImmediateDetectedDeletion α q (q + 1) := by
    intro W _hW _hqW hmW hWdet
    exact Zpd.PaperM2.Integration.immediateDeletionProperty_of_gridDeletion
      F (2 * q) α W (by omega) hWdet
  exact activeConnected_of_immediateDeletion_of_middleConnected
    (by omega) (by omega) (fun s hs => by omega) hdel hmid

/-- At the even boundary, active connectivity implies middle connectivity. -/
theorem middleConnected_of_activeConnected_even {q : ℕ} (hq : 1 ≤ q)
    {α : Equiv.Perm (Fin (2 * q)) → F}
    (hactive : ActiveConnected α (q + 1)) : MiddleConnected α q (q + 1) := by
  have hmin : min (q + 2 - 1) (2 * q) = q + 1 := by omega
  have hactive' : ActiveConnected α (min (q + 2 - 1) (2 * q)) := by
    rw [hmin]
    exact hactive
  exact middleConnected_of_detectedUnionConnected_even
    (detectedUnionConnected_of_activeConnected (by omega) hactive')

/-- The direct active and middle formulations are equivalent at the even
boundary. -/
theorem activeConnected_iff_middleConnected_even {q : ℕ} (hq : 1 ≤ q)
    {α : Equiv.Perm (Fin (2 * q)) → F} :
    ActiveConnected α (q + 1) ↔ MiddleConnected α q (q + 1) := by
  exact ⟨middleConnected_of_activeConnected_even hq,
    activeConnected_of_middleConnected_even hq⟩

/-- Middle connectivity also gives union connectivity at the even boundary. -/
theorem detectedUnionConnected_of_middleConnected_even {q : ℕ} (hq : 1 ≤ q)
    {α : Equiv.Perm (Fin (2 * q)) → F}
    (hmid : MiddleConnected α q (q + 1)) : DetectedUnionConnected α (q + 2) := by
  have hactive : ActiveConnected α (q + 1) :=
    activeConnected_of_middleConnected_even hq hmid
  have hmin : min (q + 2 - 1) (2 * q) = q + 1 := by omega
  have hactive' : ActiveConnected α (min (q + 2 - 1) (2 * q)) := by
    rw [hmin]
    exact hactive
  exact detectedUnionConnected_of_activeConnected (by omega) hactive'

/-- All three connectivity formulations are equivalent at the even boundary. -/
theorem middleConnected_iff_detectedUnionConnected_even {q : ℕ} (hq : 1 ≤ q)
    {α : Equiv.Perm (Fin (2 * q)) → F} :
    MiddleConnected α q (q + 1) ↔ DetectedUnionConnected α (q + 2) := by
  exact ⟨detectedUnionConnected_of_middleConnected_even hq,
    middleConnected_of_detectedUnionConnected_even⟩

end Zpd.PaperM2.PartitionKernel
