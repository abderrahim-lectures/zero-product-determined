import Research.Zpd.PaperNullstellensatzM2ActiveGraph
import Research.Zpd.PaperNullstellensatzM2SingletonCover
import Research.Zpd.PaperNullstellensatzM2MiddleLevel
import Research.Zpd.PaperNullstellensatzM2ZeroTotalInterface
import Research.Zpd.PaperNullstellensatzM2Suspension
import Research.Zpd.PaperNullstellensatzM2EvenExchange
import Research.Zpd.PaperNullstellensatzM2HubMiddle

/-!
# Union-connectivity of detected staircase partitions

This file introduces a direct connectivity relation on *all* detected sets of
allowed size `|U| < d`.  Two detected `d`-small sets may be joined when the
cardinality of their union is again `< d`.  Along such an edge the local
proportionality constants `lam_U` and `lam_V` agree, because both refine the
common union `U ∪ V`.  Connectivity therefore makes the constants uniform on
all detected sets, and an isolating singleton cover then forces global
proportionality.

The main structural result is that union-connectivity is equivalent to
connectivity of the inclusion-minimal detected sets under the same union
relation.  Every detected set contains an inclusion-minimal detected subset,
and a union step between arbitrary detected sets descends to one between
chosen minimal subsets (which remain contained in the same union).

This gives an alternative sufficient target for the source theorem which does
not mention middle subsets, active-graph intersections, or immediate deletion.
We prove it follows from the canonical even-boundary middle-connectivity
predicate and, conversely, implies the full source statement.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m d : ℕ} {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-! ### Union steps and union-connectivity -/

/-- One edge between detected allowed sets whose union still has size `< d`.
All endpoint and union conditions are bundled so path induction carries the
needed detection facts without extra hypotheses. -/
def UnionStep (α : Equiv.Perm (Fin m) → F) (d : ℕ)
    (U V : Finset (Fin m)) : Prop :=
  U.card < d ∧ V.card < d ∧ Detected α U ∧ Detected α V ∧
    (U ∪ V).card < d

/-- Every two detected `d`-small sets are joined by a reflexive-transitive
chain of `UnionStep` edges. -/
def DetectedUnionConnected (α : Equiv.Perm (Fin m) → F) (d : ℕ) : Prop :=
  ∀ U V : Finset (Fin m), U.card < d → V.card < d →
    Detected α U → Detected α V →
      Relation.ReflTransGen (UnionStep α d) U V

/-- `UnionStep` is symmetric because the union is commutative. -/
lemma unionStep_symm {U V : Finset (Fin m)}
    (h : UnionStep α d U V) : UnionStep α d V U := by
  rcases h with ⟨hU, hV, hUd, hVd, hunion⟩
  exact ⟨hV, hU, hVd, hUd, by rwa [Finset.union_comm]⟩

/-- A union-step path can be run backwards. -/
lemma reflTransGen_unionStep_symm {U V : Finset (Fin m)}
    (h : Relation.ReflTransGen (UnionStep α d) U V) :
    Relation.ReflTransGen (UnionStep α d) V U := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head A B hAB hBV ih =>
      exact ih.trans (Relation.ReflTransGen.single (unionStep_symm hAB))

/-! ### Scalar propagation along a union path -/

/-- On a single union step the local proportionality constants agree: both
endpoint equations coarsen to the detected union, which is still allowed. -/
lemma lam_eq_of_unionStep (hP : PartitionProp α β d) {U V : Finset (Fin m)}
    (hstep : UnionStep α d U V) {lamU lamV : F}
    (hU : ∀ σ, partSum β U σ = lamU * partSum α U σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    lamU = lamV := by
  obtain ⟨_hUcard, _hVcard, hUdet, hVdet, hunionCard⟩ := hstep
  obtain ⟨lamW, hW⟩ := hP (U ∪ V) hunionCard
  obtain ⟨σ0, hσ0⟩ := hUdet
  have hUWlam : lamU = lamW :=
    lam_eq_of_subset Finset.subset_union_left hU hW σ0 hσ0
  obtain ⟨τ0, hτ0⟩ := hVdet
  have hVWlam : lamV = lamW :=
    lam_eq_of_subset Finset.subset_union_right hV hW τ0 hτ0
  exact hUWlam.trans hVWlam.symm

/-- Scalar equality propagates along an entire union path. -/
lemma lam_eq_of_unionPath (hP : PartitionProp α β d)
    {U V : Finset (Fin m)}
    (hpath : Relation.ReflTransGen (UnionStep α d) U V)
    (hVdet : Detected α V) {lamU lamV : F}
    (hU : ∀ σ, partSum β U σ = lamU * partSum α U σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    lamU = lamV := by
  revert lamU
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro lamU hU
      obtain ⟨σ0, hσ0⟩ := hVdet
      have heq : lamU * partSum α V σ0 = lamV * partSum α V σ0 := by
        rw [← hU σ0, ← hV σ0]
      exact mul_right_cancel₀ hσ0 heq
  | @head A C hAC hCV ih =>
      intro lamA hA
      have hstep := hAC
      obtain ⟨_hAcard, hCcard, _hAdet, _hCdet, _hunion⟩ := hAC
      obtain ⟨lamC, hC⟩ := hP C hCcard
      have hAClam : lamA = lamC := lam_eq_of_unionStep hP hstep hA hC
      have hCVlam : lamC = lamV := ih hC
      exact hAClam.trans hCVlam

/-- Union-connectivity makes the local proportionality constants uniform on
all detected allowed sets. -/
theorem uniformScalar_of_unionConnected (hP : PartitionProp α β d)
    (hconn : DetectedUnionConnected α d) :
    ∃ lam : F, ∀ U : Finset (Fin m), U.card < d → Detected α U →
      ∀ σ : Equiv.Perm (Fin m), partSum β U σ = lam * partSum α U σ := by
  by_cases hsome : ∃ U : Finset (Fin m), U.card < d ∧ Detected α U
  · obtain ⟨U0, hU0card, hU0det⟩ := hsome
    obtain ⟨lam0, hU0⟩ := hP U0 hU0card
    refine ⟨lam0, ?_⟩
    intro U hUcard hUdet
    obtain ⟨lamU, hU⟩ := hP U hUcard
    have hpath : Relation.ReflTransGen (UnionStep α d) U U0 :=
      hconn U U0 hUcard hU0card hUdet hU0det
    have hlam : lamU = lam0 :=
      lam_eq_of_unionPath hP hpath hU0det hU hU0
    intro σ
    rw [hU σ, hlam]
  · refine ⟨0, ?_⟩
    intro U hUcard hUdet
    exact (hsome ⟨U, hUcard, hUdet⟩).elim

/-! ### From uniform scalars to global proportionality -/

/-- If the partition scalar is uniform on detected allowed sets, then an
isolating cover of allowed size forces global proportionality.  The proof
splits on whether the coefficient at a word is zero: if the isolating set is
undetected, its block sum of `α` vanishes identically and hence so does its
block sum of `β`. -/
theorem exists_smul_of_uniformDetectedScalar
    (hcover : SingletonCover m (min (d - 1) m))
    (hu : min (d - 1) m < d)
    (hP : PartitionProp α β d) (lam : F)
    (huniform : ∀ U : Finset (Fin m), U.card < d → Detected α U →
      ∀ σ : Equiv.Perm (Fin m), partSum β U σ = lam * partSum α U σ) :
    ∃ lam' : F, β = lam' • α := by
  refine ⟨lam, ?_⟩
  funext σ
  obtain ⟨U, hUcard_eq, hUisol⟩ := hcover σ
  have hUcard : U.card < d := by rw [hUcard_eq]; exact hu
  have hpartβ : partSum β U σ = β σ := partSum_of_singleton β hUisol
  have hpartα : partSum α U σ = α σ := partSum_of_singleton α hUisol
  by_cases hdet : Detected α U
  · have h := huniform U hUcard hdet σ
    rw [hpartβ, hpartα] at h
    simpa only [Pi.smul_apply, smul_eq_mul] using h
  · obtain ⟨lamU, hU⟩ := hP U hUcard
    have h := hU σ
    rw [hpartβ, hpartα] at h
    have hαzero : α σ = 0 := by
      by_contra hne
      exact hdet ⟨σ, by rw [hpartα]; exact hne⟩
    rw [hαzero, mul_zero] at h
    simpa only [Pi.smul_apply, smul_eq_mul, hαzero, mul_zero] using h

/-- Union-connectivity suffices for the source proportionality conclusion. -/
theorem exists_smul_of_unionConnected_source
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (hP : PartitionProp α β d) (hconn : DetectedUnionConnected α d) :
    ∃ lam : F, β = lam • α := by
  obtain ⟨lam, huniform⟩ := uniformScalar_of_unionConnected hP hconn
  have hu : min (d - 1) m < d := by
    exact lt_of_le_of_lt (min_le_left (d - 1) m)
      (Nat.sub_lt (by omega) Nat.zero_lt_one)
  exact exists_smul_of_uniformDetectedScalar
    (singletonCover_source hd hm hsource) hu hP lam huniform

/-! ### Reduction to inclusion-minimal detected sets -/

/-- An inclusion-minimal detected set: it is detected and has no detected
proper subset. -/
def MinimalDetected (α : Equiv.Perm (Fin m) → F) (T : Finset (Fin m)) : Prop :=
  Detected α T ∧ ∀ A : Finset (Fin m), A ⊂ T → ¬ Detected α A

/-- Every detected set contains an inclusion-minimal detected subset.  The
proof is strong induction on the cardinality. -/
theorem exists_minimalDetected_subset
    {U : Finset (Fin m)} (hUdet : Detected α U) :
    ∃ T : Finset (Fin m), T ⊆ U ∧ MinimalDetected α T := by
  have main : ∀ n : ℕ, ∀ W : Finset (Fin m), W.card = n → Detected α W →
      ∃ T : Finset (Fin m), T ⊆ W ∧ MinimalDetected α T := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro W hWcard hWdet
        by_cases hproper : ∃ A : Finset (Fin m), A ⊂ W ∧ Detected α A
        · obtain ⟨A, hAW, hAdet⟩ := hproper
          have hAcard_lt : A.card < n := by
            rw [← hWcard]
            exact Finset.card_lt_card hAW
          obtain ⟨T, hTA, hTmin⟩ := ih A.card hAcard_lt A rfl hAdet
          exact ⟨T, hTA.trans (Finset.ssubset_iff_subset_ne.mp hAW).1, hTmin⟩
        · refine ⟨W, Finset.Subset.rfl, hWdet, ?_⟩
          intro A hAW hAdet
          exact hproper ⟨A, hAW, hAdet⟩
  exact main U.card U rfl hUdet

/-- Every inclusion-minimal detected set has allowed cardinality `< d` in the
source range.  Above `d - 1`, retained grid deletion produces a detected
proper subset, contradicting minimality. -/
theorem card_lt_of_minimalDetected_source
    (hsource : m < 2 * d - 3) {T : Finset (Fin m)}
    (hmin : MinimalDetected α T) : T.card < d := by
  by_contra hnot
  have hs : d ≤ T.card := Nat.le_of_not_gt hnot
  have hmT : m < 2 * T.card := by omega
  obtain ⟨a, haT, hEraseDet⟩ :=
    Zpd.PaperM2.Integration.immediateDeletionProperty_of_gridDeletion F m
      α T hmT hmin.1
  have hssub : T.erase a ⊂ T := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.erase_subset a T, ?_⟩
    intro heq
    have : a ∈ T.erase a := by rw [heq]; exact haT
    exact Finset.notMem_erase a T this
  exact hmin.2 (T.erase a) hssub hEraseDet

/-- Connectivity of inclusion-minimal detected sets under union steps. -/
def MinimalDetectedUnionConnected (α : Equiv.Perm (Fin m) → F) (d : ℕ) : Prop :=
  ∀ T V : Finset (Fin m), MinimalDetected α T → MinimalDetected α V →
    T.card < d → V.card < d →
      Relation.ReflTransGen (UnionStep α d) T V

/-- Union-connectivity is equivalent to connectivity of the minimal detected
sets.  For the forward direction, choose minimal detected subsets inside every
vertex of a path; containment in the same unions preserves the union steps. -/
theorem detectedUnionConnected_iff_minimalDetectedUnionConnected :
    DetectedUnionConnected α d ↔ MinimalDetectedUnionConnected α d := by
  constructor
  · intro hconn T V hTmin hVmin hTcard hVcard
    exact hconn T V hTcard hVcard hTmin.1 hVmin.1
  · intro hmin U V hUcard hVcard hUdet hVdet
    obtain ⟨T, hTU, hTmin⟩ := exists_minimalDetected_subset hUdet
    obtain ⟨W, hWV, hWmin⟩ := exists_minimalDetected_subset hVdet
    have hTcard : T.card < d :=
      lt_of_le_of_lt (Finset.card_le_card hTU) hUcard
    have hWcard : W.card < d :=
      lt_of_le_of_lt (Finset.card_le_card hWV) hVcard
    have hTUpath : Relation.ReflTransGen (UnionStep α d) U T := by
      apply Relation.ReflTransGen.single
      have hUT : U ∪ T = U := Finset.union_eq_left.mpr hTU
      exact ⟨hUcard, hTcard, hUdet, hTmin.1, by rw [hUT]; exact hUcard⟩
    have hTWpath : Relation.ReflTransGen (UnionStep α d) T W :=
      hmin T W hTmin hWmin hTcard hWcard
    have hWVpath : Relation.ReflTransGen (UnionStep α d) W V := by
      apply reflTransGen_unionStep_symm
      apply Relation.ReflTransGen.single
      have hVW : V ∪ W = V := Finset.union_eq_left.mpr hWV
      exact ⟨hVcard, hWcard, hVdet, hWmin.1, by rw [hVW]; exact hVcard⟩
    exact (hTUpath.trans hTWpath).trans hWVpath

/-! ### Relation with active connectivity -/

/-- Every detected set of allowed size extends to a detected `u`-set when
`|U| ≤ u ≤ m`. -/
lemma exists_detected_superset_card {u : ℕ} {U : Finset (Fin m)}
    (hUdet : Detected α U) (hUu : U.card ≤ u) (hu : u ≤ m) :
    ∃ W : Finset (Fin m), U ⊆ W ∧ W.card = u ∧ Detected α W := by
  have huα : u ≤ Fintype.card (Fin m) := by simpa only [Fintype.card_fin] using hu
  obtain ⟨W, hUW, hWcard⟩ := Finset.exists_superset_card_eq hUu huα
  exact ⟨W, hUW, hWcard, Detected.mono hUW hUdet⟩

/-- An active-graph path converts to a union-step path when the maximal size is
below `d`: each active edge `A -- B` factors as `A -- (A ∩ B) -- B`, and both
intermediate unions have cardinality `|A|` or `|B|`, hence are `< d`. -/
lemma unionPath_of_activePath {u : ℕ} (hu : u < d) {W X : Finset (Fin m)}
    (h : Relation.ReflTransGen (ActiveStep α u) W X) :
    Relation.ReflTransGen (UnionStep α d) W X := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head A B hAB hBX ih =>
      rcases hAB with ⟨hAcard, hBcard, hAdet, hBdet, hIdet⟩
      set I : Finset (Fin m) := A ∩ B
      have hIcard : I.card < d := by
        apply lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_left)
        rw [hAcard]
        exact hu
      have hAI : UnionStep α d A I := by
        refine ⟨?_, hIcard, hAdet, hIdet, ?_⟩
        · rw [hAcard]; exact hu
        · have hunion : A ∪ I = A := Finset.union_eq_left.mpr Finset.inter_subset_left
          rw [hunion, hAcard]; exact hu
      have hIB : UnionStep α d I B := by
        refine ⟨hIcard, ?_, hIdet, hBdet, ?_⟩
        · rw [hBcard]; exact hu
        · have hunion : I ∪ B = B := Finset.union_eq_right.mpr Finset.inter_subset_right
          rw [hunion, hBcard]; exact hu
      exact (Relation.ReflTransGen.single hAI).trans
        ((Relation.ReflTransGen.single hIB).trans ih)

/-- Active connectivity at the maximal size `u = min (d-1) m` implies
union-connectivity on all detected allowed sets.  A detected `U` is first
enlarged to a detected `u`-set; active edges are expanded into union steps
through their detected intersection. -/
theorem detectedUnionConnected_of_activeConnected
    (hd : 1 ≤ d) (hconn : ActiveConnected α (min (d - 1) m)) :
    DetectedUnionConnected α d := by
  intro U V hUcard hVcard hUdet hVdet
  have hUu : U.card ≤ min (d - 1) m := by
    have hUm : U.card ≤ m := by
      have h := Finset.card_le_card (Finset.subset_univ U)
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    have hUd : U.card ≤ d - 1 := by omega
    exact le_min hUd hUm
  have hVu : V.card ≤ min (d - 1) m := by
    have hVm : V.card ≤ m := by
      have h := Finset.card_le_card (Finset.subset_univ V)
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    have hVd : V.card ≤ d - 1 := by omega
    exact le_min hVd hVm
  have hu_le_m : min (d - 1) m ≤ m := min_le_right _ _
  have hu_lt_d : min (d - 1) m < d := by
    exact lt_of_le_of_lt (min_le_left (d - 1) m)
      (Nat.sub_lt (by omega) Nat.zero_lt_one)
  obtain ⟨W, hUW, hWcard, hWdet⟩ :=
    exists_detected_superset_card hUdet hUu hu_le_m
  obtain ⟨X, hVX, hXcard, hXdet⟩ :=
    exists_detected_superset_card hVdet hVu hu_le_m
  have hWX : Relation.ReflTransGen (ActiveStep α (min (d - 1) m)) W X :=
    hconn W X hWcard hXcard hWdet hXdet
  have hWXunion : Relation.ReflTransGen (UnionStep α d) W X :=
    unionPath_of_activePath hu_lt_d hWX
  have hUWstep : UnionStep α d U W := by
    refine ⟨hUcard, by rw [hWcard]; exact hu_lt_d, hUdet, hWdet, ?_⟩
    have hunion : U ∪ W = W := Finset.union_eq_right.mpr hUW
    rw [hunion, hWcard]; exact hu_lt_d
  have hXVstep : UnionStep α d X V := by
    refine ⟨by rw [hXcard]; exact hu_lt_d, hVcard, hXdet, hVdet, ?_⟩
    have hunion : X ∪ V = X := Finset.union_eq_left.mpr hVX
    rw [hunion, hXcard]; exact hu_lt_d
  exact (Relation.ReflTransGen.single hUWstep).trans
    (hWXunion.trans (Relation.ReflTransGen.single hXVstep))


/-! ### The small-detected-set case of even-boundary union-connectivity -/

/-- At the even boundary `m = 2*q`, a detected set of size at least `q` contains
a detected `q`-subset.  This is the detected-subset cover theorem obtained by
repeated immediate deletion; only the special case of cardinalities up to
`U.card` is needed here. -/
lemma exists_detected_q_subset_even {q : ℕ}
    {α : Equiv.Perm (Fin (2 * q)) → F} {U : Finset (Fin (2 * q))}
    (hUdet : Detected α U) (hqU : q ≤ U.card) :
    ∃ T : Finset (Fin (2 * q)), T ⊆ U ∧ T.card = q ∧ Detected α T := by
  have hdel : ImmediateDetectedDeletion α q U.card := by
    intro W _hWcard hqW _hmW hWdet
    exact Zpd.PaperM2.Integration.immediateDeletionProperty_of_gridDeletion F (2 * q)
      α W (by omega) hWdet
  have hcover : DetectedSubsetCover α q U.card :=
    detectedSubsetCover_of_immediateDetectedDeletion hqU (by intro s hs; omega) hdel
  obtain ⟨T, hTcard, hTdet, hTU⟩ := hcover U rfl hUdet
  exact ⟨T, hTU, hTcard, hTdet⟩

/-- Even-boundary union-connectivity holds whenever some detected set has
cardinality at most two.  Every detected allowed set is first reduced to a
detected `q`-set.  A detected `q`-set either already meets the small detected
set `H` (so the union has size at most `q+1 < q+2`), or one application of
canonical even exchange inserts an element of `H` while changing only one
element of the `q`-set. -/
theorem detectedUnionConnected_of_detected_card_le_two_even
    {q : ℕ} {α : Equiv.Perm (Fin (2 * q)) → F}
    {H : Finset (Fin (2 * q))} (hHdet : Detected α H) (hHcard : H.card ≤ 2) :
    DetectedUnionConnected α (q + 2) := by
  have hHle_m : H.card ≤ 2 * q := by
    have h := Finset.card_le_card (Finset.subset_univ H)
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  have hHcard_lt : H.card < q + 2 := by omega
  -- Direct union step from a detected `q`-set to `H` when the union is small.
  have direct_step : ∀ S : Finset (Fin (2 * q)), S.card = q → Detected α S →
      (S ∩ H).Nonempty → UnionStep α (q + 2) S H := by
    intro S hScard hSdet hinter
    have hScard_lt : S.card < q + 2 := by omega
    have hcardInter : 0 < (S ∩ H).card := Finset.card_pos.mpr hinter
    have hcardUnionEquiv := Finset.card_union_add_card_inter S H
    refine ⟨hScard_lt, hHcard_lt, hSdet, hHdet, ?_⟩
    have hsum_le : (S ∪ H).card + 1 ≤ q + 2 := by
      calc (S ∪ H).card + 1 ≤ (S ∪ H).card + (S ∩ H).card :=
            Nat.add_le_add_left (Nat.succ_le_of_lt hcardInter) _
        _ = S.card + H.card := hcardUnionEquiv
        _ ≤ q + 2 := by
            rw [hScard]
            exact Nat.add_le_add_left hHcard q
    exact Nat.lt_of_add_one_le hsum_le
  -- Each detected `q`-set connects to `H`.
  have qset_to_H : ∀ S : Finset (Fin (2 * q)), S.card = q → Detected α S →
      Relation.ReflTransGen (UnionStep α (q + 2)) S H := by
    intro S hScard hSdet
    by_cases hinter : (S ∩ H).Nonempty
    · exact Relation.ReflTransGen.single (direct_step S hScard hSdet hinter)
    · have hinterEmpty : S ∩ H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hinter
      by_cases hHsmall : H.card ≤ 1
      · have hScard_lt : S.card < q + 2 := by omega
        have hUnion_le : (S ∪ H).card < q + 2 := by
          calc
            (S ∪ H).card ≤ S.card + H.card := Finset.card_union_le S H
            _ ≤ q + 1 := by omega
            _ < q + 2 := by omega
        exact Relation.ReflTransGen.single
          ⟨hScard_lt, hHcard_lt, hSdet, hHdet, hUnion_le⟩
      · have hHcard2 : H.card = 2 := by omega
        have hHnonempty : H.Nonempty := by
          rw [← Finset.card_pos]
          exact Nat.lt_trans Nat.zero_lt_one (Nat.lt_of_not_ge hHsmall)
        obtain ⟨b, hbH⟩ := hHnonempty
        have hbS : b ∉ S := by
          intro hbS
          have hmem : b ∈ S ∩ H := Finset.mem_inter.mpr ⟨hbS, hbH⟩
          rw [hinterEmpty] at hmem
          exact Finset.notMem_empty b hmem
        obtain ⟨a, haS, hWdet⟩ :=
          Zpd.PaperM2.EvenBoundary.exists_detected_exchange_even α S hScard hSdet b hbS
        let W : Finset (Fin (2 * q)) := insert b (S.erase a)
        have hcardStep : CardStep q (q + 1) S W :=
          cardStep_erase_insert haS hbS hScard (le_refl (q + 1))
        obtain ⟨_, hWcard, hUnion_le⟩ := hcardStep
        have hWcard_lt : W.card < q + 2 := by omega
        have hStepSW : UnionStep α (q + 2) S W := by
          refine ⟨by omega, hWcard_lt, hSdet, hWdet, ?_⟩
          exact Nat.lt_succ_of_le hUnion_le
        have hbW : b ∈ W := Finset.mem_insert_self b (S.erase a)
        have hinterW : (W ∩ H).Nonempty := ⟨b, Finset.mem_inter.mpr ⟨hbW, hbH⟩⟩
        have hStepWH : UnionStep α (q + 2) W H :=
          direct_step W hWcard hWdet hinterW
        exact (Relation.ReflTransGen.single hStepSW).trans
          (Relation.ReflTransGen.single hStepWH)
  -- Reduce any detected allowed set to a detected `q`-set.
  have reduce_to_q : ∀ S : Finset (Fin (2 * q)), S.card < q + 2 → Detected α S →
      ∃ T : Finset (Fin (2 * q)), T.card = q ∧ Detected α T ∧
        Relation.ReflTransGen (UnionStep α (q + 2)) S T := by
    intro S hScard hSdet
    by_cases hSq : S.card ≤ q
    · have hq_le_m : q ≤ 2 * q := by omega
      obtain ⟨T, hST, hTcard, hTdet⟩ :=
        exists_detected_superset_card hSdet hSq hq_le_m
      have hstep : UnionStep α (q + 2) S T := by
        have hUT : S ∪ T = T := Finset.union_eq_right.mpr hST
        refine ⟨hScard, by omega, hSdet, hTdet, ?_⟩
        rw [hUT, hTcard]
        exact Nat.lt_succ_of_le (Nat.le_succ q)
      exact ⟨T, hTcard, hTdet, Relation.ReflTransGen.single hstep⟩
    · have hSgeq : q ≤ S.card := Nat.le_of_not_ge hSq
      obtain ⟨T, hTS, hTcard, hTdet⟩ := exists_detected_q_subset_even hSdet hSgeq
      have hstep : UnionStep α (q + 2) S T := by
        have hUT : S ∪ T = S := Finset.union_eq_left.mpr hTS
        refine ⟨hScard, by omega, hSdet, hTdet, ?_⟩
        rw [hUT]
        exact hScard
      exact ⟨T, hTcard, hTdet, Relation.ReflTransGen.single hstep⟩
  intro U V hUcard hVcard hUdet hVdet
  obtain ⟨T, hTcard, hTdet, hUtoT⟩ := reduce_to_q U hUcard hUdet
  obtain ⟨W, hWcard, hWdet, hVtoW⟩ := reduce_to_q V hVcard hVdet
  have hTtoH := qset_to_H T hTcard hTdet
  have hWtoH := qset_to_H W hWcard hWdet
  exact hUtoT.trans (hTtoH.trans
    ((reflTransGen_unionStep_symm hWtoH).trans (reflTransGen_unionStep_symm hVtoW)))

end Zpd.PaperM2.PartitionKernel

/-! ### Source-level integration -/

universe u

namespace Zpd.PaperM2.Integration

open Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F] {m d : ℕ}

/-- Zero-total union-connectivity in the source range, uniformly over the
range parameters. -/
def SourceZeroTotalUnion (F : Type*) [Field F] (d m : ℕ) : Prop :=
  ∀ (_hd : 2 ≤ d) (_hm : 1 ≤ m) (_hsource : m < 2 * d - 3)
    (f : Zpd.PaperM2.Pm F m),
    (∑ σ : Equiv.Perm (Fin m), f σ) = 0 → DetectedUnionConnected f d

/-- Even-boundary union-connectivity predicate, directly analogous to
`Suspension.EvenBoundaryMiddleConnected`. -/
def EvenBoundaryUnionConnected (F : Type*) [Field F] (d : ℕ) : Prop :=
  SourceZeroTotalUnion F d (2 * d - 4)

/-- Union-connectivity implies the canonical zero-total source property. -/
theorem zeroTotalSourceProperty_of_sourceUnion
    (h : SourceZeroTotalUnion F d m) (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hsource : m < 2 * d - 3) : ZeroTotalSourceProperty F d m := by
  intro f g hZ hf _hg
  have hP : PartitionProp f g d :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
  exact exists_smul_of_unionConnected_source hd hm hsource hP
    (h hd hm hsource f hf)

/-- Union-connectivity on the even boundary implies the full source theorem,
by the canonical block-ascent reduction and right suspension for the odd
boundary. -/
theorem paper_thm_source_of_evenBoundaryUnionConnected
    (heven : ∀ (F : Type u) [Field F] (d : ℕ), 2 ≤ d →
      EvenBoundaryUnionConnected F d) :
    ∀ (F : Type u) [Field F] (d m : ℕ),
      Zpd.PaperM2.paper_thm_source_statement F d m := by
  apply Zpd.PaperM2.BlockAscent.paper_thm_source_of_boundary
  · intro F _instF d hd
    by_cases hd2 : d = 2
    · subst d
      apply paper_thm_source_of_zeroTotal
      intro f g hZ _hf _hg
      have hP : PartitionProp f g 2 :=
        Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
      exact partitionProp_of_lt (by norm_num : (2 * 2 - 4) < 2) hP
    · have hd3 : 3 ≤ d := by omega
      have hzero : ZeroTotalSourceProperty F d (2 * d - 4) :=
        zeroTotalSourceProperty_of_sourceUnion (m := 2 * d - 4)
          (heven F d hd) hd (by omega) (by omega)
      exact paper_thm_source_of_zeroTotal hzero
  · intro F _instF d hd
    -- Odd boundary: suspend on the right to the even boundary.
    apply paper_thm_source_of_zeroTotal
    intro f g hZ hf _hg
    have hmpos : 1 ≤ 2 * d - 5 := by omega
    have hsource' : 2 * d - 5 + 1 < 2 * d - 3 := by omega
    have hP : PartitionProp f g d :=
      Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ
    have hP' : PartitionProp (Zpd.PaperM2.Suspension.suspendRight f)
        (Zpd.PaperM2.Suspension.suspendRight g) d :=
      Zpd.PaperM2.Suspension.partitionProp_suspendRight hP
    have hf' : (∑ τ : Equiv.Perm (Fin (2 * d - 5 + 1)),
        Zpd.PaperM2.Suspension.suspendRight f τ) = 0 := by
      rw [Zpd.PaperM2.Suspension.sum_suspendRight]
      exact hf
    have hdegree : 2 * d - 5 + 1 = 2 * d - 4 := by omega
    have hEven' : SourceZeroTotalUnion F d (2 * d - 5 + 1) := by
      rw [hdegree]
      exact heven F d (by omega)
    have hunion : DetectedUnionConnected
        (Zpd.PaperM2.Suspension.suspendRight f) d :=
      hEven' (by omega) (by omega) hsource'
        (Zpd.PaperM2.Suspension.suspendRight f) hf'
    obtain ⟨lam, hlam⟩ := exists_smul_of_unionConnected_source
      (d := d) (m := 2 * d - 5 + 1) (by omega) (by omega) hsource' hP' hunion
    refine ⟨lam, ?_⟩
    funext σ
    have hcoef := congrFun hlam (Zpd.PaperM2.Suspension.lastEmbed σ)
    simp only [Pi.smul_apply, smul_eq_mul] at hcoef
    rw [Zpd.PaperM2.Suspension.suspendRight_lastEmbed,
      Zpd.PaperM2.Suspension.suspendRight_lastEmbed] at hcoef
    simpa only [Pi.smul_apply, smul_eq_mul] using hcoef

/-- The canonical even-boundary middle-connectivity predicate implies the
even-boundary union-connectivity predicate.  This uses the already-proved
immediate deletion property to obtain active connectivity, then converts
active edges through detected intersections into union steps. -/
theorem evenBoundaryUnionConnected_of_evenBoundaryMiddle
    (hmid : Zpd.PaperM2.Suspension.EvenBoundaryMiddleConnected F d)
    (hd : 2 ≤ d) : EvenBoundaryUnionConnected F d := by
  intro _hd hm hsource f hf
  have hactiveSource : SourceZeroTotalActive F d (2 * d - 4) :=
    sourceZeroTotalActive_of_sourceMiddle hmid
      (immediateDeletionProperty_of_gridDeletion F (2 * d - 4))
  have hactive : ActiveConnected f (min (d - 1) (2 * d - 4)) :=
    hactiveSource hd hm hsource f hf
  exact detectedUnionConnected_of_activeConnected (α := f) (by omega) hactive

end Zpd.PaperM2.Integration
