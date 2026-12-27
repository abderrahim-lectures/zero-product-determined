import Research.Zpd.PaperNullstellensatzM2ResidualGap
import Research.Zpd.PaperNullstellensatzM2RunCover
import Research.Zpd.PaperNullstellensatzM2DetectedUnion
import Research.Zpd.PaperNullstellensatzM2ExchangeBridge

/-!
# Residual support and the equality case of run-cover bounds

For a detected root `T` with local scalar `lam`, an isolating superset of `T`
of allowed cardinality synchronizes the corresponding coefficient of `β` with
`lam * α`.  Consequently every support word of the residual `β - lam • α`
forces every isolating superset of `T` to have cardinality at least `d`.

The main theorem analyzes the equality case at the even boundary.  If a
residual support word has run-cover bound exactly `q + 2`, its run-cover set
`U` has exactly `q + 2` labels.  Immediate deletion gives a detected `q`-subset
`V` of `U`, and the residual union gap forces `U = T ∪ V` and
`|T ∩ V| + 2 = |T|`.  The set `V` is detected by `α` and carries a local scalar
different from `lam`.  This is a structural residual reduction; it does not
assert that the equality case is impossible.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ResidualRunCover

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.Integration

variable {m d : ℕ} {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-- An allowed isolating superset of a detected root synchronizes the
coefficient at the isolated word with the root's local scalar.  No nonzero
assumption on `α σ` is needed. -/
theorem apply_eq_of_isolating_superset
    (hP : PartitionProp α β d) {T : Finset (Fin m)} {lam : F}
    (hTdet : Detected α T)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hTU : T ⊆ U) (hUisol : Isolates U σ) (hUcard : U.card < d) :
    β σ = lam * α σ := by
  -- Compare the root scalar with the scalar on the isolating superset.
  obtain ⟨σ₀, hσ₀⟩ := hTdet
  obtain ⟨lamU, hU⟩ := hP U hUcard
  have hlam : lam = lamU := lam_eq_of_subset hTU hT hU σ₀ hσ₀
  have hcoeff := hU σ
  rw [partSum_of_singleton β hUisol, partSum_of_singleton α hUisol] at hcoeff
  rw [← hlam] at hcoeff
  exact hcoeff

/-- The residual vanishes at every word having an allowed isolating superset
of the detected root. -/
theorem residual_apply_eq_zero_of_isolating_superset
    (hP : PartitionProp α β d) {T : Finset (Fin m)} {lam : F}
    (hTdet : Detected α T)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hTU : T ⊆ U) (hUisol : Isolates U σ) (hUcard : U.card < d) :
    residual α β lam σ = 0 := by
  have hcoeff := apply_eq_of_isolating_superset hP hTdet hT hTU hUisol hUcard
  change β σ - lam * α σ = 0
  rw [hcoeff, sub_self]

/-- A residual support word forces every isolating superset of the root to
have cardinality at least `d`.  This is the contrapositive of the preceding
vanishing theorem and is stronger than a bound using only the run-cost
estimate, since the explicit run-cover finset can have duplicate selections. -/
theorem card_ge_of_residual_apply_ne_zero_of_isolating_superset
    (hP : PartitionProp α β d) {T : Finset (Fin m)} {lam : F}
    (hTdet : Detected α T)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hTU : T ⊆ U) (hUisol : Isolates U σ)
    (hσ : residual α β lam σ ≠ 0) :
    d ≤ U.card := by
  by_contra hnot
  have hUcard : U.card < d := Nat.lt_of_not_ge hnot
  exact hσ (residual_apply_eq_zero_of_isolating_superset
    hP hTdet hT hTU hUisol hUcard)

/-- If the run-cover bound is below `d`, the residual vanishes at that word. -/
theorem residual_apply_eq_zero_of_runCoverBound_lt
    (hP : PartitionProp α β d) {T : Finset (Fin m)} {lam : F}
    (hTdet : Detected α T)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    {σ : Equiv.Perm (Fin m)} (hbound : runCoverBound σ T < d) :
    residual α β lam σ = 0 := by
  obtain ⟨U, hTU, hUisol, hUcard⟩ := exists_isolating_superset_runCover σ T
  have hUlt : U.card < d := lt_of_le_of_lt hUcard hbound
  exact residual_apply_eq_zero_of_isolating_superset
    hP hTdet hT hTU hUisol hUlt

/-- Every residual support word has run-cover bound at least `d`. -/
theorem le_runCoverBound_of_residual_apply_ne_zero
    (hP : PartitionProp α β d) {T : Finset (Fin m)} {lam : F}
    (hTdet : Detected α T)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    {σ : Equiv.Perm (Fin m)} (hσ : residual α β lam σ ≠ 0) :
    d ≤ runCoverBound σ T := by
  by_contra hnot
  have hbound : runCoverBound σ T < d := Nat.lt_of_not_ge hnot
  exact hσ (residual_apply_eq_zero_of_runCoverBound_lt hP hTdet hT hbound)

/-- **Equality-case residual reduction at the even boundary.**  Suppose a
residual support word has run-cover bound exactly `q + 2`.  Its explicit
run-cover set `U` then has exactly `q + 2` labels and isolates the word.
Repeated immediate deletion supplies a `q`-subset `V` of `U` detected by the
residual.  The residual union gap forces `U = T ∪ V` and
`|T ∩ V| + 2 = |T|`.  Moreover `V` is detected by `α` and its local scalar
`lamV` is different from the root scalar `lam`.

This is the exact structural content of the smallest possible residual
run-cover bound.  The theorem does not claim that this equality case cannot
occur, and it does not by itself prove middle connectivity. -/
theorem exists_isolating_union_of_residual_apply_ne_zero_of_runCoverBound_eq
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    {T : Finset (Fin (2 * q))} {lam : F} {σ : Equiv.Perm (Fin (2 * q))}
    (hP : PartitionProp α β (q + 2))
    (hTdet : Detected α T)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    (hσ : residual α β lam σ ≠ 0)
    (hbound : runCoverBound σ T = q + 2) :
    ∃ (U V : Finset (Fin (2 * q))) (lamV : F),
      T ⊆ U ∧ Isolates U σ ∧ U.card = q + 2 ∧
      V ⊆ U ∧ V.card = q ∧ Detected α V ∧
      Detected (residual α β lam) V ∧
      (∀ τ, partSum β V τ = lamV * partSum α V τ) ∧ lamV ≠ lam ∧
      U = T ∪ V ∧ (T ∩ V).card + 2 = T.card := by
  -- The explicit run-cover set isolates `σ` and contains the root.
  obtain ⟨U, hTU, hUisol, hUbound⟩ := exists_isolating_superset_runCover σ T
  have hdU : q + 2 ≤ U.card :=
    card_ge_of_residual_apply_ne_zero_of_isolating_superset
      hP hTdet hT hTU hUisol hσ
  have hUle : U.card ≤ q + 2 := hUbound.trans_eq hbound
  have hUcard : U.card = q + 2 := Nat.le_antisymm hUle hdU
  -- Isolation turns the nonzero residual coefficient into detection of `U`.
  have hUdet : Detected (residual α β lam) U := by
    refine ⟨σ, ?_⟩
    rw [partSum_of_singleton _ hUisol]
    exact hσ
  -- Canonical immediate deletion lowers `U` to a detected middle subset.
  have hqU : q ≤ U.card := by
    rw [hUcard]
    have hclose : q ≤ q + 2 := by omega
    exact hclose
  obtain ⟨V, hVU, hVcard, hVdetRes⟩ :=
    exists_detected_q_subset_even hUdet hqU
  have hVlt : V.card < q + 2 := by
    rw [hVcard]
    have hclose : q < q + 2 := by omega
    exact hclose
  -- Residual detection implies source detection and a different local scalar.
  have hVdetα : Detected α V :=
    detected_alpha_of_detected_residual hP hVlt hVdetRes
  obtain ⟨lamV, hV⟩ := hP V hVlt
  have hne : lamV ≠ lam :=
    (detected_residual_iff_scalar_ne hVdetα hV).mp hVdetRes
  -- The residual union gap and containment in `U` have matching endpoints.
  have hunionGe : q + 2 ≤ (T ∪ V).card :=
    union_card_ge_of_detected_residual hP hTdet hT hVdetRes
  have hunionSub : T ∪ V ⊆ U := Finset.union_subset hTU hVU
  have hunionLe : (T ∪ V).card ≤ U.card := Finset.card_le_card hunionSub
  have hunionCard : (T ∪ V).card = q + 2 := by
    rw [hUcard] at hunionLe
    exact Nat.le_antisymm hunionLe hunionGe
  have hUunion : U = T ∪ V := by
    symm
    apply Finset.eq_of_subset_of_card_le hunionSub
    have hle : U.card ≤ (T ∪ V).card := by
      rw [hUcard, hunionCard]
    exact hle
  -- The union cardinality identity now gives the intersection equality.
  have hinter : (T ∩ V).card + 2 = T.card := by
    have hcard := Finset.card_union_add_card_inter T V
    rw [hunionCard, hVcard] at hcard
    have hclose : (T ∩ V).card + 2 = T.card := by omega
    exact hclose
  exact ⟨U, V, lamV, hTU, hUisol, hUcard, hVU, hVcard, hVdetα,
    hVdetRes, hV, hne, hUunion, hinter⟩

/-- **Two-step obstruction produced by the equality case.**  If additionally
`|T| ≤ q`, choose a `q`-set `W` with `T ⊆ W ⊆ U`.  Then `V` and `W` are
detected `q`-sets with different local scalars, `V ∪ W = U`, and
`|V ∩ W| + 2 = q`.  Every common one-exchange neighbor of `V` and `W` is
undetected.  Thus the equality case is exactly a distance-two scalar gap with
no detected two-step bridge; longer middle paths are not ruled out. -/
theorem exists_distance_two_commonNeighbor_obstruction_of_residual_runCover_eq
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    {T : Finset (Fin (2 * q))} {lam : F} {σ : Equiv.Perm (Fin (2 * q))}
    (hP : PartitionProp α β (q + 2))
    (hTdet : Detected α T)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    (hσ : residual α β lam σ ≠ 0)
    (hbound : runCoverBound σ T = q + 2)
    (hTcard : T.card ≤ q) :
    ∃ (U V W : Finset (Fin (2 * q))) (lamV lamW : F),
      Isolates U σ ∧ U.card = q + 2 ∧ T ⊆ W ∧ W ⊆ U ∧
      V.card = q ∧ W.card = q ∧ Detected α V ∧ Detected α W ∧
      (∀ τ, partSum β V τ = lamV * partSum α V τ) ∧
      (∀ τ, partSum β W τ = lamW * partSum α W τ) ∧
      lamV ≠ lamW ∧ V ∪ W = U ∧ (V ∩ W).card + 2 = q ∧
      ∀ X : Finset (Fin (2 * q)), X.card = q →
        (V ∪ X).card ≤ q + 1 → (W ∪ X).card ≤ q + 1 → ¬ Detected α X := by
  obtain ⟨U, V, lamV, hTU, hUisol, hUcard, hVU, hVcard, hVdetα,
    _hVdetRes, hV, hne, hUunion, _hinter⟩ :=
    exists_isolating_union_of_residual_apply_ne_zero_of_runCoverBound_eq
      hP hTdet hT hσ hbound
  -- Choose the middle set `W` between the root and the isolating set.
  have hqU : q ≤ U.card := by
    rw [hUcard]
    have hclose : q ≤ q + 2 := by omega
    exact hclose
  obtain ⟨W, hTW, hWU, hWcard⟩ :=
    Finset.exists_subsuperset_card_eq hTU hTcard hqU
  have hWdet : Detected α W := Detected.mono hTW hTdet
  have hWlt : W.card < q + 2 := by
    rw [hWcard]
    have hclose : q < q + 2 := by omega
    exact hclose
  obtain ⟨lamW, hW⟩ := hP W hWlt
  obtain ⟨σ₀, hσ₀⟩ := hTdet
  have hlamW : lam = lamW := lam_eq_of_subset hTW hT hW σ₀ hσ₀
  have hneVW : lamV ≠ lamW := by
    intro heq
    exact hne (heq.trans hlamW.symm)
  -- Since `T ⊆ W` and `U = T ∪ V`, the two middle sets cover `U`.
  have hUVW : U ⊆ V ∪ W := by
    rw [hUunion]
    exact Finset.union_subset
      (hTW.trans (Finset.subset_union_right (s₁ := V) (s₂ := W)))
      (Finset.subset_union_left (s₁ := V) (s₂ := W))
  have hVWU : V ∪ W ⊆ U := Finset.union_subset hVU hWU
  have hVWunion : V ∪ W = U := Finset.Subset.antisymm hVWU hUVW
  have hinterVW : (V ∩ W).card + 2 = q := by
    have hcard := Finset.card_union_add_card_inter V W
    rw [hVWunion, hUcard, hVcard, hWcard] at hcard
    have hclose : (V ∩ W).card + 2 = q := by omega
    exact hclose
  -- The canonical scalar-gap theorem excludes every detected common neighbor.
  have hcommon : ∀ X : Finset (Fin (2 * q)), X.card = q →
      (V ∪ X).card ≤ q + 1 → (W ∪ X).card ≤ q + 1 → ¬ Detected α X := by
    intro X hXcard hVX hWX
    exact evenBoundary_commonNeighbor_not_detected hP hVcard hWcard hXcard
      hVdetα hWdet hV hW hneVW hVX hWX
  exact ⟨U, V, W, lamV, lamW, hUisol, hUcard, hTW, hWU, hVcard, hWcard,
    hVdetα, hWdet, hV, hW, hneVW, hVWunion, hinterVW, hcommon⟩

end Zpd.PaperM2.ResidualRunCover
