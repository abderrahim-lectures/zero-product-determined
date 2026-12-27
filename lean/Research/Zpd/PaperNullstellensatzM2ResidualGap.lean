import Research.Zpd.PaperNullstellensatzM2Coarsening

/-!
# Residual gaps between unequal staircase scalars

For a detected set `T`, choose the scalar supplied by `PartitionProp` and form
the residual coefficient vector `β - λ • α`.  Coarsening propagates `λ` to
every allowed superset of `T`, so the residual vanishes on all those supersets.
Detection is upward closed; consequently a detected set of the residual cannot
have too small a union with `T`.  The resulting cardinality gap is elementary
and does not use the cube-filtration theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m d : ℕ} {F : Type*} [Field F]
variable {α β : Equiv.Perm (Fin m) → F}

/-- The coefficient vector left after subtracting the local scalar `lam * α`
from `β`.  Its block sums measure a change of scalar between two partitions. -/
noncomputable def residual (α β : Equiv.Perm (Fin m) → F) (lam : F) :
    Equiv.Perm (Fin m) → F :=
  β - lam • α

/-- Block sums are linear, so a residual block sum is the difference of the
two original block sums after multiplying the `α`-sum by `lam`. -/
lemma partSum_residual (α β : Equiv.Perm (Fin m) → F) (lam : F)
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum (residual α β lam) U σ =
      partSum β U σ - lam * partSum α U σ := by
  unfold partSum residual
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- A residual-detected set is detected by the original source vector.
Indeed, if every source block sum vanished, `PartitionProp` would force every
`β` block sum to vanish as well, and hence every residual block sum would
vanish. -/
lemma detected_alpha_of_detected_residual
    (hP : PartitionProp α β d) {V : Finset (Fin m)} (hVcard : V.card < d)
    {lam : F} (hVdet : Detected (residual α β lam) V) : Detected α V := by
  obtain ⟨σ, hσ⟩ := hVdet
  refine ⟨σ, ?_⟩
  intro hα
  obtain ⟨lamV, hV⟩ := hP V hVcard
  have hβ : partSum β V σ = 0 := by
    rw [hV σ, hα, mul_zero]
  apply hσ
  rw [partSum_residual, hβ, hα, mul_zero, sub_zero]

/-- At a source-detected set, the residual for `lamT` is detected exactly
when the local scalar `lamV` differs from `lamT`.  This is the precise
complement-of-a-scalar-class description of residual detection. -/
lemma detected_residual_iff_scalar_ne
    {V : Finset (Fin m)} (hVdet : Detected α V) {lamT lamV : F}
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    Detected (residual α β lamT) V ↔ lamV ≠ lamT := by
  constructor
  · intro hres heq
    obtain ⟨σ, hσ⟩ := hres
    apply hσ
    rw [partSum_residual, hV σ, ← heq]
    exact sub_self _
  · intro hne
    obtain ⟨σ, hσ⟩ := hVdet
    refine ⟨σ, ?_⟩
    rw [partSum_residual, hV σ]
    have hfactor : lamV - lamT ≠ 0 := sub_ne_zero.mpr hne
    have hmul : (lamV - lamT) * partSum α V σ ≠ 0 :=
      mul_ne_zero hfactor hσ
    simpa only [sub_mul] using hmul

/-- Unequal local scalars force a union-cardinality gap.  If the union were
allowed, coarsening would propagate the scalar from `T` to the union, making
the residual vanish there; upward closure would then contradict detection of
the residual on `V`. -/
theorem union_card_ge_of_detected_residual
    (hP : PartitionProp α β d) {T V : Finset (Fin m)}
    (hTdet : Detected α T) {lam : F}
    (hT : ∀ σ, partSum β T σ = lam * partSum α T σ)
    (hVdet : Detected (residual α β lam) V) :
    d ≤ (T ∪ V).card := by
  by_contra hnot
  have hunion : (T ∪ V).card < d := Nat.lt_of_not_ge hnot
  obtain ⟨lamW, hW⟩ := hP (T ∪ V) hunion
  obtain ⟨σT, hσT⟩ := hTdet
  have hlam : lam = lamW :=
    lam_eq_of_subset Finset.subset_union_left hT hW σT hσT
  have hWzero : ∀ σ, partSum (residual α β lam) (T ∪ V) σ = 0 := by
    intro σ
    rw [partSum_residual, hW σ, ← hlam]
    exact sub_self _
  obtain ⟨σW, hσW⟩ :=
    Detected.mono (Finset.subset_union_right (s₁ := T) (s₂ := V)) hVdet
  exact hσW (hWzero σW)

/-- The union gap implies the simpler sum-of-cardinalities gap. -/
theorem card_add_ge_of_detected_residual
    (hP : PartitionProp α β d) {T V : Finset (Fin m)}
    (hTdet : Detected α T) {lam : F}
    (hT : ∀ σ, partSum β T σ = lam * partSum α T σ)
    (hVdet : Detected (residual α β lam) V) :
    d ≤ T.card + V.card := by
  exact (union_card_ge_of_detected_residual hP hTdet hT hVdet).trans
    (Finset.card_union_le T V)

/-- Different scalars on two source-detected sets force their cardinalities
to sum to at least `d`.  This is the scalar-class form of the residual gap. -/
theorem card_add_ge_of_scalars_ne
    (hP : PartitionProp α β d) {U V : Finset (Fin m)}
    (hUdet : Detected α U) (hVdet : Detected α V) {lamU lamV : F}
    (hU : ∀ σ, partSum β U σ = lamU * partSum α U σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hne : lamU ≠ lamV) :
    d ≤ U.card + V.card := by
  have hres : Detected (residual α β lamU) V :=
    (detected_residual_iff_scalar_ne hVdet hV).mpr (Ne.symm hne)
  exact card_add_ge_of_detected_residual hP hUdet hU hres

/-- Contrapositive of the scalar gap: detected sets whose cardinalities sum
to less than `d` carry the same scalar. -/
theorem scalar_eq_of_card_add_lt
    (hP : PartitionProp α β d) {U V : Finset (Fin m)}
    (hUdet : Detected α U) (hVdet : Detected α V) {lamU lamV : F}
    (hU : ∀ σ, partSum β U σ = lamU * partSum α U σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hcard : U.card + V.card < d) :
    lamU = lamV := by
  by_contra hne
  have hge := card_add_ge_of_scalars_ne hP hUdet hVdet hU hV hne
  exact (Nat.not_lt_of_ge hge) hcard

/-- The intersection form of the scalar gap.  It is often more informative
than the sum form because it bounds directly how much two differently scaled
detected sets may overlap. -/
theorem card_inter_add_le_of_scalars_ne
    (hP : PartitionProp α β d) {U V : Finset (Fin m)}
    (hUdet : Detected α U) (hVdet : Detected α V) {lamU lamV : F}
    (hU : ∀ σ, partSum β U σ = lamU * partSum α U σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hne : lamU ≠ lamV) :
    d + (U ∩ V).card ≤ U.card + V.card := by
  have hres : Detected (residual α β lamU) V :=
    (detected_residual_iff_scalar_ne hVdet hV).mpr (Ne.symm hne)
  have hgap := union_card_ge_of_detected_residual hP hUdet hU hres
  rw [← Finset.card_union_add_card_inter U V]
  exact Nat.add_le_add_right hgap (U ∩ V).card

/-- At depth exactly two above the cardinality of `V`, a differently scaled
`U` must miss at least two elements of `U` from `V`.  In the even-boundary
application `V` is a `q`-set and `d = q + 2`, so this is the statement that
the intersection has cardinality at most `U.card - 2` (written without
truncated subtraction). -/
theorem inter_card_add_two_le_of_scalars_ne_of_depth_eq_card_add_two
    (hP : PartitionProp α β d) {U V : Finset (Fin m)}
    (hUdet : Detected α U) (hVdet : Detected α V) {lamU lamV : F}
    (hU : ∀ σ, partSum β U σ = lamU * partSum α U σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hne : lamU ≠ lamV) (hd : d = V.card + 2) :
    (U ∩ V).card + 2 ≤ U.card := by
  have hgap := card_inter_add_le_of_scalars_ne hP hUdet hVdet hU hV hne
  subst d
  have hgap' : (U ∩ V).card + 2 + V.card ≤ U.card + V.card := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hgap
  exact Nat.le_of_add_le_add_right hgap'

/-- Contrapositive of the preceding intersection bound: at depth `|V| + 2`,
large enough overlap forces the two local scalars to agree. -/
theorem scalar_eq_of_depth_eq_card_add_two_of_inter_card_lt
    (hP : PartitionProp α β d) {U V : Finset (Fin m)}
    (hUdet : Detected α U) (hVdet : Detected α V) {lamU lamV : F}
    (hU : ∀ σ, partSum β U σ = lamU * partSum α U σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hd : d = V.card + 2) (hinter : U.card < (U ∩ V).card + 2) :
    lamU = lamV := by
  by_contra hne
  have hle := inter_card_add_two_le_of_scalars_ne_of_depth_eq_card_add_two
    hP hUdet hVdet hU hV hne hd
  exact (Nat.not_le_of_gt hinter) hle

/-- Scalars also synchronize directly across a detected union.  Both sets
are compared with the scalar on their common allowed superset `U ∪ V`. -/
theorem scalar_eq_of_detected_union
    (hP : PartitionProp α β d) {U V : Finset (Fin m)}
    (hUdet : Detected α U) (hVdet : Detected α V)
    (hunion : (U ∪ V).card < d) {lamU lamV : F}
    (hU : ∀ σ, partSum β U σ = lamU * partSum α U σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ) :
    lamU = lamV := by
  obtain ⟨lamW, hW⟩ := hP (U ∪ V) hunion
  obtain ⟨σU, hσU⟩ := hUdet
  obtain ⟨σV, hσV⟩ := hVdet
  have hUW : lamU = lamW :=
    lam_eq_of_subset Finset.subset_union_left hU hW σU hσU
  have hVW : lamV = lamW :=
    lam_eq_of_subset Finset.subset_union_right hV hW σV hσV
  exact hUW.trans hVW.symm

end Zpd.PaperM2.PartitionKernel

namespace Zpd.PaperM2.EvenBoundary

open Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F] {q : ℕ}
variable {α β : Equiv.Perm (Fin (2 * q)) → F}

/-- Even-boundary intersection obstruction: if `V` is a detected `q`-set at
depth `q + 2`, any detected `T` carrying a different scalar must satisfy
`|T ∩ V| + 2 ≤ |T|`.  Thus `V` misses at least two labels of `T`. -/
theorem inter_card_add_two_le_of_scalars_ne_even
    (hP : PartitionProp α β (q + 2)) {T V : Finset (Fin (2 * q))}
    (hTdet : Detected α T) (hVdet : Detected α V) {lamT lamV : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hne : lamT ≠ lamV) (hVcard : V.card = q) :
    (T ∩ V).card + 2 ≤ T.card := by
  apply inter_card_add_two_le_of_scalars_ne_of_depth_eq_card_add_two
    hP hTdet hVdet hT hV hne
  rw [hVcard]

/-- Even-boundary overlap synchronization: a middle set `V` containing all
but at most one label of `T` cannot carry a scalar different from `T`. -/
theorem scalar_eq_of_inter_card_lt_even
    (hP : PartitionProp α β (q + 2)) {T V : Finset (Fin (2 * q))}
    (hTdet : Detected α T) (hVdet : Detected α V) {lamT lamV : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hVcard : V.card = q) (hinter : T.card < (T ∩ V).card + 2) :
    lamT = lamV := by
  apply scalar_eq_of_depth_eq_card_add_two_of_inter_card_lt
    hP hTdet hVdet hT hV _ hinter
  rw [hVcard]

end Zpd.PaperM2.EvenBoundary
