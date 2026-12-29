import Research.Zpd.PaperNullstellensatzM2GenericNondegenerate
import Research.Zpd.PaperNullstellensatzM2DetectedUnion
import Research.Zpd.PaperNullstellensatzM2ResidualRelationCertificate

/-!
# Connectivity and residual relations for nondegenerate partition pairs

A nondegenerate partition pair has the same detected sets on both sides.  This
file transports the three connectivity predicates used by the partition
reductions across that symmetry: detected-union connectivity, active
connectivity, and middle connectivity.  The proofs transport every step of a
path, not merely its endpoints.

We also record the exact local relation on a residual-detected block.  Both
the original local scalar and its shift are nonzero, and the source and
residual block sums are invertible scalar multiples of one another.  This is
deliberately restricted to residual-detected blocks: a global reverse
`PartitionProp` for the residual would be false on a block where the residual
vanishes but the source is detected.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.NondegenerateConnectivity

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GenericNondegenerate

universe u

variable {F : Type u} [Field F]
variable {m d : ℕ}
variable {α β : Equiv.Perm (Fin m) → F}

/-- Nondegeneracy identifies detected-union connectivity on the two sides.
Every union step is transported using detection at its two allowed endpoints;
the cardinality of the union is unchanged. -/
theorem detectedUnionConnected_iff_of_nondegeneratePartitionPair
    (h : NondegeneratePartitionPair α β d) :
    DetectedUnionConnected β d ↔ DetectedUnionConnected α d := by
  have transport : ∀ {γ δ : Equiv.Perm (Fin m) → F},
      NondegeneratePartitionPair γ δ d →
      DetectedUnionConnected δ d → DetectedUnionConnected γ d := by
    intro γ δ hpair hconn U V hU hV hUdet hVdet
    have hpath : Relation.ReflTransGen (UnionStep δ d) U V :=
      hconn U V hU hV
        ((detected_iff_of_nondegeneratePartitionPair hpair hU).mpr hUdet)
        ((detected_iff_of_nondegeneratePartitionPair hpair hV).mpr hVdet)
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head A B hAB hBV ih =>
        rcases hAB with ⟨hAcard, hBcard, hAdet, hBdet, hunion⟩
        have hstep : UnionStep γ d A B :=
          ⟨hAcard, hBcard,
            (detected_iff_of_nondegeneratePartitionPair hpair hAcard).mp hAdet,
            (detected_iff_of_nondegeneratePartitionPair hpair hBcard).mp hBdet,
            hunion⟩
        exact (Relation.ReflTransGen.single hstep).trans
          (ih hBcard
            ((detected_iff_of_nondegeneratePartitionPair hpair hBcard).mp hBdet))
  constructor
  · exact transport h
  · exact transport (nondegeneratePartitionPair_symm h)

/-- Nondegeneracy identifies active connectivity at an allowed level `u < d`.
In addition to the endpoints, the proof transports detection of the
intersection in every active step. -/
theorem activeConnected_iff_of_nondegeneratePartitionPair
    (h : NondegeneratePartitionPair α β d) {u : ℕ} (hu : u < d) :
    ActiveConnected β u ↔ ActiveConnected α u := by
  have transport : ∀ {γ δ : Equiv.Perm (Fin m) → F},
      NondegeneratePartitionPair γ δ d →
      ActiveConnected δ u → ActiveConnected γ u := by
    intro γ δ hpair hconn W V hWcard hVcard hWdet hVdet
    have hWallowed : W.card < d := by
      rw [hWcard]
      exact hu
    have hVallowed : V.card < d := by
      rw [hVcard]
      exact hu
    have hpath : Relation.ReflTransGen (ActiveStep δ u) W V :=
      hconn W V hWcard hVcard
        ((detected_iff_of_nondegeneratePartitionPair hpair hWallowed).mpr hWdet)
        ((detected_iff_of_nondegeneratePartitionPair hpair hVallowed).mpr hVdet)
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head A B hAB hBV ih =>
        have hAallowed : A.card < d := by
          rw [hAB.card_source]
          exact hu
        have hBallowed : B.card < d := by
          rw [hAB.card_target]
          exact hu
        have hinterAllowed : (A ∩ B).card < d := by
          apply lt_of_le_of_lt
            (Finset.card_le_card (Finset.inter_subset_left : A ∩ B ⊆ A))
          exact hAallowed
        have hstep : ActiveStep γ u A B :=
          { card_source := hAB.card_source
            card_target := hAB.card_target
            detected_source :=
              (detected_iff_of_nondegeneratePartitionPair hpair hAallowed).mp
                hAB.detected_source
            detected_target :=
              (detected_iff_of_nondegeneratePartitionPair hpair hBallowed).mp
                hAB.detected_target
            detected_inter :=
              (detected_iff_of_nondegeneratePartitionPair hpair hinterAllowed).mp
                hAB.detected_inter }
        exact (Relation.ReflTransGen.single hstep).trans
          (ih hAB.card_target
            ((detected_iff_of_nondegeneratePartitionPair hpair hBallowed).mp
              hAB.detected_target)
            hBallowed)
  constructor
  · exact transport h
  · exact transport (nondegeneratePartitionPair_symm h)

/-- Target-side active connectivity also proves global proportionality for a
nondegenerate pair.  The singleton isolating cover is unchanged; only the
active path and its detected intersection steps need to be transported. -/
theorem exists_smul_of_targetActiveConnected_of_nondegenerate
    (h : NondegeneratePartitionPair α β d) {u : ℕ} (hu : u < d)
    (hcover : SingletonCover m u) (hconn : ActiveConnected β u) :
    ∃ lam : F, β = lam • α := by
  have hconnα : ActiveConnected α u :=
    (activeConnected_iff_of_nondegeneratePartitionPair h hu).mp hconn
  exact exists_smul_of_activeConnected hu hcover hconnα h.1

/-- Nondegeneracy identifies middle connectivity when the middle level `q` is
allowed.  A middle step only uses detection at its two `q`-element endpoints,
so no additional bound on the union level `u` is needed. -/
theorem middleConnected_iff_of_nondegeneratePartitionPair
    (h : NondegeneratePartitionPair α β d) {q u : ℕ} (hq : q < d) :
    MiddleConnected β q u ↔ MiddleConnected α q u := by
  have transport : ∀ {γ δ : Equiv.Perm (Fin m) → F},
      NondegeneratePartitionPair γ δ d →
      MiddleConnected δ q u → MiddleConnected γ q u := by
    intro γ δ hpair hconn T V hTcard hVcard hTdet hVdet
    have hTallowed : T.card < d := by
      rw [hTcard]
      exact hq
    have hVallowed : V.card < d := by
      rw [hVcard]
      exact hq
    have hpath : Relation.ReflTransGen (MiddleStep δ q u) T V :=
      hconn T V hTcard hVcard
        ((detected_iff_of_nondegeneratePartitionPair hpair hTallowed).mpr hTdet)
        ((detected_iff_of_nondegeneratePartitionPair hpair hVallowed).mpr hVdet)
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head A B hAB hBV ih =>
        rcases hAB with ⟨hAcard, hBcard, hAdet, hBdet, hunion⟩
        have hAallowed : A.card < d := by
          rw [hAcard]
          exact hq
        have hBallowed : B.card < d := by
          rw [hBcard]
          exact hq
        have hstep : MiddleStep γ q u A B :=
          ⟨hAcard, hBcard,
            (detected_iff_of_nondegeneratePartitionPair hpair hAallowed).mp hAdet,
            (detected_iff_of_nondegeneratePartitionPair hpair hBallowed).mp hBdet,
            hunion⟩
        exact (Relation.ReflTransGen.single hstep).trans
          (ih hBcard
            ((detected_iff_of_nondegeneratePartitionPair hpair hBallowed).mp hBdet)
            hBallowed)
  constructor
  · exact transport h
  · exact transport (nondegeneratePartitionPair_symm h)

/-- Target-side detected-union connectivity proves the same global
proportionality as source-side connectivity for a nondegenerate pair.  This is
a genuine second orientation for the existing union-connectivity reduction. -/
theorem exists_smul_of_targetDetectedUnionConnected_of_nondegenerate
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (h : NondegeneratePartitionPair α β d)
    (hconn : DetectedUnionConnected β d) :
    ∃ lam : F, β = lam • α := by
  have hconnα : DetectedUnionConnected α d :=
    (detectedUnionConnected_iff_of_nondegeneratePartitionPair h).mp hconn
  exact exists_smul_of_unionConnected_source hd hm hsource h.1 hconnα

/-- On a residual-detected allowed block, nondegeneracy supplies nonzero
scalars in both directions.  If `β` has local scalar `mu`, then `mu ≠ 0`,
`mu - lam ≠ 0`, the residual has local scalar `mu - lam`, and the source is
the residual multiplied by `(mu - lam)⁻¹`. -/
theorem residual_block_scalars_of_nondegeneratePartitionPair
    (h : NondegeneratePartitionPair α β d) {U : Finset (Fin m)}
    (hU : U.card < d) {lam : F}
    (hdet : Detected (residual α β lam) U) :
    ∃ mu : F, mu ≠ 0 ∧ mu - lam ≠ 0 ∧
      (∀ σ : Equiv.Perm (Fin m),
        partSum (residual α β lam) U σ =
          (mu - lam) * partSum α U σ) ∧
      (∀ σ : Equiv.Perm (Fin m),
        partSum α U σ =
          (mu - lam)⁻¹ * partSum (residual α β lam) U σ) := by
  have hdetα : Detected α U :=
    detected_alpha_of_detected_residual h.1 hU hdet
  obtain ⟨mu, hmu_ne, hmu⟩ := h.2 U hU hdetα
  have hmu_lam : mu ≠ lam :=
    (detected_residual_iff_scalar_ne hdetα hmu).mp hdet
  have hshift_ne : mu - lam ≠ 0 := sub_ne_zero.mpr hmu_lam
  have hformula : ∀ σ : Equiv.Perm (Fin m),
      partSum (residual α β lam) U σ =
        (mu - lam) * partSum α U σ := by
    intro σ
    rw [partSum_residual, hmu σ, ← sub_mul]
  refine ⟨mu, hmu_ne, hshift_ne, hformula, ?_⟩
  intro σ
  rw [hformula σ, ← mul_assoc, inv_mul_cancel₀ hshift_ne, one_mul]

end Zpd.PaperM2.NondegenerateConnectivity
