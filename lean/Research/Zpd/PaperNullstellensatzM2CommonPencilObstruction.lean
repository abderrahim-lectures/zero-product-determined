import Research.Zpd.PaperNullstellensatzM2TotalSumReduction

/-!
# A one-parameter obstruction to common nonzero-total perturbations

If two zero-total vectors are shifted by the *same* nonzero-total vector, the
shifted totals are equal.  Consequently the canonical nonzero-total theorem,
when applicable to the shifted pair, forces its scalar to be one.  Thus this
kind of common perturbation cannot simplify the genuinely independent case:
it yields equality of the original vectors immediately.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.CommonPencilObstruction

open Zpd.PaperM2.PartitionKernel

variable {F : Type*} [Field F] {m d : ℕ}

/-- The total coefficient sum commutes with addition of a scalar multiple. -/
lemma total_add_smul (α η : Equiv.Perm (Fin m) → F) (t : F) :
    (∑ σ : Equiv.Perm (Fin m), (α + t • η) σ) =
      (∑ σ : Equiv.Perm (Fin m), α σ) + t * ∑ σ : Equiv.Perm (Fin m), η σ := by
  -- Expand pointwise addition and scalar multiplication, then sum separately.
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- A common shift preserves equality of the two total coefficient sums. -/
lemma shifted_totals_eq_of_totals_eq {α β η : Equiv.Perm (Fin m) → F}
    (h : (∑ σ : Equiv.Perm (Fin m), β σ) =
      ∑ σ : Equiv.Perm (Fin m), α σ) (t : F) :
    (∑ σ : Equiv.Perm (Fin m), (β + t • η) σ) =
      ∑ σ : Equiv.Perm (Fin m), (α + t • η) σ := by
  -- Expand both shifted totals and use the unshifted equality.
  rw [total_add_smul, total_add_smul, h]

/-- If the original total is zero, a nonzero common shift has nonzero total
exactly when both the shift parameter and the perturbation total are nonzero. -/
lemma shifted_total_ne_zero {α η : Equiv.Perm (Fin m) → F} {t : F}
    (hα : (∑ σ : Equiv.Perm (Fin m), α σ) = 0)
    (ht : t ≠ 0) (hη : (∑ σ : Equiv.Perm (Fin m), η σ) ≠ 0) :
    (∑ σ : Equiv.Perm (Fin m), (α + t • η) σ) ≠ 0 := by
  -- The shifted total is just the nonzero product `t * Σ η`.
  rw [total_add_smul, hα, zero_add]
  exact mul_ne_zero ht hη

/-- **Common-perturbation obstruction.**  Suppose two vectors have zero total
and satisfy `PartitionProp`.  If one nonzero common nonzero-total shift still
satisfies `PartitionProp` in the source range, then the two original vectors
are already equal.  In particular, this perturbation cannot reduce a genuinely
independent pair to the known nonzero-total case. -/
theorem eq_of_zero_total_of_partitionProp_add_smul
    {α β η : Equiv.Perm (Fin m) → F} {t : F}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3)
    (hα : (∑ σ : Equiv.Perm (Fin m), α σ) = 0)
    (hP : PartitionProp α β d)
    (hshift : PartitionProp (α + t • η) (β + t • η) d)
    (ht : t ≠ 0) (hη : (∑ σ : Equiv.Perm (Fin m), η σ) ≠ 0) : β = α := by
  -- The empty staircase block makes the second original total vanish too.
  have hd0 : 0 < d := by omega
  obtain ⟨lam0, htot0⟩ := Zpd.PaperM2.StaircasePencil.totalSum_eq_of_partitionProp
    α β hd0 hP
  have hβ : (∑ σ : Equiv.Perm (Fin m), β σ) = 0 := by
    rw [hα, mul_zero] at htot0
    exact htot0
  -- Apply the canonical nonzero-total proportionality theorem to the shift.
  have htotal : (∑ σ : Equiv.Perm (Fin m), (α + t • η) σ) ≠ 0 :=
    shifted_total_ne_zero hα ht hη
  obtain ⟨mu, hmu⟩ :=
    Zpd.PaperM2.StaircasePencil.exists_smul_of_partitionProp_of_sum_f_ne_zero
      (α + t • η) (β + t • η) hd hm hsource hshift htotal
  -- Compare total sums in the resulting proportionality equation.
  have hsums := congrArg (fun γ : Equiv.Perm (Fin m) → F =>
    ∑ σ : Equiv.Perm (Fin m), γ σ) hmu
  have hshiftEq : (∑ σ : Equiv.Perm (Fin m), (β + t • η) σ) =
      ∑ σ : Equiv.Perm (Fin m), (α + t • η) σ :=
    shifted_totals_eq_of_totals_eq (hβ.trans hα.symm) t
  rw [hshiftEq] at hsums
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsums
  rw [total_add_smul, hα, zero_add] at hsums
  have hnonzero : t * (∑ σ : Equiv.Perm (Fin m), η σ) ≠ 0 := mul_ne_zero ht hη
  have hone : mu = 1 := by
    apply mul_right_cancel₀ hnonzero
    -- The summed proportionality is `mu * (t * Σ η) = 1 * (t * Σ η)`.
    rw [one_mul]
    exact hsums.symm
  -- Cancel the common shift after simplifying the scalar to one.
  rw [hone, one_smul] at hmu
  exact add_right_cancel hmu

end Zpd.PaperM2.CommonPencilObstruction
