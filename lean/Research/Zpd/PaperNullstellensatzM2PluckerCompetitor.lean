import Research.Zpd.PaperNullstellensatzM2TargetFourCoefficientSeparator
import Research.Zpd.PaperNullstellensatzM2BlockScalar

/-!
# Plücker competitors for staircase coefficient minors

The oriented two-by-two coefficient minor is a decomposable alternating form.
Its sum over a rectangle of two staircase blocks is exactly the staircase
minor.  Consequently `PartitionProp` forces every such rectangle sum to
vanish.  A nonzero minor in two distinct blocks therefore has a competitor in
the same rectangle, without assuming that either block is a singleton.
The ordinary four-term Plücker identity then supplies a cross-minor between
the original and competing pairs.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PluckerCompetitor

open Zpd.PaperM2.PartitionKernel

universe u
variable {F : Type u} [Field F] {m d : ℕ}
variable {α β : Equiv.Perm (Fin m) → F}

/-- The oriented coefficient minor of two words. -/
def coeffMinor (α β : Equiv.Perm (Fin m) → F)
    (σ τ : Equiv.Perm (Fin m)) : F :=
  α σ * β τ - α τ * β σ

@[simp] lemma coeffMinor_self (σ : Equiv.Perm (Fin m)) :
    coeffMinor α β σ σ = 0 := by
  unfold coeffMinor
  exact sub_self _

lemma coeffMinor_swap (σ τ : Equiv.Perm (Fin m)) :
    coeffMinor α β τ σ = -coeffMinor α β σ τ := by
  unfold coeffMinor
  ring

/-- The four-term Plücker identity for a decomposable alternating form. -/
lemma coeffMinor_plucker (σ τ ρ η : Equiv.Perm (Fin m)) :
    coeffMinor α β σ τ * coeffMinor α β ρ η -
      coeffMinor α β σ ρ * coeffMinor α β τ η +
      coeffMinor α β σ η * coeffMinor α β τ ρ = 0 := by
  unfold coeffMinor
  ring

/-- The coefficient minor is the corresponding minor of residuals at every
scalar. -/
lemma coeffMinor_eq_residual (lam : F) (σ τ : Equiv.Perm (Fin m)) :
    coeffMinor α β σ τ =
      α σ * PartitionKernel.residual α β lam τ - α τ * PartitionKernel.residual α β lam σ := by
  unfold coeffMinor PartitionKernel.residual
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma coeffMinor_eq_mul_residual_of_residual_left (lam : F)
    {σ τ : Equiv.Perm (Fin m)} (hσ : PartitionKernel.residual α β lam σ = 0) :
    coeffMinor α β σ τ = α σ * PartitionKernel.residual α β lam τ := by
  rw [coeffMinor_eq_residual, hσ, mul_zero, sub_zero]

/-- Summing the coefficient minor over a two-block rectangle gives the
corresponding staircase-partition minor. -/
lemma sum_coeffMinor_blocks (U : Finset (Fin m)) (σ τ : Equiv.Perm (Fin m)) :
    (∑ ρ ∈ Finset.univ.filter (fun ρ => SameBlock U σ ρ),
      ∑ η ∈ Finset.univ.filter (fun η => SameBlock U τ η),
        coeffMinor α β ρ η) =
      partSum α U σ * partSum β U τ - partSum α U τ * partSum β U σ := by
  simp only [coeffMinor, partSum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]

lemma sum_coeffMinor_blocks_eq_zero (hP : PartitionProp α β d)
    {U : Finset (Fin m)} (hU : U.card < d) (σ τ : Equiv.Perm (Fin m)) :
    (∑ ρ ∈ Finset.univ.filter (fun ρ => SameBlock U σ ρ),
      ∑ η ∈ Finset.univ.filter (fun η => SameBlock U τ η),
        coeffMinor α β ρ η) = 0 := by
  rw [sum_coeffMinor_blocks]
  exact Zpd.PaperM2.RepresentationMarginals.partSum_minor_eq_zero_of_partitionProp
    hP hU σ τ

/-- **Block-rectangle minor competitor.**  A nonzero coefficient minor in
two distinct `U`-blocks has another nonzero minor with exactly the same two
block keys.  No isolation or cube-expansion hypothesis is needed. -/
theorem exists_competitor_minor_of_not_sameBlock
    (hP : PartitionProp α β d) {U : Finset (Fin m)} (hU : U.card < d)
    {σ τ : Equiv.Perm (Fin m)} (hστ : ¬ SameBlock U σ τ)
    (hminor : coeffMinor α β σ τ ≠ 0) :
    ∃ ρ η : Equiv.Perm (Fin m),
      SameBlock U σ ρ ∧ SameBlock U τ η ∧ (ρ ≠ σ ∨ η ≠ τ) ∧
      (ρ ≠ τ ∨ η ≠ σ) ∧ coeffMinor α β ρ η ≠ 0 := by
  have hzero := sum_coeffMinor_blocks_eq_zero hP hU σ τ
  by_contra hno
  push Not at hno
  have hno' : ∀ ρ η, SameBlock U σ ρ → SameBlock U τ η →
      (ρ ≠ σ ∨ η ≠ τ) → coeffMinor α β ρ η = 0 := by
    intro ρ η hρ hη hne
    apply hno ρ η hρ hη hne
    by_contra hreverse
    push Not at hreverse
    obtain ⟨rfl, rfl⟩ := hreverse
    exact hστ hρ
  have hsingle :
      (∑ ρ ∈ Finset.univ.filter (fun ρ => SameBlock U σ ρ),
        ∑ η ∈ Finset.univ.filter (fun η => SameBlock U τ η),
          coeffMinor α β ρ η) = coeffMinor α β σ τ := by
    calc
      (∑ ρ ∈ Finset.univ.filter (fun ρ => SameBlock U σ ρ),
          ∑ η ∈ Finset.univ.filter (fun η => SameBlock U τ η),
            coeffMinor α β ρ η) =
          ∑ η ∈ Finset.univ.filter (fun η => SameBlock U τ η),
            coeffMinor α β σ η := by
        refine Finset.sum_eq_single σ ?_ ?_
        · intro ρ hρ hρne
          apply Finset.sum_eq_zero
          intro η hη
          have hρblock := (Finset.mem_filter.mp hρ).2
          have hηblock := (Finset.mem_filter.mp hη).2
          exact hno' ρ η hρblock hηblock (Or.inl hρne)
        · intro hσmem
          exact (hσmem (Finset.mem_filter.mpr
            ⟨Finset.mem_univ σ, sameBlock_refl U σ⟩)).elim
      _ = coeffMinor α β σ τ := by
        refine Finset.sum_eq_single τ ?_ ?_
        · intro η hη hηne
          have hηblock := (Finset.mem_filter.mp hη).2
          exact hno' σ η (sameBlock_refl U σ) hηblock (Or.inr hηne)
        · intro hτmem
          exact (hτmem (Finset.mem_filter.mpr
            ⟨Finset.mem_univ τ, sameBlock_refl U τ⟩)).elim
  rw [hsingle] at hzero
  exact hminor hzero

/-- Any two nonzero coefficient minors have a nonzero cross-minor joining
one endpoint of the first pair to one endpoint of the second. -/
theorem exists_cross_minor_of_plucker {σ τ ρ η : Equiv.Perm (Fin m)}
    (hστ : coeffMinor α β σ τ ≠ 0) (hρη : coeffMinor α β ρ η ≠ 0) :
    coeffMinor α β σ ρ ≠ 0 ∨ coeffMinor α β σ η ≠ 0 ∨
      coeffMinor α β τ ρ ≠ 0 ∨ coeffMinor α β τ η ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨hσρ, hση, hτρ, hτη⟩ := hno
  have hp := coeffMinor_plucker (α := α) (β := β) σ τ ρ η
  rw [hσρ, hση, hτρ, hτη, zero_mul, sub_zero, add_zero] at hp
  exact (mul_ne_zero hστ hρη) hp

/-- Combined block-competitor and Plücker-cross form. -/
theorem exists_competitor_and_cross_minor_of_not_sameBlock
    (hP : PartitionProp α β d) {U : Finset (Fin m)} (hU : U.card < d)
    {σ τ : Equiv.Perm (Fin m)} (hστ : ¬ SameBlock U σ τ)
    (hminor : coeffMinor α β σ τ ≠ 0) :
    ∃ ρ η : Equiv.Perm (Fin m),
      SameBlock U σ ρ ∧ SameBlock U τ η ∧ (ρ ≠ σ ∨ η ≠ τ) ∧
      (ρ ≠ τ ∨ η ≠ σ) ∧ coeffMinor α β ρ η ≠ 0 ∧
      (coeffMinor α β σ ρ ≠ 0 ∨ coeffMinor α β σ η ≠ 0 ∨
        coeffMinor α β τ ρ ≠ 0 ∨ coeffMinor α β τ η ≠ 0) := by
  obtain ⟨ρ, η, hρ, hη, hne, hreverse, hcomp⟩ :=
    exists_competitor_minor_of_not_sameBlock hP hU hστ hminor
  exact ⟨ρ, η, hρ, hη, hne, hreverse, hcomp,
    exists_cross_minor_of_plucker hminor hcomp⟩

/-- If the left residual vanishes, a nonzero right residual and a nonzero
source coefficient produce the nonzero minor needed by the competitor
theorem. -/
lemma coeffMinor_ne_zero_of_residual_left
    {lam : F} {σ τ : Equiv.Perm (Fin m)}
    (hσzero : PartitionKernel.residual α β lam σ = 0) (hασ : α σ ≠ 0)
    (hτ : PartitionKernel.residual α β lam τ ≠ 0) : coeffMinor α β σ τ ≠ 0 := by
  rw [coeffMinor_eq_mul_residual_of_residual_left lam hσzero]
  exact mul_ne_zero hασ hτ

/-- **Target-four Plücker competitor.**  At a detected allowed set `C`,
a low-run source word and a residual-support word have different run costs,
hence different `C`-blocks.  They therefore have a nontrivial minor competitor
in the same two blocks, as well as a Plücker cross-minor.  Both competitor run
costs are unchanged. -/
theorem exists_targetFour_plucker_competitor
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {C : Finset (Fin 10)} {lam : F}
    (hCdet : Detected α C) (hCcard : C.card < 7)
    (hC : ∀ ρ, partSum β C ρ = lam * partSum α C ρ)
    {σ τ : Equiv.Perm (Fin 10)} (hασ : α σ ≠ 0)
    (hσrun : runCoverBound σ C < 7)
    (hτ : PartitionKernel.residual α β lam τ ≠ 0) :
    ∃ ρ η : Equiv.Perm (Fin 10),
      SameBlock C σ ρ ∧ SameBlock C τ η ∧ (ρ ≠ σ ∨ η ≠ τ) ∧
      (ρ ≠ τ ∨ η ≠ σ) ∧ coeffMinor α β ρ η ≠ 0 ∧
      runCoverBound ρ C = runCoverBound σ C ∧
      runCoverBound η C = runCoverBound τ C ∧
      (coeffMinor α β σ ρ ≠ 0 ∨ coeffMinor α β σ η ≠ 0 ∨
        coeffMinor α β τ ρ ≠ 0 ∨ coeffMinor α β τ η ≠ 0) := by
  have hσzero : PartitionKernel.residual α β lam σ = 0 :=
    Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
      hP hCdet hC hσrun
  have hτge : 7 ≤ runCoverBound τ C :=
    Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hCdet hC hτ
  have hblock : ¬ SameBlock C σ τ := by
    intro hsame
    have heq := Zpd.PaperM2.PartitionKernel.runCoverBound_congr_of_sameBlock hsame
    have hlt : runCoverBound τ C < 7 := by rwa [← heq]
    exact (not_lt_of_ge hτge) hlt
  have hminor : coeffMinor α β σ τ ≠ 0 :=
    coeffMinor_ne_zero_of_residual_left hσzero hασ hτ
  obtain ⟨ρ, η, hρ, hη, hne, hreverse, hcomp, hcross⟩ :=
    exists_competitor_and_cross_minor_of_not_sameBlock hP hCcard hblock hminor
  have hρrun : runCoverBound ρ C = runCoverBound σ C :=
    (Zpd.PaperM2.PartitionKernel.runCoverBound_congr_of_sameBlock hρ).symm
  have hηrun : runCoverBound η C = runCoverBound τ C :=
    (Zpd.PaperM2.PartitionKernel.runCoverBound_congr_of_sameBlock hη).symm
  exact ⟨ρ, η, hρ, hη, hne, hreverse, hcomp, hρrun, hηrun, hcross⟩

/-- Card-four form with the exact low/high run pattern and zero odd-gap
count on the residual-side competitor. -/
theorem exists_targetFour_plucker_competitor_card_four
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {C : Finset (Fin 10)} {lam : F}
    (hCdet : Detected α C) (hCcard : C.card = 4)
    (hC : ∀ ρ, partSum β C ρ = lam * partSum α C ρ)
    {σ τ : Equiv.Perm (Fin 10)} (hασ : α σ ≠ 0)
    (hσrun : runCoverBound σ C < 7)
    (hτ : PartitionKernel.residual α β lam τ ≠ 0) :
    ∃ ρ η : Equiv.Perm (Fin 10),
      SameBlock C σ ρ ∧ SameBlock C τ η ∧ (ρ ≠ σ ∨ η ≠ τ) ∧
      (ρ ≠ τ ∨ η ≠ σ) ∧ coeffMinor α β ρ η ≠ 0 ∧
      runCoverBound ρ C < 7 ∧ runCoverBound η C = 7 ∧
      oddGapCount C η = 0 ∧
      (coeffMinor α β σ ρ ≠ 0 ∨ coeffMinor α β σ η ≠ 0 ∨
        coeffMinor α β τ ρ ≠ 0 ∨ coeffMinor α β τ η ≠ 0) := by
  have hCallowed : C.card < 7 := by
    rw [hCcard]
    exact of_decide_eq_true rfl
  obtain ⟨ρ, η, hρ, hη, hne, hreverse, hcomp, hρrun, hηrun, hcross⟩ :=
    exists_targetFour_plucker_competitor hP hCdet hCallowed hC hασ hσrun hτ
  obtain ⟨hτseven, hτodd⟩ :=
    Zpd.PaperM2.SynchronizedCommonWord.runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
      (q := 5) hP hCdet hCcard hC hτ
  have hρlow : runCoverBound ρ C < 7 := by rwa [hρrun]
  have hηseven : runCoverBound η C = 7 := hηrun.trans hτseven
  have hid := Zpd.PaperM2.RunGap.two_mul_runCoverBound_add_oddGapCount η C
  rw [hηseven, hCcard] at hid
  change 14 + oddGapCount C η = 14 at hid
  have hηodd : oddGapCount C η = 0 :=
    Nat.add_left_cancel (hid.trans (Nat.add_zero 14).symm)
  exact ⟨ρ, η, hρ, hη, hne, hreverse, hcomp, hρlow, hηseven, hηodd, hcross⟩

/-- If the source is nonzero, vanishing of every oriented coefficient minor
is exactly global proportionality. -/
theorem exists_smul_of_coeffMinor_eq_zero
    {α β : Equiv.Perm (Fin m) → F} (hα : α ≠ 0)
    (hminor : ∀ σ τ, coeffMinor α β σ τ = 0) :
    ∃ lam : F, β = lam • α := by
  have hex : ∃ σ, α σ ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hα
    funext σ
    exact hno σ
  obtain ⟨σ, hασ⟩ := hex
  refine ⟨β σ * (α σ)⁻¹, ?_⟩
  funext τ
  have hm := hminor σ τ
  have hprod : α σ * β τ = α τ * β σ := sub_eq_zero.mp hm
  change β τ = (β σ * (α σ)⁻¹) * α τ
  calc
    β τ = (α σ)⁻¹ * (α σ * β τ) := by
      rw [← mul_assoc, inv_mul_cancel₀ hασ, one_mul]
    _ = (α σ)⁻¹ * (α τ * β σ) := by rw [hprod]
    _ = (β σ * (α σ)⁻¹) * α τ := by ring

lemma coeffMinor_eq_zero_of_exists_smul {lam : F} (h : β = lam • α)
    (σ τ : Equiv.Perm (Fin m)) : coeffMinor α β σ τ = 0 := by
  subst β
  unfold coeffMinor
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Block competitors preserve both run-cover costs. -/
theorem competitor_runCover_eq
    {U T : Finset (Fin m)} {σ τ ρ η : Equiv.Perm (Fin m)}
    (hρ : SameBlock U σ ρ) (hη : SameBlock U τ η)
    (hUT : U = T) :
    runCoverBound ρ T = runCoverBound σ T ∧
      runCoverBound η T = runCoverBound τ T := by
  subst U
  rw [Zpd.PaperM2.PartitionKernel.runCoverBound_congr_of_sameBlock hρ,
    Zpd.PaperM2.PartitionKernel.runCoverBound_congr_of_sameBlock hη]
  exact ⟨rfl, rfl⟩

end Zpd.PaperM2.PluckerCompetitor
