import Research.Zpd.PaperNullstellensatzM2SourcePencil
import Research.Zpd.PaperNullstellensatzM2FieldExtension

/-!
# Direct algebraic reductions for the source theorem

The pure partition lemma descends through field extensions.  Thus a proof of
that statement over infinite fields, for example over algebraic closures,
would prove the cited source theorem over every field, without passing through
middle connectivity.

The second part records the fixed-evaluation version of the two-endpoint
argument.  A single nonzero endpoint coordinate synchronizes the two scalars;
no linear-independence hypothesis on multilinear pencils is needed.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DirectAlgebra

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.FieldExtension

universe u v w

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
variable {m d : ℕ}

/-- A coefficient vector killed by scalar extension was already zero. -/
lemma eq_zero_of_scalarExtend_eq_zero {α : Equiv.Perm (Fin m) → F}
    (h : scalarExtend K α = 0) : α = 0 := by
  funext σ
  apply algebraMap_injective (F := F) (K := K)
  have hσ := congrFun h σ
  change algebraMap F K (α σ) = 0 at hσ
  change algebraMap F K (α σ) = algebraMap F K 0
  rw [map_zero]
  exact hσ

/-- Proportionality after scalar extension descends to the base field. -/
lemma exists_smul_of_scalarExtend {α β : Equiv.Perm (Fin m) → F}
    (h : ∃ lam : K, scalarExtend K β = lam • scalarExtend K α) :
    ∃ lam : F, β = lam • α := by
  obtain ⟨lam, hlam⟩ := h
  by_cases hα : α = 0
  · subst α
    have hβext : scalarExtend K β = 0 := by
      rw [hlam]
      funext σ
      change lam * algebraMap F K ((0 : Equiv.Perm (Fin m) → F) σ) = 0
      rw [Pi.zero_apply, map_zero, mul_zero]
    have hβ : β = 0 := eq_zero_of_scalarExtend_eq_zero hβext
    refine ⟨0, ?_⟩
    rw [hβ, zero_smul]
  · have hnonzero : ∃ σ : Equiv.Perm (Fin m), α σ ≠ 0 := by
      by_contra hn
      apply hα
      funext σ
      by_contra hσ
      exact hn ⟨σ, hσ⟩
    obtain ⟨σ₀, hσ₀⟩ := hnonzero
    have hσ₀map : algebraMap F K (α σ₀) ≠ 0 := by
      intro hzero
      apply hσ₀
      apply algebraMap_injective (F := F) (K := K)
      rw [map_zero]
      exact hzero
    have hstart := congrFun hlam σ₀
    change algebraMap F K (β σ₀) = lam * algebraMap F K (α σ₀) at hstart
    have hlam' : lam = algebraMap F K (β σ₀ / α σ₀) := by
      rw [map_div₀]
      exact (eq_div_iff hσ₀map).mpr hstart.symm
    refine ⟨β σ₀ / α σ₀, ?_⟩
    funext σ
    apply algebraMap_injective (F := F) (K := K)
    have hσ := congrFun hlam σ
    change algebraMap F K (β σ) = lam * algebraMap F K (α σ) at hσ
    change algebraMap F K (β σ) =
      algebraMap F K ((β σ₀ / α σ₀) * α σ)
    rw [map_mul, ← hlam']
    exact hσ

/-- Staircase partition proportionality is preserved by scalar extension. -/
theorem partitionProp_scalarExtend {α β : Equiv.Perm (Fin m) → F}
    (hP : PartitionProp α β d) :
    PartitionProp (scalarExtend K α) (scalarExtend K β) d := by
  intro U hUcard
  obtain ⟨lam, hlam⟩ := hP U hUcard
  refine ⟨algebraMap F K lam, ?_⟩
  intro σ
  rw [partSum_scalarExtend, partSum_scalarExtend, hlam σ, map_mul]

/-- The pure partition lemma descends through every field extension. -/
theorem partitionLemma_of_fieldExtension
    (h : PartitionLemma K d m) : PartitionLemma F d m := by
  intro α β hP
  have hP' : PartitionProp (scalarExtend K α) (scalarExtend K β) d :=
    partitionProp_scalarExtend hP
  exact exists_smul_of_scalarExtend (h (scalarExtend K α) (scalarExtend K β) hP')

/-- It suffices to prove the pure partition lemma over infinite fields. -/
theorem partitionLemma_of_infiniteFields
    (h : ∀ (L : Type u) [Field L] [Infinite L], PartitionLemma L d m) :
    PartitionLemma F d m := by
  exact partitionLemma_of_fieldExtension (h (AlgebraicClosure F))

/-- The pure partition lemma directly implies the corrected source statement. -/
theorem paper_thm_source_of_partitionLemma
    (h : PartitionLemma F d m) : Zpd.PaperM2.paper_thm_source_statement F d m := by
  intro _hd _hsource f g hZ
  exact h f g (Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ)

/-- Infinite-field partition lemmas prove the source theorem over every field. -/
theorem paper_thm_source_of_partitionLemma_infiniteFields
    (h : ∀ (L : Type u) [Field L] [Infinite L], PartitionLemma L d m) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  exact paper_thm_source_of_partitionLemma (partitionLemma_of_infiniteFields h)

/-- The full source theorem follows from the pure partition lemma over
infinite fields, with that lemma required only in the cited source range. -/
theorem paper_thm_source_of_partitionLemma_source_infiniteFields
    (h : ∀ (L : Type u) [Field L] [Infinite L] (d m : ℕ),
      2 ≤ d → m < 2 * d - 3 → PartitionLemma L d m) :
    ∀ (L : Type u) [Field L] (d m : ℕ),
      Zpd.PaperM2.paper_thm_source_statement L d m := by
  intro L _instL d m hd hsource f g hZ
  have hpart : PartitionLemma L d m :=
    partitionLemma_of_infiniteFields (fun M _instM _instInf => h M d m hd hsource)
  exact hpart f g (Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus f g hZ)

/-- An independent multilinear pencil with arbitrarily finitely many scalar
colors has only one color.  This is the finite-color extension of the
canonical two-color pencil synchronization theorem. -/
theorem exists_eq_of_independent_colorPencil
    {ι : Type v} [Fintype ι] {n : ℕ} {M : Fin n → Type w}
    [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    (A : ι → ((∀ i, M i) →ₘₗ[F] F)) (lam : ι → F)
    (hindep : ∀ coeff : ι → F, (∑ i, coeff i • A i) = 0 → ∀ i, coeff i = 0)
    (hZ : ∀ x, (∑ i, A i) x = 0 → (∑ i, lam i • A i) x = 0) :
    ∃ mu : F, ∀ i, lam i = mu := by
  let a : ((∀ i, M i) →ₘₗ[F] F) := ∑ i, A i
  let b : ((∀ i, M i) →ₘₗ[F] F) := ∑ i, lam i • A i
  have hZ' : ∀ x, a x = 0 → b x = 0 := by
    intro x hx
    exact hZ x hx
  obtain ⟨mu, hmu⟩ := Zpd.PaperM2.MultilinearZeroLocus.multilinearMap_exists_smul_of_zeroLocus
    a b hZ'
  have hcoeff : (∑ i, (lam i - mu) • A i) = 0 := by
    calc
      (∑ i, (lam i - mu) • A i) =
          (∑ i, lam i • A i) - mu • (∑ i, A i) := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _hi
        exact sub_smul (R := F) (M := ((∀ i, M i) →ₘₗ[F] F)) (lam i) mu (A i)
      _ = 0 := sub_eq_zero.mpr hmu
  refine ⟨mu, ?_⟩
  intro i
  have hi := hindep (fun j => lam j - mu) hcoeff i
  exact sub_eq_zero.mp hi

/-- A fixed two-endpoint evaluation synchronizes its two pointwise scalars.
All non-endpoint terms vanish after multiplication by their source
coefficient.  Only the second endpoint coordinate has to be nonzero. -/
theorem scalar_eq_of_fixed_twoEndpoint_evaluation
    {ι : Type v} [Fintype ι] (α β lam E : ι → F) {σ τ : ι}
    (hστ : σ ≠ τ) (hτ : α τ ≠ 0) (hEτ : E τ ≠ 0)
    (hβ : ∀ η, β η = lam η * α η)
    (hExtra : ∀ η, η ≠ σ → η ≠ τ → α η * E η = 0)
    (hsumα : ∑ η, α η * E η = 0)
    (hsumβ : ∑ η, β η * E η = 0) : lam σ = lam τ := by
  have hExtraβ : ∀ η, η ≠ σ → η ≠ τ → β η * E η = 0 := by
    intro η hησ hητ
    rw [hβ η, mul_assoc, hExtra η hησ hητ, mul_zero]
  have hsum_two (γ : ι → F)
      (hγ : ∀ η, η ≠ σ → η ≠ τ → γ η * E η = 0) :
      (∑ η, γ η * E η) = γ σ * E σ + γ τ * E τ := by
    have hsub : ({σ, τ} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_subset hsub (fun η _hηuniv hηpair => by
      have hησ : η ≠ σ := by
        intro h
        subst η
        exact hηpair (Finset.mem_insert_self σ {τ})
      have hητ : η ≠ τ := by
        intro h
        subst η
        exact hηpair (Finset.mem_insert_of_mem (Finset.mem_singleton_self τ))
      exact hγ η hησ hητ)
    rw [Finset.sum_pair hστ] at hsum
    exact hsum.symm
  have hαtwo := hsum_two α hExtra
  have hβtwo := hsum_two β hExtraβ
  rw [hαtwo] at hsumα
  rw [hβtwo, hβ σ, hβ τ] at hsumβ
  have hβσ : lam σ * α σ * E σ = lam σ * (α σ * E σ) := by
    ring
  have hβτ : lam τ * α τ * E τ = lam τ * (α τ * E τ) := by
    ring
  rw [hβσ, hβτ] at hsumβ
  have hcancel : (lam τ - lam σ) * (α τ * E τ) = 0 := by
    linear_combination hsumβ - lam σ * hsumα
  have hsecond : α τ * E τ ≠ 0 := mul_ne_zero hτ hEτ
  have hdiff : lam τ - lam σ = 0 := (mul_eq_zero.mp hcancel).resolve_right hsecond
  exact (sub_eq_zero.mp hdiff).symm

/-- Fixed-evaluation form of the minimal-pair exclusion.  Every additional
nonzero evaluation word lies in the strict lens and is therefore outside the
support.  The second endpoint has a nonzero evaluation coordinate. -/
theorem false_of_minimal_scalar_pair_of_fixed_twoEndpoint_evaluation
    {ι : Type v} [Fintype ι] (α β lam E : ι → F) (dist : ι → ι → ℕ)
    {ℓ : ℕ} {σ τ : ι}
    (hσ : α σ ≠ 0) (hτ : α τ ≠ 0) (hst : lam σ ≠ lam τ)
    (hmin : ∀ π₁ π₂ : ι, α π₁ ≠ 0 → α π₂ ≠ 0 → lam π₁ ≠ lam π₂ →
      ℓ ≤ dist π₁ π₂)
    (hβ : ∀ η, β η = lam η * α η)
    (hExtra : ∀ η : ι, η ≠ σ → η ≠ τ → E η ≠ 0 →
      dist η σ < ℓ ∧ dist η τ < ℓ)
    (hEτ : E τ ≠ 0)
    (hsumα : ∑ η, α η * E η = 0)
    (hsumβ : ∑ η, β η * E η = 0) : False := by
  have hστ : σ ≠ τ := by
    intro h
    apply hst
    rw [h]
  have hExtraZero : ∀ η, η ≠ σ → η ≠ τ → α η * E η = 0 := by
    intro η hησ hητ
    by_cases hE : E η = 0
    · rw [hE, mul_zero]
    · have hlens := hExtra η hησ hητ hE
      have hαη : α η = 0 :=
        Zpd.PaperM2.TranspositionSync.eq_zero_of_minimal_scalar_pair_of_dist_lt_of_dist_lt
          α lam dist hmin hσ hτ hst hlens.1 hlens.2
      rw [hαη, zero_mul]
  exact hst (scalar_eq_of_fixed_twoEndpoint_evaluation α β lam E hστ hτ hEτ
    hβ hExtraZero hsumα hsumβ)

end Zpd.PaperM2.DirectAlgebra
