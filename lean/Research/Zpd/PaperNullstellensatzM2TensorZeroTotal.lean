import Research.Zpd.PaperNullstellensatzM2OperatorZeroTotal
import Research.Zpd.PaperNullstellensatzM2SourceIntegration
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Tensor-kernel form of the zero-total evaluation upgrade

A multilinear evaluation map has a canonical linearization on the tensor
power. We prove that preservation of every finite formal evaluation relation
is equivalent to inclusion of the kernels of these two linearizations. The
formal-combination space maps onto the tensor power by tensoring each tuple.

Applied to `PmEvaluationRelation`, this gives an exact finite-dimensional
linear-algebraic formulation. At the first open even boundary `(7,10)`, the
resulting zero-total upgrade for arbitrary `PartitionProp` pairs is equivalent
to `ZeroFourFiveScalarSync`. No pointwise-to-relation implication is assumed.
-/

open scoped BigOperators TensorProduct
open Classical

namespace Zpd.PaperM2.TensorEvaluation

open Zpd.PaperM2.OperatorFactorization
open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.StaircasePencil

universe u v w y z

variable {F : Type u} [Field F]
variable {ι : Type v} {M : ι → Type w}
variable [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
variable {Y : Type y} {Z : Type z}
variable [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

/-- Tensor the tuples occurring in a formal finite linear combination. -/
noncomputable def tupleTensor :
    ((∀ i, M i) →₀ F) →ₗ[F] (⨂[F] i, M i) :=
  Finsupp.linearCombination F (fun x => PiTensorProduct.tprod F x)

/-- Linearizing a multilinear map commutes with tensoring a formal
combination of tuples. -/
lemma lift_tupleTensor (a : (∀ i, M i) →ₘₗ[F] Y)
    (r : (∀ i, M i) →₀ F) :
    PiTensorProduct.lift a (tupleTensor r) =
      Finsupp.linearCombination F a r := by
  change ((PiTensorProduct.lift a).comp tupleTensor) r =
    Finsupp.linearCombination F a r
  congr 1
  apply Finsupp.lhom_ext
  intro x c
  simp only [LinearMap.comp_apply, tupleTensor,
    Finsupp.linearCombination_single, map_smul, PiTensorProduct.lift.tprod]

/-- Every tensor is represented by a formal finite combination of tuples. -/
lemma tupleTensor_range : LinearMap.range (tupleTensor (F := F) (M := M)) = ⊤ := by
  apply top_unique
  rw [← PiTensorProduct.span_tprod_eq_top]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  refine ⟨Finsupp.single x 1, ?_⟩
  simp only [tupleTensor, Finsupp.linearCombination_single, one_smul]

/-- Finite-relation preservation for multilinear maps is exactly kernel
inclusion of their tensor-power linearizations. -/
theorem evaluationRelation_iff_tensor_ker
    (a : (∀ i, M i) →ₘₗ[F] Y) (b : (∀ i, M i) →ₘₗ[F] Z) :
    EvaluationRelation (F := F) a b ↔
      LinearMap.ker (PiTensorProduct.lift a) ≤
        LinearMap.ker (PiTensorProduct.lift b) := by
  constructor
  · intro h t ht
    obtain ⟨r, rfl⟩ := LinearMap.mem_range.mp
      (tupleTensor_range (F := F) (M := M) ▸ Submodule.mem_top :
        t ∈ LinearMap.range (tupleTensor (F := F) (M := M)))
    rw [LinearMap.mem_ker] at ht ⊢
    rw [lift_tupleTensor] at ht ⊢
    exact h r ht
  · intro h r hr
    have ht : tupleTensor (F := F) (M := M) r ∈
        LinearMap.ker (PiTensorProduct.lift a) := by
      rw [LinearMap.mem_ker, lift_tupleTensor]
      exact hr
    have hb := h ht
    rw [LinearMap.mem_ker, lift_tupleTensor] at hb
    exact hb

/-- Kernel inclusion can be checked on a basis of the source kernel. -/
theorem tensor_ker_le_iff_basis {κ : Type*}
    (a : (∀ i, M i) →ₘₗ[F] Y) (b : (∀ i, M i) →ₘₗ[F] Z)
    (B : Module.Basis κ F (LinearMap.ker (PiTensorProduct.lift a))) :
    LinearMap.ker (PiTensorProduct.lift a) ≤
        LinearMap.ker (PiTensorProduct.lift b) ↔
      ∀ k, PiTensorProduct.lift b (B k : ⨂[F] i, M i) = 0 := by
  constructor
  · intro h k
    exact h (B k).property
  · intro h t ht
    let ta : LinearMap.ker (PiTensorProduct.lift a) := ⟨t, ht⟩
    have hzero : (PiTensorProduct.lift b).comp
        (LinearMap.ker (PiTensorProduct.lift a)).subtype = 0 := by
      apply B.ext
      intro k
      simp only [LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.zero_apply]
      exact h k
    have hz := LinearMap.congr_fun hzero ta
    exact hz

/-- Tensor-power linearization of multilinear matrix-polynomial evaluation. -/
noncomputable def pmTensorEval {m d : ℕ} (f : Equiv.Perm (Fin m) → F) :
    (⨂[F] _ : Fin m, Matrix (Fin d) (Fin d) F) →ₗ[F]
      Matrix (Fin d) (Fin d) F :=
  PiTensorProduct.lift (evalMapPm (F := F) (d := d) f)

/-- The tensor domain is finite-dimensional for matrix evaluation. -/
lemma pmTensor_finiteDimensional {m d : ℕ} :
    FiniteDimensional F (⨂[F] _ : Fin m, Matrix (Fin d) (Fin d) F) := by
  infer_instance

/-- Evaluation of the tensor linearization on a pure tuple is ordinary matrix
polynomial evaluation. -/
lemma pmTensorEval_tprod {m d : ℕ} (f : Equiv.Perm (Fin m) → F)
    (x : Fin m → Matrix (Fin d) (Fin d) F) :
    pmTensorEval (d := d) f (PiTensorProduct.tprod F x) =
      Zpd.PaperM2.evalPm F m d f x := by
  rw [pmTensorEval, PiTensorProduct.lift.tprod, evalMapPm_apply]

/-- `PmEvaluationRelation` is exactly inclusion of the finite-dimensional
tensor-evaluation kernels. -/
theorem pmEvaluationRelation_iff_tensor_ker {m d : ℕ}
    (f g : Equiv.Perm (Fin m) → F) :
    PmEvaluationRelation (d := d) f g ↔
      LinearMap.ker (pmTensorEval (d := d) f) ≤
        LinearMap.ker (pmTensorEval (d := d) g) := by
  have hf : Zpd.PaperM2.evalPm F m d f = evalMapPm (F := F) (d := d) f := by
    funext x
    exact (evalMapPm_apply f x).symm
  have hg : Zpd.PaperM2.evalPm F m d g = evalMapPm (F := F) (d := d) g := by
    funext x
    exact (evalMapPm_apply g x).symm
  unfold PmEvaluationRelation
  rw [hf, hg]
  exact evaluationRelation_iff_tensor_ker
    (evalMapPm (F := F) (d := d) f) (evalMapPm (F := F) (d := d) g)

/-- Every basis of a tensor-evaluation kernel has finite index type. -/
lemma pmTensor_basisIndex_finite {m d : ℕ} {κ : Type*}
    (f : Equiv.Perm (Fin m) → F)
    (B : Module.Basis κ F (LinearMap.ker (pmTensorEval (d := d) f))) :
    Finite κ := by
  exact Module.Finite.finite_basis B

/-- The zero-total tensor-kernel upgrade from ordinary matrix zero-locus
inclusion. -/
def ZeroTotalSourceTensorUpgrade (F : Type u) [Field F] (d m : ℕ) : Prop :=
  ∀ f g : Equiv.Perm (Fin m) → F,
    Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g →
      (∑ σ, f σ) = 0 →
        LinearMap.ker (pmTensorEval (d := d) f) ≤
          LinearMap.ker (pmTensorEval (d := d) g)

/-- The corrected source theorem is exactly its zero-total tensor-kernel
upgrade. -/
theorem paper_thm_source_statement_iff_zeroTotalSourceTensorUpgrade {d m : ℕ}
    (hd : 2 ≤ d) (hsource : m < 2 * d - 3) :
    Zpd.PaperM2.paper_thm_source_statement F d m ↔
      ZeroTotalSourceTensorUpgrade F d m := by
  constructor
  · intro h
    have hup := (paper_thm_source_statement_iff_zeroTotalPmEvaluationUpgrade
      hd hsource).mp h
    unfold ZeroTotalSourceTensorUpgrade
    intro f g hZ hf
    exact (pmEvaluationRelation_iff_tensor_ker f g).mp (hup f g hZ hf)
  · intro h
    apply (paper_thm_source_statement_iff_zeroTotalPmEvaluationUpgrade
      hd hsource).mpr
    intro f g hZ hf
    apply (pmEvaluationRelation_iff_tensor_ker f g).mpr
    exact h f g hZ hf

/-- The zero-total tensor-kernel upgrade for arbitrary staircase partition
pairs. -/
def ZeroTotalPartitionTensorUpgrade (F : Type u) [Field F] (d m : ℕ) : Prop :=
  ∀ f g : Equiv.Perm (Fin m) → F,
    PartitionProp f g d → (∑ σ, f σ) = 0 →
      LinearMap.ker (pmTensorEval (d := d) f) ≤
        LinearMap.ker (pmTensorEval (d := d) g)

/-- In the source range, the pure partition lemma is exactly its zero-total
tensor-kernel upgrade. The nonzero-total branch needs no tensor hypothesis. -/
theorem partitionLemma_iff_zeroTotalPartitionTensorUpgrade {d m : ℕ}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hsource : m < 2 * d - 3) :
    PartitionLemma F d m ↔ ZeroTotalPartitionTensorUpgrade F d m := by
  constructor
  · intro h
    unfold ZeroTotalPartitionTensorUpgrade
    intro f g hP _hf
    obtain ⟨lam, hlam⟩ := h f g hP
    exact (pmEvaluationRelation_iff_tensor_ker f g).mp
      (pmEvaluationRelation_of_smul lam hlam)
  · intro h
    unfold ZeroTotalPartitionTensorUpgrade at h
    intro f g hP
    by_cases hf : (∑ σ : Equiv.Perm (Fin m), f σ) = 0
    · have hrel : PmEvaluationRelation (d := d) f g :=
        (pmEvaluationRelation_iff_tensor_ker f g).mpr (h f g hP hf)
      exact exists_smul_of_pmEvaluationRelation hd hsource hrel
    · exact exists_smul_of_partitionProp_of_sum_f_ne_zero
        f g hd hm hsource hP hf

/-- At `(7,10)`, the full pure partition lemma and its depth-four special case
are equivalent. -/
theorem partitionLemma_seven_ten_iff_depthFour :
    PartitionLemma F 7 10 ↔
      Zpd.PaperM2.DepthFourReduction.DepthFourPartitionProperty F 5 := by
  constructor
  · intro h α β hP _hK
    exact h α β hP
  · exact Zpd.PaperM2.DepthFourReduction.partitionLemma_evenBoundary_of_depthFour

/-- **First open case in tensor-kernel form.** The normalized
zero-four/nonzero-five synchronization property is equivalent to preservation
of all tensor-kernel relations for zero-total staircase partition pairs at
`(7,10)`. -/
theorem zeroFourFiveScalarSync_iff_zeroTotalPartitionTensorUpgrade :
    Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveScalarSync F ↔
      ZeroTotalPartitionTensorUpgrade F 7 10 := by
  rw [← Zpd.PaperM2.ProperZeroSplit.depthFourPartitionProperty_five_iff_zeroFourFiveScalarSync,
    ← partitionLemma_seven_ten_iff_depthFour]
  exact partitionLemma_iff_zeroTotalPartitionTensorUpgrade
    (by omega) (by omega) (by omega)

/-- The first-open-case tensor-kernel upgrade is strong enough for the
canonical degree/dimension integration: it proves the corrected source
statement in every degree at most ten. -/
theorem paper_thm_source_statement_of_zeroTotalPartitionTensorUpgrade_of_le_ten
    (h : ZeroTotalPartitionTensorUpgrade F 7 10) {d m : ℕ} (hm : m ≤ 10) :
    Zpd.PaperM2.paper_thm_source_statement F d m := by
  apply Zpd.PaperM2.SourceIntegration.paper_thm_source_statement_of_zeroFourFiveScalarSync_of_le_ten
    _ hm
  exact zeroFourFiveScalarSync_iff_zeroTotalPartitionTensorUpgrade.mpr h

end Zpd.PaperM2.TensorEvaluation
