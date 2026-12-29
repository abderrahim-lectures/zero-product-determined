import Research.Zpd.F2UniversalCoreCompletion
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Quotient coordinates and arbitrary multilinear coefficient data

The three quotient classes `qbar` form a basis in characteristic two.  We make
this explicit and use Mathlib's multilinear basis to realize every assignment
of scalars on the 81 basis tuples by a multilinear form.  No finite form or
zero-set computation occurs in this module.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 200000
set_option maxRecDepth 10000

namespace Zpd.FzpdM2.F2CoreTransport

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FzpdM2.CoreNotEnough
open Zpd.FzpdM2.F2UniversalCore

local notation "F2" => ZMod 2

/-- The three quotient coordinates, bundled as one linear map on matrices. -/
noncomputable def qcoordLinear : M2 F2 →ₗ[F2] (Fin 3 → F2) :=
  LinearMap.pi (qcoord F2)

/-- All three coordinates vanish on the identity in characteristic two. -/
lemma qcoordLinear_one : qcoordLinear (1 : M2 F2) = 0 := by
  funext r
  fin_cases r
  · change (1 : F2) + 1 = 0
    exact CharTwo.add_self_eq_zero 1
  · rfl
  · rfl

/-- Quotient coordinates descend to `M₂/F₂I`. -/
noncomputable def qcoordQuot : Vquot F2 →ₗ[F2] (Fin 3 → F2) :=
  Submodule.liftQSpanSingleton (1 : M2 F2) qcoordLinear qcoordLinear_one

/-- Descending coordinates agrees with their definition on a matrix lift. -/
@[simp] lemma qcoordQuot_qmap (X : M2 F2) :
    qcoordQuot (qmap F2 X) = qcoordLinear X := by
  rfl

/-- The coordinate map sends the three quotient classes to standard basis vectors. -/
lemma qcoordQuot_qbar (r : Fin 3) :
    qcoordQuot (qbar F2 r) = Pi.single r 1 := by
  funext s
  fin_cases r <;> fin_cases s <;> rfl

/-- The three quotient classes are linearly independent. -/
lemma qbar_linearIndependent : LinearIndependent F2 (qbar F2) := by
  apply LinearIndependent.of_comp qcoordQuot
  have heq : (qcoordQuot ∘ qbar F2) = (Pi.basisFun F2 (Fin 3) : Fin 3 → (Fin 3 → F2)) := by
    funext r
    change qcoordQuot (qbar F2 r) = (Pi.basisFun F2 (Fin 3)) r
    rw [qcoordQuot_qbar, Pi.basisFun_apply]
  rw [heq]
  exact (Pi.basisFun F2 (Fin 3)).linearIndependent

/-- Every quotient element lies in the span of the three quotient classes. -/
lemma qbar_span : ⊤ ≤ Submodule.span F2 (Set.range (qbar F2)) := by
  intro v _hv
  obtain ⟨X, rfl⟩ := Submodule.mkQ_surjective
    (p := Submodule.span F2 {(1 : M2 F2)}) v
  change qmap F2 X ∈ Submodule.span F2 (Set.range (qbar F2))
  rw [qmap_eq_sum_qbar]
  apply Submodule.sum_mem
  intro r _hr
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨r, rfl⟩

/-- The canonical three-element basis of the binary matrix quotient. -/
noncomputable def qbarBasis : Module.Basis (Fin 3) F2 (Vquot F2) :=
  Module.Basis.mk qbar_linearIndependent qbar_span

/-- The bundled basis has the intended vectors. -/
@[simp] lemma qbarBasis_apply (r : Fin 3) : qbarBasis r = qbar F2 r := by
  exact Module.Basis.mk_apply qbar_linearIndependent qbar_span r

/-- Coordinate index type for the fourfold tensor basis. -/
abbrev TensorIdx := Fin 4 → Fin 3

/-- Coordinate vector type for the fourfold tensor basis. -/
abbrev TensorCoords := TensorIdx → F2

/-- The multilinear basis indexed by a tensor tuple and a scalar basis index. -/
noncomputable def tensorMultilinearBasis :=
  Basis.multilinearMap (fun _ : Fin 4 => qbarBasis)
    (Module.Basis.singleton Unit F2)

/-- Any prescribed scalar data on the 81 quotient basis tuples is realized by
a multilinear form. -/
theorem exists_multilinear_eq_on_qbar (c : TensorCoords) :
    ∃ ψ : MultilinearMap (RingHom.id F2) (fun _ : Fin 4 => Vquot F2) F2,
      ∀ τ : TensorIdx, ψ (fun s => qbar F2 (τ s)) = c τ := by
  classical
  let B := tensorMultilinearBasis
  let ψ : MultilinearMap (RingHom.id F2) (fun _ : Fin 4 => Vquot F2) F2 :=
    B.equivFun.symm (fun x => c x.1)
  refine ⟨ψ, fun τ => ?_⟩
  have hv : (fun s => qbar F2 (τ s)) = (fun s => qbarBasis (τ s)) := by
    funext s
    exact (qbarBasis_apply (τ s)).symm
  have hψ : ψ = ∑ x, c x.1 • B x := by
    exact Module.Basis.equivFun_symm_apply B (fun x => c x.1)
  rw [hv, hψ]
  simp only [sum_apply, smul_apply, B, tensorMultilinearBasis,
    Basis.multilinearMap_apply_apply, Module.Basis.repr_self,
    Module.Basis.singleton_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_eq_single (τ, ())]
  · simpa only [Finsupp.single_eq_same, Finset.prod_const_one, mul_one]
  · intro x _hx hxτ
    have hne : x.1 ≠ τ := by
      intro heq
      apply hxτ
      apply Prod.ext heq
      exact Subsingleton.elim _ _
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
    have hzero : (∏ s, (fun₀ | τ s => (1 : F2)) (x.1 s)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ s)
      rw [Finsupp.single_apply]
      simpa only [hs, ite_false]
    rw [hzero, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ (τ, ())))

end Zpd.FzpdM2.F2CoreTransport
