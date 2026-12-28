import Research.Zpd.PaperNullstellensatzM2ConstructiveSeparator
import Research.Zpd.PaperNullstellensatzM2CubeTermCoherence

/-!
# Depth-four support cubes and a two-cube separator

This module does not assume that a depth-four expansion exposes the full
support of one of its cubes. It records the weaker, always available fact
that every nonzero coefficient has some supporting cube. It also rewrites
the constructive top-cube separator as a separator for a signed combination
of two depth-four cubes. No target-minimal-four exclusion is asserted.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.DepthFourMultiCube

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GlobalCubeSign

universe u
variable {F : Type u} [Field F]

/-- A nonzero term in a finite signed-cube evaluation has a nonzero summand. -/
lemma exists_cubeTerm_apply_ne_zero_of_evalList_apply_ne_zero {m t : ℕ}
    (Cs : List (CubeTerm F m t)) (σ : Equiv.Perm (Fin m))
    (h : evalList Cs σ ≠ 0) :
    ∃ C ∈ Cs, C.coeff * cubeVec (F := F) C.edges C.base σ ≠ 0 := by
  induction Cs with
  | nil =>
      rw [evalList_nil] at h
      exact (h (Pi.zero_apply σ)).elim
  | cons C Cs ih =>
      rw [evalList_cons] at h
      by_cases hC : C.coeff * cubeVec (F := F) C.edges C.base σ = 0
      · have htail : evalList Cs σ ≠ 0 := by
          intro hzero
          apply h
          change (C.coeff • cubeVec (F := F) C.edges C.base) σ +
            evalList Cs σ = 0
          rw [Pi.smul_apply, smul_eq_mul, hC, hzero, add_zero]
        obtain ⟨D, hDmem, hD⟩ := ih htail
        exact ⟨D, List.mem_cons_of_mem C hDmem, hD⟩
      · exact ⟨C, List.mem_cons_self, hC⟩

/-- Every nonzero coefficient of a low-margin vector has an explicit cube of
exactly the low-margin depth supporting that word. This is weaker than full
cube-support containment and remains valid after arbitrary cancellations. -/
theorem exists_cubeVec_support_of_lowMarginKernel_apply_ne_zero {m t : ℕ}
    (ht : 1 ≤ t) {α : Equiv.Perm (Fin m) → F} (hK : LowMarginKernel α t)
    {σ : Equiv.Perm (Fin m)} (hσ : α σ ≠ 0) :
    ∃ (l : List (Edge m)) (w : Equiv.Perm (Fin m)),
      l.length = t ∧ DisjointEdges l ∧ cubeVec (F := F) l w σ ≠ 0 := by
  obtain ⟨Cs, hCs⟩ := exists_evalList_of_mem_cubeSpan
    (lowMarginKernel_le_cubeSpan (F := F) ht hK)
  have hlist : evalList Cs σ ≠ 0 := by
    rwa [← hCs]
  obtain ⟨C, _hCmem, hC⟩ :=
    exists_cubeTerm_apply_ne_zero_of_evalList_apply_ne_zero Cs σ hlist
  have hcube : cubeVec (F := F) C.edges C.base σ ≠ 0 := by
    intro hzero
    exact hC (by rw [hzero, mul_zero])
  exact ⟨C.edges, C.base, C.length_eq, C.disjoint, hcube⟩

/-- The last four edges of the standard five-slot cube. -/
def depthFourTail : List (Edge 10) :=
  List.ofFn (fun i : Fin 4 => topEdge i.succ)

/-- The standard five-slot cube splits after its first edge. -/
lemma topEdgeList_five_eq_head_depthFourTail :
    topEdgeList 5 = topEdge 0 :: depthFourTail := by
  unfold topEdgeList depthFourTail
  rw [List.ofFn_succ]

/-- The tail has depth four. -/
lemma depthFourTail_length : depthFourTail.length = 4 := by
  unfold depthFourTail
  exact of_decide_eq_true rfl

/-- The tail is a disjoint-edge matching. -/
lemma depthFourTail_disjoint : DisjointEdges depthFourTail := by
  have h : DisjointEdges (topEdge (q := 5) 0 :: depthFourTail) := by
    rw [← topEdgeList_five_eq_head_depthFourTail]
    exact disjointEdges_topEdgeList 5
  exact disjointEdges_tail h

/-- Pointwise, the standard top cube is a signed sum of two depth-four cubes. -/
lemma topCube_eq_depthFourCombination (w σ : Equiv.Perm (Fin 10)) :
    topCube (F := F) (q := 5) w σ = cubeVec (F := F) depthFourTail w σ -
      cubeVec (F := F) depthFourTail (w * edgePerm (topEdge (q := 5) 0)) σ := by
  change cubeVec (F := F) (topEdgeList 5) w σ = _
  rw [topEdgeList_five_eq_head_depthFourTail, cubeVec_cons]

/-- A two-depth-four-cube combination with a common allowed isolating cover.
This is the constructive P137 separator transported through the preceding
exact cube identity, not a new full-cube-support claim. -/
theorem exists_common_isolating_cover_depthFourCombination
    (w τ : Equiv.Perm (Fin 10)) :
    ∃ (σ : Equiv.Perm (Fin 10)) (U : Finset (Fin 10)),
      cubeVec (F := F) depthFourTail w σ -
          cubeVec (F := F) depthFourTail (w * edgePerm (topEdge (q := 5) 0)) σ ≠ 0 ∧
        U.card < 7 ∧ Isolates U σ ∧ Isolates U τ := by
  obtain ⟨σ, U, hσ, hU, hσisol, hτisol⟩ :=
    Zpd.PaperM2.UniformTarget.exists_common_isolating_cover (F := F) w τ
  refine ⟨σ, U, ?_, hU, hσisol, hτisol⟩
  rw [← topCube_eq_depthFourCombination]
  exact hσ

end Zpd.PaperM2.DepthFourMultiCube
