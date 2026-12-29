import Research.Zpd.PaperNullstellensatzM2Q6TransportedCertificate

/-!
# A pointwise coefficient obstruction at the q=6 union-seven geometry

P145's `q6_return_or_not_contains_obstruction` is a label-level obstruction.
This module strengthens it to an explicit signed-cube coefficient vector whose
source block sum is exactly one on the same nonreturning transported set.
The target is taken equal to the source, so the example also satisfies
`PartitionProp` at depth eight.  Thus the finite return-or-joint-zero premise
is an additional coefficient condition, not a consequence of `PartitionProp`
and the displayed label geometry.

The example does not include the tripartite configuration's unique-minimal-set
hypotheses.  It is therefore a general-geometry obstruction, not a
counterexample to the tripartite theorem.
-/

open scoped BigOperators

namespace Zpd.PaperM2.Q6PointwiseObstruction

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.Q6TransportedCertificate

universe u
variable {F : Type u} [Field F]

/-- Three disjoint adjacent-position edges.  At the obstruction word they
meet the retained labels `4,5,6,7` in positions `4,5,6,7`, respectively. -/
def pointwiseEdges : List (Edge 12) :=
  [edgeOfIdx (m := 12) 3, edgeOfIdx (m := 12) 5, edgeOfIdx (m := 12) 7]

/-- The explicit signed cube used in the pointwise obstruction. -/
noncomputable def pointwiseSource (F : Type u) [Field F] :
    Equiv.Perm (Fin 12) → F :=
  cubeVec pointwiseEdges q6ObstructionW

/-- The three displayed position edges are pairwise disjoint. -/
theorem disjointEdges_pointwiseEdges : DisjointEdges pointwiseEdges := by
  have h35 : EdgeDisjoint (edgeOfIdx (m := 12) 3) (edgeOfIdx (m := 12) 5) := by
    left
    have h : 3 + 1 < 5 := of_decide_eq_true rfl
    exact h
  have h37 : EdgeDisjoint (edgeOfIdx (m := 12) 3) (edgeOfIdx (m := 12) 7) := by
    left
    have h : 3 + 1 < 7 := of_decide_eq_true rfl
    exact h
  have h57 : EdgeDisjoint (edgeOfIdx (m := 12) 5) (edgeOfIdx (m := 12) 7) := by
    left
    have h : 5 + 1 < 7 := of_decide_eq_true rfl
    exact h
  unfold pointwiseEdges DisjointEdges
  refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩
  · intro f hf
    exact (List.not_mem_nil hf).elim
  · intro f hf
    have hfEq : f = edgeOfIdx (m := 12) 7 := List.mem_singleton.mp hf
    rw [hfEq]
    exact h57
  · intro f hf
    rcases List.mem_cons.mp hf with hf5 | hf7
    · rw [hf5]
      exact h35
    · have hfEq : f = edgeOfIdx (m := 12) 7 := List.mem_singleton.mp hf7
      rw [hfEq]
      exact h37

/-- The retained four-set covers every edge at the obstruction base word. -/
theorem edgeCover_pointwise_obstruction :
    EdgeCover pointwiseEdges q6ObstructionW q6ObstructionU := by
  intro e he
  rcases List.mem_cons.mp he with he3 | heRest
  · subst e
    right
    change q6ObstructionW (4 : Fin 12) ∈ q6ObstructionU
    rw [q6ObstructionW, Equiv.swap_apply_left]
    unfold q6ObstructionU
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr (Or.inl trivial)
  · rcases List.mem_cons.mp heRest with he5 | he7
    · subst e
      left
      change q6ObstructionW (5 : Fin 12) ∈ q6ObstructionU
      rw [q6ObstructionW, Equiv.swap_apply_right]
      unfold q6ObstructionU
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl trivial
    · have heq : e = edgeOfIdx (m := 12) 7 := List.mem_singleton.mp he7
      subst e
      left
      change q6ObstructionW (7 : Fin 12) ∈ q6ObstructionU
      have h74 : (7 : Fin 12) ≠ 4 := of_decide_eq_true rfl
      have h75 : (7 : Fin 12) ≠ 5 := of_decide_eq_true rfl
      rw [q6ObstructionW, Equiv.swap_apply_of_ne_of_ne h74 h75]
      unfold q6ObstructionU
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (Or.inr (Or.inr trivial))

/-- The source block sum is one, over every coefficient field. -/
theorem partSum_pointwiseSource :
    partSum (pointwiseSource F) q6ObstructionU q6ObstructionW = 1 := by
  exact partSum_cubeVec_eq_one_of_edgeCover pointwiseEdges
    disjointEdges_pointwiseEdges q6ObstructionW q6ObstructionU
    edgeCover_pointwise_obstruction

/-- Transport preserves the retained set, so the exact transported source
block sum occurring in the double-coset certificate is also one. -/
theorem partSum_pointwiseSource_transport :
    partSum (pointwiseSource F)
      (q6ObstructionU.image (q6ObstructionW * (1 : Equiv.Perm (Fin 12))⁻¹))
      q6ObstructionW = 1 := by
  have himage : q6ObstructionU.image
      (q6ObstructionW * (1 : Equiv.Perm (Fin 12))⁻¹) = q6ObstructionU :=
    q6_return_or_not_contains_obstruction.2.2.2
  rw [himage]
  exact partSum_pointwiseSource

/-- The right-symmetrized source coefficient at the nonreturning word is one. -/
theorem coeff_pointwiseSource_mul_blockSymmetrizer :
    ((toPermAlgebra (pointwiseSource F)) *
      blockSymmetrizer F q6ObstructionU 1).coeff q6ObstructionW = 1 := by
  rw [coeff_mul_blockSymmetrizer_at_eq_partSum_image]
  exact partSum_pointwiseSource_transport

/-- The source paired with itself is a genuine partition pair at depth eight. -/
theorem partitionProp_pointwiseSource_self :
    PartitionProp (pointwiseSource F) (pointwiseSource F) 8 := by
  exact Zpd.PaperM2.PartitionRelationSpace.partitionTargetSubmodule_self
    (pointwiseSource F)

/-- **Pointwise failure of the finite certificate.**  Even with the source
paired with itself, the union-seven return-or-joint-zero certificate fails at
the identity element of the second block subgroup.  The nonreturning branch
is P145's geometry, and the joint-zero branch contradicts the coefficient
computation above. -/
theorem not_doubleCoset_termCertificate_pointwise_obstruction :
    ¬ (∀ η : blockSubgroup q6ObstructionV 1,
      SameBlock q6ObstructionU 1
          (q6ObstructionW * (η : Equiv.Perm (Fin 12))⁻¹) ∨
        (((toPermAlgebra (pointwiseSource F)) *
            blockSymmetrizer F q6ObstructionU 1).coeff
            (q6ObstructionW * (η : Equiv.Perm (Fin 12))⁻¹) = 0 ∧
          ((toPermAlgebra (pointwiseSource F)) *
            blockSymmetrizer F q6ObstructionU 1).coeff
            (q6ObstructionW * (η : Equiv.Perm (Fin 12))⁻¹) = 0)) := by
  intro hcert
  let η : blockSubgroup q6ObstructionV 1 := ⟨1, Subgroup.one_mem _⟩
  have hone : q6ObstructionW * (η : Equiv.Perm (Fin 12))⁻¹ = q6ObstructionW := by
    dsimp [η]
    group
  have hterm := hcert η
  rw [hone] at hterm
  rcases hterm with hreturn | ⟨hzero, _hzero'⟩
  · exact q6_return_or_not_contains_obstruction.2.2.1 hreturn
  · have honeCoeff := coeff_pointwiseSource_mul_blockSymmetrizer (F := F)
    rw [hzero] at honeCoeff
    exact zero_ne_one honeCoeff

/-- The complete general-geometry obstruction in one statement: a genuine
partition pair at depth eight need not satisfy the finite term certificate.
No tripartite-minimality hypothesis is asserted or used. -/
theorem partitionProp_and_not_doubleCoset_termCertificate_pointwise_obstruction :
    PartitionProp (pointwiseSource F) (pointwiseSource F) 8 ∧
      ¬ (∀ η : blockSubgroup q6ObstructionV 1,
        SameBlock q6ObstructionU 1
            (q6ObstructionW * (η : Equiv.Perm (Fin 12))⁻¹) ∨
          (((toPermAlgebra (pointwiseSource F)) *
              blockSymmetrizer F q6ObstructionU 1).coeff
              (q6ObstructionW * (η : Equiv.Perm (Fin 12))⁻¹) = 0 ∧
            ((toPermAlgebra (pointwiseSource F)) *
              blockSymmetrizer F q6ObstructionU 1).coeff
              (q6ObstructionW * (η : Equiv.Perm (Fin 12))⁻¹) = 0)) := by
  exact ⟨partitionProp_pointwiseSource_self,
    not_doubleCoset_termCertificate_pointwise_obstruction⟩

end Zpd.PaperM2.Q6PointwiseObstruction
