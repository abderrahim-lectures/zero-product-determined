import Research.Zpd.PaperNullstellensatzM2TwoCubeConnectivity
import Research.Zpd.PaperNullstellensatzM2DistinctDepthCubes
import Research.Zpd.PaperNullstellensatzM2EvenBoundaryEquivalence
import Research.Zpd.PaperNullstellensatzM2PartitionPencil

/-!
# From even-boundary middle connectivity to partition proportionality

This module joins two canonical pieces of the staircase development.  Middle
connectivity gives active connectivity at the even boundary, and the source
singleton cover turns active connectivity into one global scalar.  In
particular, the arbitrary two-cube theorem is available directly for
`PartitionProp` and for matrix zero-locus inclusion, rather than only as a
statement about detected middle graphs.

No connectivity result for three or more cubes is asserted here.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.MiddlePartition

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration

universe u

/-- Middle connectivity at an even boundary makes every partition partner a
scalar multiple of the source vector.  The proof uses the canonical
middle-to-active lift and the source singleton-cover theorem; it does not
need a zero-total hypothesis. -/
theorem exists_smul_of_partitionProp_of_middleConnected_even
    {F : Type u} [Field F] {q : ℕ} (hq : 1 ≤ q)
    {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hmid : MiddleConnected α q (q + 1))
    (hP : PartitionProp α β (q + 2)) : ∃ lam : F, β = lam • α := by
  -- Lift middle paths to active paths at maximal source cardinality `q + 1`.
  have hactive : ActiveConnected α (q + 1) :=
    activeConnected_of_middleConnected_even hq hmid
  -- Arithmetic identifies `q + 1` with the canonical source cover size.
  have hmin : min (q + 2 - 1) (2 * q) = q + 1 := by omega
  have hsource : 2 * q < 2 * (q + 2) - 3 := by omega
  have hcover : SingletonCover (2 * q) (q + 1) := by
    rw [← hmin]
    exact singletonCover_source (by omega) (by omega) hsource
  -- The active graph synchronizes all local partition scalars.
  exact exists_smul_of_activeConnected (by omega) hcover hactive hP

/-- The matrix zero-locus form of the preceding pure partition connector.
The staircase pencil supplies `PartitionProp`, after which the same
middle/active/singleton argument gives the corrected conclusion `β = lam • α`. -/
theorem exists_smul_of_zeroLocus_of_middleConnected_even
    {F : Type u} [Field F] {q : ℕ} (hq : 1 ≤ q)
    {α β : Equiv.Perm (Fin (2 * q)) → F}
    (hmid : MiddleConnected α q (q + 1))
    (hZ : ZPm F (2 * q) (q + 2) α ⊆ ZPm F (2 * q) (q + 2) β) :
    ∃ lam : F, β = lam • α := by
  -- Convert matrix evaluations to the canonical staircase block equations.
  have hP : PartitionProp α β (q + 2) :=
    Zpd.PaperM2.StaircasePencil.partitionProp_of_zeroLocus α β hZ
  exact exists_smul_of_partitionProp_of_middleConnected_even hq hmid hP

/-- An arbitrary signed sum of two disjoint-edge cubes has the pure partition
proportionality property.  This is the direct `PartitionProp` version of the
full two-cube middle-connectivity theorem, including all scalar coefficients
and both equal and unequal cube depths. -/
theorem exists_smul_of_partitionProp_of_twoCube
    {F : Type u} [Field F] {q : ℕ} (hq : 1 ≤ q)
    {l₁ l₂ : List (Edge (2 * q))}
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin (2 * q))) (c : F)
    {β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp
      (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) β (q + 2)) :
    ∃ lam : F, β = lam •
      (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) := by
  -- Reuse the canonical arbitrary two-cube middle-connectivity theorem.
  have hmid : MiddleConnected
      (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) q (q + 1) :=
    Zpd.PaperM2.TwoCubeConnectivity.middleConnected_add_smul_cubeVec
      hl₁ hl₂ w₁ w₂ c
  exact exists_smul_of_partitionProp_of_middleConnected_even hq hmid hP

/-- Matrix zero-locus inclusion for an arbitrary two-cube source forces the
corrected scalar conclusion.  No depth-four or mixed-minimal-rank premise is
needed, and no claim is made for a sum of three or more cubes. -/
theorem exists_smul_of_zeroLocus_of_twoCube
    {F : Type u} [Field F] {q : ℕ} (hq : 1 ≤ q)
    {l₁ l₂ : List (Edge (2 * q))}
    (hl₁ : DisjointEdges l₁) (hl₂ : DisjointEdges l₂)
    (w₁ w₂ : Equiv.Perm (Fin (2 * q))) (c : F)
    {β : Equiv.Perm (Fin (2 * q)) → F}
    (hZ : ZPm F (2 * q) (q + 2)
      (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) ⊆
        ZPm F (2 * q) (q + 2) β) :
    ∃ lam : F, β = lam •
      (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) := by
  -- Apply the same connector to the middle-connected two-cube source.
  have hmid : MiddleConnected
      (cubeVec (F := F) l₁ w₁ + c • cubeVec (F := F) l₂ w₂) q (q + 1) :=
    Zpd.PaperM2.TwoCubeConnectivity.middleConnected_add_smul_cubeVec
      hl₁ hl₂ w₁ w₂ c
  exact exists_smul_of_zeroLocus_of_middleConnected_even hq hmid hZ

/-- A finite family of signed cubes whose depths are pairwise distinct has the
pure partition proportionality property at every positive even boundary.  The
distinct-depth theorem supplies middle connectivity; no separate support or
characteristic hypothesis is needed. -/
theorem exists_smul_of_partitionProp_of_distinctDepthCubes
    {F : Type u} [Field F] {q : ℕ} (hq : 1 ≤ q)
    {ι : Type*} (s : Finset ι) (l : ι → List (Edge (2 * q)))
    (w : ι → Equiv.Perm (Fin (2 * q))) (a : ι → F)
    (hl : ∀ i ∈ s, DisjointEdges (l i)) (ha : ∀ i ∈ s, a i ≠ 0)
    (hdepth : ∀ i ∈ s, ∀ k ∈ s, (l i).length = (l k).length → i = k)
    {β : Equiv.Perm (Fin (2 * q)) → F}
    (hP : PartitionProp (Zpd.PaperM2.DistinctDepthCubes.cubeCombination s l w a)
      β (q + 2)) :
    ∃ lam : F, β = lam • Zpd.PaperM2.DistinctDepthCubes.cubeCombination s l w a := by
  -- Use detection union for the unique deepest covered cube to obtain middle connectivity.
  have hmid : MiddleConnected
      (Zpd.PaperM2.DistinctDepthCubes.cubeCombination s l w a) q (q + 1) :=
    Zpd.PaperM2.DistinctDepthCubes.middleConnected_cubeCombination
      s l w a hl ha hdepth
  exact exists_smul_of_partitionProp_of_middleConnected_even hq hmid hP

/-- Matrix zero-locus inclusion for a finite pairwise-distinct-depth cube
family forces scalar proportionality over every field and at every positive
even boundary.  Equal-depth multi-cube cancellation is outside this statement. -/
theorem exists_smul_of_zeroLocus_of_distinctDepthCubes
    {F : Type u} [Field F] {q : ℕ} (hq : 1 ≤ q)
    {ι : Type*} (s : Finset ι) (l : ι → List (Edge (2 * q)))
    (w : ι → Equiv.Perm (Fin (2 * q))) (a : ι → F)
    (hl : ∀ i ∈ s, DisjointEdges (l i)) (ha : ∀ i ∈ s, a i ≠ 0)
    (hdepth : ∀ i ∈ s, ∀ k ∈ s, (l i).length = (l k).length → i = k)
    {β : Equiv.Perm (Fin (2 * q)) → F}
    (hZ : ZPm F (2 * q) (q + 2)
      (Zpd.PaperM2.DistinctDepthCubes.cubeCombination s l w a) ⊆
        ZPm F (2 * q) (q + 2) β) :
    ∃ lam : F, β = lam • Zpd.PaperM2.DistinctDepthCubes.cubeCombination s l w a := by
  -- Reuse the same distinct-depth middle-connectivity theorem in zero-locus form.
  have hmid : MiddleConnected
      (Zpd.PaperM2.DistinctDepthCubes.cubeCombination s l w a) q (q + 1) :=
    Zpd.PaperM2.DistinctDepthCubes.middleConnected_cubeCombination
      s l w a hl ha hdepth
  exact exists_smul_of_zeroLocus_of_middleConnected_even hq hmid hZ

end Zpd.PaperM2.MiddlePartition
