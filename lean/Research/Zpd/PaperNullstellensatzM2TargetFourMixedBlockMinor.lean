import Research.Zpd.PaperNullstellensatzM2TargetFourCubeBlockRelation

/-!
# Mixed-block Plücker relations and cube-pair minors at `(7,10)`

The same-block rectangle sum used by the earlier Plücker competitor vanishes.
For two different label sets, however, the rectangle sum is the determinant of
four staircase block sums.  If the two sets carry different local scalars and
both source block sums are nonzero, this determinant is nonzero as well.

We also expand a coefficient minor of two signed-cube expansions as the sum of
all coefficient-weighted minors of pairs of unsigned cubes.  Consequently a
nonzero mixed-block minor selects actual source and target cubes whose own
minor is nonzero.  This is a matching-level relation which retains every term;
it is independent of the erased-block relation `L * F = -coeffMinor`.

The normalized theorem applies these facts to the zero-scalar four-set `A`
and the nonzero-scalar target-minimal four-set `C`.  It does not prove
`TargetMinimalFourExclusion`: no run-descent or global scalar synchronization
is inferred from the selected cube pair.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TargetFourMixedBlockMinor

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.PluckerCompetitor

universe u
variable {F : Type u} [Field F]

/-- The coefficient minor is additive in its source argument. -/
lemma coeffMinor_add_source {m : ℕ}
    (α₁ α₂ β : Equiv.Perm (Fin m) → F) (σ τ : Equiv.Perm (Fin m)) :
    coeffMinor (α₁ + α₂) β σ τ =
      coeffMinor α₁ β σ τ + coeffMinor α₂ β σ τ := by
  unfold coeffMinor
  simp only [Pi.add_apply]
  ring

/-- Scalar multiplication pulls out of the source argument of a minor. -/
lemma coeffMinor_smul_source {m : ℕ} (a : F)
    (α β : Equiv.Perm (Fin m) → F) (σ τ : Equiv.Perm (Fin m)) :
    coeffMinor (a • α) β σ τ = a * coeffMinor α β σ τ := by
  unfold coeffMinor
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The coefficient minor is additive in its target argument. -/
lemma coeffMinor_add_target {m : ℕ}
    (α β₁ β₂ : Equiv.Perm (Fin m) → F) (σ τ : Equiv.Perm (Fin m)) :
    coeffMinor α (β₁ + β₂) σ τ =
      coeffMinor α β₁ σ τ + coeffMinor α β₂ σ τ := by
  unfold coeffMinor
  simp only [Pi.add_apply]
  ring

/-- Scalar multiplication pulls out of the target argument of a minor. -/
lemma coeffMinor_smul_target {m : ℕ} (a : F)
    (α β : Equiv.Perm (Fin m) → F) (σ τ : Equiv.Perm (Fin m)) :
    coeffMinor α (a • β) σ τ = a * coeffMinor α β σ τ := by
  unfold coeffMinor
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- All coefficient-weighted two-word minors between two finite cube
expansions.  The nested list sums retain duplicate cubes and every sign. -/
noncomputable def cubePairMinorSum {m t : ℕ}
    (Cs Ds : List (CubeTerm F m t)) (σ τ : Equiv.Perm (Fin m)) : F :=
  (Cs.map (fun C => (Ds.map (fun D =>
    C.coeff * (D.coeff *
      coeffMinor (cubeVec (F := F) C.edges C.base)
        (cubeVec (F := F) D.edges D.base) σ τ))).sum)).sum

/-- Expand the target expansion in a coefficient minor, one signed cube at a
time. -/
lemma coeffMinor_evalList_target {m t : ℕ}
    (γ : Equiv.Perm (Fin m) → F) (Ds : List (CubeTerm F m t))
    (σ τ : Equiv.Perm (Fin m)) :
    coeffMinor γ (evalList Ds) σ τ =
      (Ds.map (fun D => D.coeff *
        coeffMinor γ (cubeVec (F := F) D.edges D.base) σ τ)).sum := by
  induction Ds with
  | nil =>
      rw [evalList_nil, List.map_nil, List.sum_nil]
      unfold coeffMinor
      change γ σ * 0 - γ τ * 0 = 0
      rw [mul_zero, mul_zero, sub_self]
  | cons D Ds ih =>
      rw [evalList_cons, List.map_cons, List.sum_cons, coeffMinor_add_target]
      change coeffMinor γ (D.coeff • cubeVec (F := F) D.edges D.base) σ τ +
        coeffMinor γ (evalList Ds) σ τ = _
      rw [coeffMinor_smul_target, ih]

/-- **Cube-pair expansion of a coefficient minor.**  No cancellation or
support-disjointness assumption is needed for this algebraic identity. -/
theorem coeffMinor_evalList_eq_cubePairMinorSum {m t : ℕ}
    (Cs Ds : List (CubeTerm F m t)) (σ τ : Equiv.Perm (Fin m)) :
    coeffMinor (evalList Cs) (evalList Ds) σ τ =
      cubePairMinorSum Cs Ds σ τ := by
  induction Cs with
  | nil =>
      rw [evalList_nil]
      unfold cubePairMinorSum
      rw [List.map_nil, List.sum_nil]
      unfold coeffMinor
      change 0 * evalList Ds τ - 0 * evalList Ds σ = 0
      rw [zero_mul, zero_mul, sub_self]
  | cons C Cs ih =>
      rw [evalList_cons, coeffMinor_add_source]
      change coeffMinor (C.coeff • cubeVec (F := F) C.edges C.base)
        (evalList Ds) σ τ + coeffMinor (evalList Cs) (evalList Ds) σ τ = _
      rw [coeffMinor_smul_source, ih]
      unfold cubePairMinorSum
      rw [List.map_cons, List.sum_cons, coeffMinor_evalList_target,
        ← List.sum_map_mul_left]

/-- A nonzero minor of two expansions selects an actual pair of constituent
cubes with nonzero coefficient-weighted minor.  This is the cancellation-aware
term-selection step. -/
theorem exists_cubePair_minor_of_evalList_coeffMinor_ne_zero {m t : ℕ}
    (Cs Ds : List (CubeTerm F m t)) {σ τ : Equiv.Perm (Fin m)}
    (hminor : coeffMinor (evalList Cs) (evalList Ds) σ τ ≠ 0) :
    ∃ C ∈ Cs, ∃ D ∈ Ds,
      C.coeff ≠ 0 ∧ D.coeff ≠ 0 ∧
      coeffMinor (cubeVec (F := F) C.edges C.base)
        (cubeVec (F := F) D.edges D.base) σ τ ≠ 0 ∧
      C.coeff * (D.coeff *
        coeffMinor (cubeVec (F := F) C.edges C.base)
          (cubeVec (F := F) D.edges D.base) σ τ) ≠ 0 := by
  have hsum : cubePairMinorSum Cs Ds σ τ ≠ 0 := by
    rwa [← coeffMinor_evalList_eq_cubePairMinorSum]
  obtain ⟨s, hsMem, hs⟩ := List.exists_mem_ne_zero_of_sum_ne_zero hsum
  obtain ⟨C, hCmem, rfl⟩ := List.mem_map.mp hsMem
  obtain ⟨x, hxMem, hx⟩ := List.exists_mem_ne_zero_of_sum_ne_zero hs
  obtain ⟨D, hDmem, rfl⟩ := List.mem_map.mp hxMem
  have hCcoeff : C.coeff ≠ 0 := by
    intro hzero
    apply hx
    rw [hzero, zero_mul]
  have hDcoeff : D.coeff ≠ 0 := by
    intro hzero
    apply hx
    rw [hzero, zero_mul, mul_zero]
  have hcubeMinor :
      coeffMinor (cubeVec (F := F) C.edges C.base)
        (cubeVec (F := F) D.edges D.base) σ τ ≠ 0 := by
    intro hzero
    apply hx
    rw [hzero, mul_zero, mul_zero]
  exact ⟨C, hCmem, D, hDmem, hCcoeff, hDcoeff, hcubeMinor, hx⟩

/-- Sum a coefficient minor over the rectangle determined by two possibly
different staircase label sets.  The result is the mixed staircase minor. -/
theorem sum_coeffMinor_twoBlocks {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F}
    (U V : Finset (Fin m)) (σ τ : Equiv.Perm (Fin m)) :
    (∑ ρ ∈ Finset.univ.filter (fun ρ => SameBlock U σ ρ),
      ∑ η ∈ Finset.univ.filter (fun η => SameBlock V τ η),
        coeffMinor α β ρ η) =
      partSum α U σ * partSum β V τ -
        partSum α V τ * partSum β U σ := by
  unfold coeffMinor
  have hinner (ρ : Equiv.Perm (Fin m)) :
      (∑ η ∈ Finset.univ.filter (fun η => SameBlock V τ η),
        (α ρ * β η - α η * β ρ)) =
        α ρ * (∑ η ∈ Finset.univ.filter (fun η => SameBlock V τ η), β η) -
          (∑ η ∈ Finset.univ.filter (fun η => SameBlock V τ η), α η) * β ρ := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  calc
    (∑ ρ ∈ Finset.univ.filter (fun ρ => SameBlock U σ ρ),
        ∑ η ∈ Finset.univ.filter (fun η => SameBlock V τ η),
          coeffMinor α β ρ η) =
        ∑ ρ ∈ Finset.univ.filter (fun ρ => SameBlock U σ ρ),
          (α ρ * (∑ η ∈ Finset.univ.filter (fun η => SameBlock V τ η), β η) -
            (∑ η ∈ Finset.univ.filter (fun η => SameBlock V τ η), α η) * β ρ) := by
      apply Finset.sum_congr rfl
      intro ρ _hρ
      exact hinner ρ
    _ = partSum α U σ * partSum β V τ -
        partSum α V τ * partSum β U σ := by
      unfold partSum
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

/-- With local scalars `lamU` and `lamV`, the mixed rectangle sum is the
scalar gap times the two source block sums. -/
theorem sum_coeffMinor_twoBlocks_of_scalar {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F}
    {U V : Finset (Fin m)} {lamU lamV : F}
    (hU : ∀ ξ, partSum β U ξ = lamU * partSum α U ξ)
    (hV : ∀ ξ, partSum β V ξ = lamV * partSum α V ξ)
    (σ τ : Equiv.Perm (Fin m)) :
    (∑ ρ ∈ Finset.univ.filter (fun ρ => SameBlock U σ ρ),
      ∑ η ∈ Finset.univ.filter (fun η => SameBlock V τ η),
        coeffMinor α β ρ η) =
      (lamV - lamU) * partSum α U σ * partSum α V τ := by
  rw [sum_coeffMinor_twoBlocks, hU σ, hV τ]
  ring

/-- Different local scalars and nonzero source block sums force a nonzero
mixed rectangle sum. -/
theorem sum_coeffMinor_twoBlocks_ne_zero {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F}
    {U V : Finset (Fin m)} {lamU lamV : F}
    (hU : ∀ ξ, partSum β U ξ = lamU * partSum α U ξ)
    (hV : ∀ ξ, partSum β V ξ = lamV * partSum α V ξ)
    (hne : lamU ≠ lamV) {σ τ : Equiv.Perm (Fin m)}
    (hσ : partSum α U σ ≠ 0) (hτ : partSum α V τ ≠ 0) :
    (∑ ρ ∈ Finset.univ.filter (fun ρ => SameBlock U σ ρ),
      ∑ η ∈ Finset.univ.filter (fun η => SameBlock V τ η),
        coeffMinor α β ρ η) ≠ 0 := by
  rw [sum_coeffMinor_twoBlocks_of_scalar hU hV]
  have hgap : lamV - lamU ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  exact mul_ne_zero (mul_ne_zero hgap hσ) hτ

/-- Select one nonzero coefficient minor from a nonzero finite rectangle
sum, retaining the two block memberships. -/
theorem exists_coeffMinor_ne_zero_of_twoBlocks_sum_ne_zero {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F}
    {U V : Finset (Fin m)} {σ τ : Equiv.Perm (Fin m)}
    (hsum : (∑ ρ ∈ Finset.univ.filter (fun ρ => SameBlock U σ ρ),
      ∑ η ∈ Finset.univ.filter (fun η => SameBlock V τ η),
        coeffMinor α β ρ η) ≠ 0) :
    ∃ ρ η : Equiv.Perm (Fin m),
      SameBlock U σ ρ ∧ SameBlock V τ η ∧ coeffMinor α β ρ η ≠ 0 := by
  obtain ⟨ρ, hρmem, hρsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨η, hηmem, hminor⟩ := Finset.exists_ne_zero_of_sum_ne_zero hρsum
  exact ⟨ρ, η, (Finset.mem_filter.mp hρmem).2,
    (Finset.mem_filter.mp hηmem).2, hminor⟩

/-- Different local scalars supply a nonzero minor between the two specified
staircase blocks. -/
theorem exists_coeffMinor_ne_zero_of_twoBlocks_of_scalar_ne {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F}
    {U V : Finset (Fin m)} {lamU lamV : F}
    (hU : ∀ ξ, partSum β U ξ = lamU * partSum α U ξ)
    (hV : ∀ ξ, partSum β V ξ = lamV * partSum α V ξ)
    (hne : lamU ≠ lamV) {σ τ : Equiv.Perm (Fin m)}
    (hσ : partSum α U σ ≠ 0) (hτ : partSum α V τ ≠ 0) :
    ∃ ρ η : Equiv.Perm (Fin m),
      SameBlock U σ ρ ∧ SameBlock V τ η ∧ coeffMinor α β ρ η ≠ 0 := by
  have hsum := sum_coeffMinor_twoBlocks_ne_zero hU hV hne hσ hτ
  exact exists_coeffMinor_ne_zero_of_twoBlocks_sum_ne_zero hsum

/-- **Normalized mixed-block cube-pair theorem at `(7,10)`.**  The canonical
configuration supplies the zero scalar on `A`; target-minimality of `C`
supplies its source detection and nonzero scalar.  A mixed rectangle therefore
contains a nonzero coefficient minor.  Expanding that minor selects actual
source and target cubes with nonzero coefficient-weighted cube minor.  All
objects are constructed from the canonical hypotheses, with no competitor or
noncancellation premise added. -/
theorem exists_mixedBlock_cubePair_minor_of_target_minimalDetected_four
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4) :
    ∃ (Cs Ds : List (CubeTerm F 10 4)) (lamC : F)
      (σ τ ρ η : Equiv.Perm (Fin 10)) (E G : CubeTerm F 10 4),
      α = evalList Cs ∧ β = evalList Ds ∧ lamC ≠ 0 ∧
      (∀ ξ, partSum β A ξ = 0 * partSum α A ξ) ∧
      (∀ ξ, partSum β C ξ = lamC * partSum α C ξ) ∧
      partSum α A σ ≠ 0 ∧ partSum α C τ ≠ 0 ∧
      SameBlock A σ ρ ∧ SameBlock C τ η ∧ coeffMinor α β ρ η ≠ 0 ∧
      E ∈ Cs ∧ G ∈ Ds ∧ E.coeff ≠ 0 ∧ G.coeff ≠ 0 ∧
      coeffMinor (cubeVec (F := F) E.edges E.base)
        (cubeVec (F := F) G.edges G.base) ρ η ≠ 0 ∧
      E.coeff * (G.coeff *
        coeffMinor (cubeVec (F := F) E.edges E.base)
          (cubeVec (F := F) G.edges G.base) ρ η) ≠ 0 := by
  obtain ⟨hAmin, _hAcard, _hTmin, _hTcard, hAzero, _hT, _hmu, _hinter⟩ :=
    hconfig
  obtain ⟨lamC, hCmin, hC, hlamC⟩ :=
    Zpd.PaperM2.TargetIncidence.target_minimalDetected_card_four_is_source_and_scalar_ne_zero
      hP hK hCminβ hCcard
  have hA : ∀ ξ, partSum β A ξ = 0 * partSum α A ξ := by
    intro ξ
    rw [hAzero ξ, zero_mul]
  obtain ⟨σ, hσ⟩ := hAmin.1
  obtain ⟨τ, hτ⟩ := hCmin.1
  obtain ⟨ρ, η, hρ, hη, hminor⟩ :=
    exists_coeffMinor_ne_zero_of_twoBlocks_of_scalar_ne
      hA hC (Ne.symm hlamC) hσ hτ
  have hKβ : LowMarginKernel β 4 :=
    Zpd.PaperM2.ProperZeroSplit.lowMarginKernel_target_of_partitionProp hP hK
  obtain ⟨Cs, hCs⟩ := exists_evalList_of_mem_cubeSpan
    (lowMarginKernel_le_cubeSpan (F := F) (m := 10) (t := 4)
      (by exact of_decide_eq_true rfl) hK)
  obtain ⟨Ds, hDs⟩ := exists_evalList_of_mem_cubeSpan
    (lowMarginKernel_le_cubeSpan (F := F) (m := 10) (t := 4)
      (by exact of_decide_eq_true rfl) hKβ)
  have hminorLists : coeffMinor (evalList Cs) (evalList Ds) ρ η ≠ 0 := by
    rwa [← hCs, ← hDs]
  obtain ⟨E, hEmem, G, hGmem, hEcoeff, hGcoeff, hcubeMinor, hweighted⟩ :=
    exists_cubePair_minor_of_evalList_coeffMinor_ne_zero Cs Ds hminorLists
  exact ⟨Cs, Ds, lamC, σ, τ, ρ, η, E, G, hCs, hDs, hlamC, hA, hC,
    hσ, hτ, hρ, hη, hminor, hEmem, hGmem, hEcoeff, hGcoeff,
    hcubeMinor, hweighted⟩

end Zpd.PaperM2.TargetFourMixedBlockMinor
