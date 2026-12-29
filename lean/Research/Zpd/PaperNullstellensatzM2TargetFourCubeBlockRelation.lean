import Research.Zpd.PaperNullstellensatzM2TargetFourCubeMinor

/-!
# A second, block-summed relation for target-four cube competitors

The pointwise residual minor identity used by `TargetFourCubeMinor` evaluates
the residual expansion at one high word.  The local scalar equation also makes
the residual sum over the whole high staircase block vanish.  Splitting that
block into the selected word and all its other words gives a second exact
relation: the low source sum times the erased high cube sum is the negative of
the coefficient minor.

All formulas below retain complete signed-cube sums.  In particular, the new
relation is valid in the presence of cancellation between terms with equal or
different matchings.  The normalized theorem adds this relation to the
existing cube-resolved competitor; it does not claim a descent or prove
`TargetMinimalFourExclusion`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TargetFourCubeBlockRelation

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.PluckerCompetitor

universe u
variable {F : Type u} [Field F]

/-- The complete signed-cube contribution of a finite expansion at one word.
No support or noncancellation assumption is made. -/
noncomputable def cubePointSum {m t : ℕ} (Cs : List (CubeTerm F m t))
    (σ : Equiv.Perm (Fin m)) : F :=
  (Cs.map (fun C => C.coeff * cubeVec (F := F) C.edges C.base σ)).sum

/-- The complete signed-cube contribution of a finite expansion to one
staircase block. -/
noncomputable def cubeBlockSum {m t : ℕ} (Cs : List (CubeTerm F m t))
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) : F :=
  (Cs.map (fun C => C.coeff *
    partSum (cubeVec (F := F) C.edges C.base) U σ)).sum

/-- The complete signed-cube contribution at every word of the block other
than the selected word. -/
noncomputable def cubeFreshSum {m t : ℕ} (Cs : List (CubeTerm F m t))
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) : F :=
  ∑ τ ∈ (Finset.univ.filter (fun τ => SameBlock U σ τ)).erase σ,
    cubePointSum Cs τ

/-- The point sum is exactly evaluation of the finite expansion. -/
lemma cubePointSum_eq_evalList {m t : ℕ} (Cs : List (CubeTerm F m t))
    (σ : Equiv.Perm (Fin m)) :
    cubePointSum Cs σ = evalList Cs σ := by
  unfold cubePointSum
  exact (Zpd.PaperM2.CubeTermCoherence.evalList_apply Cs σ).symm

/-- The block sum is exactly the staircase block sum of the expansion. -/
lemma cubeBlockSum_eq_partSum {m t : ℕ} (Cs : List (CubeTerm F m t))
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    cubeBlockSum Cs U σ = partSum (evalList Cs) U σ := by
  unfold cubeBlockSum
  exact (Zpd.PaperM2.GlobalCubeSign.partSum_evalList Cs U σ).symm

/-- The fresh sum is the sum of expansion evaluations at all other words in
the same staircase block. -/
lemma cubeFreshSum_eq_sum_evalList {m t : ℕ} (Cs : List (CubeTerm F m t))
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    cubeFreshSum Cs U σ =
      ∑ τ ∈ (Finset.univ.filter (fun τ => SameBlock U σ τ)).erase σ,
        evalList Cs τ := by
  unfold cubeFreshSum
  apply Finset.sum_congr rfl
  intro τ _hτ
  exact cubePointSum_eq_evalList Cs τ

/-- Split an arbitrary staircase block sum into its selected-word value and
its sum over all other words of the block. -/
lemma partSum_eq_apply_add_sum_erase {m : ℕ} {γ : Equiv.Perm (Fin m) → F}
    (U : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) :
    partSum γ U σ = γ σ +
      ∑ τ ∈ (Finset.univ.filter (fun τ => SameBlock U σ τ)).erase σ, γ τ := by
  have hmem : σ ∈ Finset.univ.filter (fun τ => SameBlock U σ τ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ σ, sameBlock_refl U σ⟩
  have hsplit := Finset.sum_erase_add
    (Finset.univ.filter (fun τ => SameBlock U σ τ)) γ hmem
  unfold partSum
  rw [add_comm] at hsplit
  exact hsplit.symm

/-- The cube block sum likewise splits into the selected point sum and the
fresh sum. -/
theorem cubeBlockSum_eq_point_add_fresh {m t : ℕ}
    (Cs : List (CubeTerm F m t)) (U : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) :
    cubeBlockSum Cs U σ = cubePointSum Cs σ + cubeFreshSum Cs U σ := by
  calc
    cubeBlockSum Cs U σ = partSum (evalList Cs) U σ :=
      cubeBlockSum_eq_partSum Cs U σ
    _ = evalList Cs σ +
        ∑ τ ∈ (Finset.univ.filter (fun τ => SameBlock U σ τ)).erase σ,
          evalList Cs τ := partSum_eq_apply_add_sum_erase U σ
    _ = cubePointSum Cs σ + cubeFreshSum Cs U σ := by
      rw [cubePointSum_eq_evalList, cubeFreshSum_eq_sum_evalList]

/-- The local scalar equation makes every complete residual cube block sum
vanish. -/
theorem residual_cubeBlockSum_eq_zero {m t : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {Cs Ds : List (CubeTerm F m t)}
    (hα : α = evalList Cs) (hβ : β = evalList Ds) {lam : F}
    {U : Finset (Fin m)} {τ : Equiv.Perm (Fin m)}
    (hU : ∀ ξ, partSum β U ξ = lam * partSum α U ξ) :
    cubeBlockSum (Ds ++ Cs.map (scale (-lam))) U τ = 0 := by
  have hresExp : residual α β lam = evalList (Ds ++ Cs.map (scale (-lam))) :=
    Zpd.PaperM2.CubeTermCoherence.exists_residual_evalList Cs Ds hα hβ lam
  calc
    cubeBlockSum (Ds ++ Cs.map (scale (-lam))) U τ =
        partSum (evalList (Ds ++ Cs.map (scale (-lam)))) U τ :=
      cubeBlockSum_eq_partSum _ U τ
    _ = partSum (residual α β lam) U τ := by rw [← hresExp]
    _ = partSum β U τ - lam * partSum α U τ := partSum_residual α β lam U τ
    _ = 0 := by
      rw [hU τ]
      exact sub_self _

/-- At any selected high word, the complete erased residual cube sum is the
negative of the complete residual cube sum at that word. -/
theorem residual_cubeFreshSum_eq_neg_point {m t : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {Cs Ds : List (CubeTerm F m t)}
    (hα : α = evalList Cs) (hβ : β = evalList Ds) {lam : F}
    {U : Finset (Fin m)} {τ : Equiv.Perm (Fin m)}
    (hU : ∀ ξ, partSum β U ξ = lam * partSum α U ξ) :
    cubeFreshSum (Ds ++ Cs.map (scale (-lam))) U τ =
      -cubePointSum (Ds ++ Cs.map (scale (-lam))) τ := by
  have hsplit := cubeBlockSum_eq_point_add_fresh
    (Ds ++ Cs.map (scale (-lam))) U τ
  have hzero := residual_cubeBlockSum_eq_zero hα hβ hU (τ := τ)
  rw [hzero] at hsplit
  exact eq_neg_of_add_eq_zero_right hsplit.symm

/-- Restatement of P145's exact pointwise minor identity using the complete
point-sum notation. -/
theorem coeffMinor_eq_cubePoint_mul_cubePoint {m t : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {Cs Ds : List (CubeTerm F m t)}
    (hα : α = evalList Cs) (hβ : β = evalList Ds) {lam : F}
    {ρ τ : Equiv.Perm (Fin m)} (hρzero : residual α β lam ρ = 0) :
    coeffMinor α β ρ τ =
      cubePointSum Cs ρ * cubePointSum (Ds ++ Cs.map (scale (-lam))) τ := by
  unfold cubePointSum
  exact Zpd.PaperM2.TargetFourCubeMinor.coeffMinor_eq_signed_cube_sums_of_residual_left
    hα hβ hρzero

/-- **Second cube-matching relation.**  The low source point sum times the
complete erased high residual cube sum is the negative coefficient minor.
This uses a different linear functional on the high expansion from P145's
point evaluation, and retains every signed term and all internal cancellation. -/
theorem cubePoint_mul_cubeFreshSum_eq_neg_coeffMinor {m t : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {Cs Ds : List (CubeTerm F m t)}
    (hα : α = evalList Cs) (hβ : β = evalList Ds) {lam : F}
    {U : Finset (Fin m)} {ρ τ : Equiv.Perm (Fin m)}
    (hU : ∀ ξ, partSum β U ξ = lam * partSum α U ξ)
    (hρzero : residual α β lam ρ = 0) :
    cubePointSum Cs ρ * cubeFreshSum (Ds ++ Cs.map (scale (-lam))) U τ =
      -coeffMinor α β ρ τ := by
  have hfresh := residual_cubeFreshSum_eq_neg_point hα hβ hU (τ := τ)
  have hpoint := coeffMinor_eq_cubePoint_mul_cubePoint hα hβ hρzero (τ := τ)
  calc
    cubePointSum Cs ρ * cubeFreshSum (Ds ++ Cs.map (scale (-lam))) U τ =
        cubePointSum Cs ρ * (-cubePointSum (Ds ++ Cs.map (scale (-lam))) τ) := by
      rw [hfresh]
    _ = -(cubePointSum Cs ρ *
        cubePointSum (Ds ++ Cs.map (scale (-lam))) τ) :=
      mul_neg _ _
    _ = -coeffMinor α β ρ τ := by rw [← hpoint]

/-- Nonvanishing of the point minor forces nonvanishing of the complete
low-weighted erased high sum, not merely existence of a fresh word. -/
theorem cubePoint_mul_cubeFreshSum_ne_zero {m t : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {Cs Ds : List (CubeTerm F m t)}
    (hα : α = evalList Cs) (hβ : β = evalList Ds) {lam : F}
    {U : Finset (Fin m)} {ρ τ : Equiv.Perm (Fin m)}
    (hU : ∀ ξ, partSum β U ξ = lam * partSum α U ξ)
    (hρzero : residual α β lam ρ = 0)
    (hminor : coeffMinor α β ρ τ ≠ 0) :
    cubePointSum Cs ρ * cubeFreshSum (Ds ++ Cs.map (scale (-lam))) U τ ≠ 0 := by
  rw [cubePoint_mul_cubeFreshSum_eq_neg_coeffMinor hα hβ hU hρzero]
  exact neg_ne_zero.mpr hminor

/-- **Normalized target-minimal-four package with two independent aggregate
relations.**  The existing source/residual cube terms and run certificate are
retained.  In addition, the selected point sum and the erased high-block sum
have exact low-weighted values `M` and `-M`, respectively, and the latter is
nonzero.  No new competitor iteration, support hypothesis, or existence
premise is introduced. -/
theorem exists_cubeResolved_competitor_and_freshBlockRelation_of_target_minimalDetected_four
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) (hK : LowMarginKernel α 4)
    {A T C : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt α β A T mu)
    (hCminβ : MinimalDetected β C) (hCcard : C.card = 4) :
    ∃ (Cs Ds : List (CubeTerm F 10 4)) (lamC : F)
      (ρ η : Equiv.Perm (Fin 10)) (E G : CubeTerm F 10 4),
      α = evalList Cs ∧ β = evalList Ds ∧ lamC ≠ 0 ∧
      MinimalDetected α C ∧
      (∀ ξ, partSum β C ξ = lamC * partSum α C ξ) ∧
      coeffMinor α β ρ η ≠ 0 ∧ α ρ ≠ 0 ∧ residual α β lamC η ≠ 0 ∧
      β ρ = lamC * α ρ ∧ runCoverBound ρ C < 7 ∧
      runCoverBound η C = 7 ∧ oddGapCount C η = 0 ∧
      E ∈ Cs ∧ G ∈ Ds ++ Cs.map (scale (-lamC)) ∧
      E.coeff ≠ 0 ∧ cubeVec (F := F) E.edges E.base ρ ≠ 0 ∧
      G.coeff ≠ 0 ∧ cubeVec (F := F) G.edges G.base η ≠ 0 ∧
      (G ∈ Ds ∨ ∃ H ∈ Cs, scale (-lamC) H = G) ∧
      coeffMinor α β ρ η =
        cubePointSum Cs ρ * cubePointSum (Ds ++ Cs.map (scale (-lamC))) η ∧
      cubePointSum Cs ρ * cubeFreshSum (Ds ++ Cs.map (scale (-lamC))) C η =
        -coeffMinor α β ρ η ∧
      cubePointSum Cs ρ * cubeFreshSum (Ds ++ Cs.map (scale (-lamC))) C η ≠ 0 := by
  obtain ⟨Cs, Ds, lamC, ρ, η, E, G, hα, hβ, hlamC, hCmin, hC,
    hminor, hαρ, hresη, hβρ, hρrun, hηrun, hηodd, hEmem, hGmem,
    hEcoeff, hEcube, hGcoeff, hGcube, _hproduct, horigin⟩ :=
    Zpd.PaperM2.TargetFourCubeMinor.exists_cubeResolved_competitor_of_target_minimalDetected_four
      hP hK hconfig hCminβ hCcard
  have hρzero : residual α β lamC ρ = 0 :=
    Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
      hP hCmin.1 hC hρrun
  have hpoint := coeffMinor_eq_cubePoint_mul_cubePoint hα hβ hρzero (τ := η)
  have hfresh := cubePoint_mul_cubeFreshSum_eq_neg_coeffMinor
    hα hβ hC hρzero (τ := η)
  have hfreshNe := cubePoint_mul_cubeFreshSum_ne_zero
    hα hβ hC hρzero hminor (τ := η)
  exact ⟨Cs, Ds, lamC, ρ, η, E, G, hα, hβ, hlamC, hCmin, hC,
    hminor, hαρ, hresη, hβρ, hρrun, hηrun, hηodd, hEmem, hGmem,
    hEcoeff, hEcube, hGcoeff, hGcube, horigin, hpoint, hfresh, hfreshNe⟩

end Zpd.PaperM2.TargetFourCubeBlockRelation
