import Research.Zpd.PaperNullstellensatzM2PluckerScalarSwitch
import Research.Zpd.PaperNullstellensatzM2CubeTermCoherence
import Research.Zpd.PaperNullstellensatzM2DepthFourMultiCube

/-!
# Cube-resolved Plücker competitors at a target-minimal four-set

On the low side of a detected four-set the residual at the local scalar
vanishes.  Hence a nonzero coefficient minor is the product of a source
coefficient and a residual coefficient.  Fixed depth-four expansions therefore
supply an actual source cube at the low word and an actual term of the coherent
residual expansion at the high word.  The latter is either a target cube or a
negatively scaled second source cube.

The main theorem constructs the fixed expansions from `LowMarginKernel` and
combines this term-level conclusion with the block and run data of the
support-resolved Plücker competitor.  It is an exact coefficient/cube
connector, not a proof of `TargetMinimalFourExclusion`.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TargetFourCubeMinor

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.PluckerCompetitor

universe u
variable {F : Type u} [Field F]

/-- A nonzero value of a finite signed-cube expansion has a constituent whose
scalar and unsigned cube value are both nonzero.  This packages the two
nonvanishing facts needed after expanding a coefficient minor. -/
lemma exists_cubeTerm_support_of_evalList_apply_ne_zero {m t : ℕ}
    (Cs : List (CubeTerm F m t)) {σ : Equiv.Perm (Fin m)}
    (h : evalList Cs σ ≠ 0) :
    ∃ C ∈ Cs, C.coeff ≠ 0 ∧ cubeVec (F := F) C.edges C.base σ ≠ 0 := by
  obtain ⟨C, hCmem, hC⟩ :=
    Zpd.PaperM2.DepthFourMultiCube.exists_cubeTerm_apply_ne_zero_of_evalList_apply_ne_zero
      Cs σ h
  have hcoeff : C.coeff ≠ 0 := by
    intro hcoeff
    exact hC (by rw [hcoeff, zero_mul])
  have hcube : cubeVec (F := F) C.edges C.base σ ≠ 0 := by
    intro hcube
    exact hC (by rw [hcube, mul_zero])
  exact ⟨C, hCmem, hcoeff, hcube⟩

/-- **Exact signed-cube sum form of a one-sided residual minor.**  The left
factor is the source expansion at `σ`; the right factor is the induced
`β - lam • α` expansion at `τ`.  No term is discarded in this identity. -/
theorem coeffMinor_eq_signed_cube_sums_of_residual_left {m t : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {Cs Ds : List (CubeTerm F m t)}
    (hα : α = evalList Cs) (hβ : β = evalList Ds) {lam : F}
    {σ τ : Equiv.Perm (Fin m)}
    (hσzero : residual α β lam σ = 0) :
    coeffMinor α β σ τ =
      (Cs.map (fun C => C.coeff * cubeVec (F := F) C.edges C.base σ)).sum *
        ((Ds ++ Cs.map (scale (-lam))).map (fun E =>
          E.coeff * cubeVec (F := F) E.edges E.base τ)).sum := by
  have hresExp : residual α β lam = evalList (Ds ++ Cs.map (scale (-lam))) :=
    Zpd.PaperM2.CubeTermCoherence.exists_residual_evalList Cs Ds hα hβ lam
  calc
    coeffMinor α β σ τ = α σ * residual α β lam τ :=
      coeffMinor_eq_mul_residual_of_residual_left lam hσzero
    _ = evalList Cs σ * evalList (Ds ++ Cs.map (scale (-lam))) τ := by
      rw [← hα, ← hresExp]
    _ = (Cs.map (fun C => C.coeff * cubeVec (F := F) C.edges C.base σ)).sum *
        ((Ds ++ Cs.map (scale (-lam))).map (fun E =>
          E.coeff * cubeVec (F := F) E.edges E.base τ)).sum := by
      rw [Zpd.PaperM2.CubeTermCoherence.evalList_apply,
        Zpd.PaperM2.CubeTermCoherence.evalList_apply]

/-- **Fixed-expansion residual minor.**  If the left residual vanishes, a
nonzero coefficient minor selects a source cube at the left word and a term of
the induced residual expansion at the right word.  The signed values of these
two terms have nonzero product, and the residual term has the displayed target
or scaled-source origin. -/
theorem exists_source_residual_cubeTerms_of_competitor {m t : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {Cs Ds : List (CubeTerm F m t)}
    (hα : α = evalList Cs) (hβ : β = evalList Ds) {lam : F}
    {σ τ : Equiv.Perm (Fin m)}
    (hσzero : residual α β lam σ = 0)
    (hminor : coeffMinor α β σ τ ≠ 0) :
    ∃ C ∈ Cs, ∃ E ∈ Ds ++ Cs.map (scale (-lam)),
      C.coeff ≠ 0 ∧ cubeVec (F := F) C.edges C.base σ ≠ 0 ∧
      E.coeff ≠ 0 ∧ cubeVec (F := F) E.edges E.base τ ≠ 0 ∧
      (C.coeff * cubeVec (F := F) C.edges C.base σ) *
        (E.coeff * cubeVec (F := F) E.edges E.base τ) ≠ 0 ∧
      (E ∈ Ds ∨ ∃ H ∈ Cs, scale (-lam) H = E) := by
  obtain ⟨hασ, hresτ⟩ :=
    Zpd.PaperM2.PluckerScalarSwitch.source_and_residual_ne_zero_of_competitor
      hσzero hminor
  have hresExp : residual α β lam = evalList (Ds ++ Cs.map (scale (-lam))) :=
    Zpd.PaperM2.CubeTermCoherence.exists_residual_evalList Cs Ds hα hβ lam
  have hαlist : evalList Cs σ ≠ 0 := by
    rwa [← hα]
  have hresList : evalList (Ds ++ Cs.map (scale (-lam))) τ ≠ 0 := by
    rwa [← hresExp]
  obtain ⟨C, hCmem, hCcoeff, hCcube⟩ :=
    exists_cubeTerm_support_of_evalList_apply_ne_zero Cs hαlist
  obtain ⟨E, hEmem, hEcoeff, hEcube⟩ :=
    exists_cubeTerm_support_of_evalList_apply_ne_zero _ hresList
  have hproduct : (C.coeff * cubeVec (F := F) C.edges C.base σ) *
      (E.coeff * cubeVec (F := F) E.edges E.base τ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hCcoeff hCcube) (mul_ne_zero hEcoeff hEcube)
  have horigin : E ∈ Ds ∨ ∃ H ∈ Cs, scale (-lam) H = E := by
    rcases List.mem_append.mp hEmem with hEtarget | hEsource
    · exact Or.inl hEtarget
    · obtain ⟨H, hHmem, hHE⟩ := List.mem_map.mp hEsource
      exact Or.inr ⟨H, hHmem, hHE⟩
  exact ⟨C, hCmem, E, hEmem, hCcoeff, hCcube, hEcoeff, hEcube,
    hproduct, horigin⟩

/-- **Cube-resolved target-four Plücker competitor.**  The support-resolved
competitor retains its two staircase blocks, nontriviality, nonzero minor and
exact low/high run pattern.  In addition, fixed source and target expansions
provide actual signed cube terms at its two endpoints. -/
theorem exists_cubeResolved_targetFour_competitor_card_four
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    {C : Finset (Fin 10)} {lam : F}
    (hCdet : Detected α C) (hCcard : C.card = 4)
    (hC : ∀ ρ, partSum β C ρ = lam * partSum α C ρ)
    {Cs Ds : List (CubeTerm F 10 4)}
    (hα : α = evalList Cs) (hβ : β = evalList Ds)
    {σ τ : Equiv.Perm (Fin 10)} (hασ : α σ ≠ 0)
    (hσrun : runCoverBound σ C < 7)
    (hτ : residual α β lam τ ≠ 0) :
    ∃ (ρ η : Equiv.Perm (Fin 10)) (E G : CubeTerm F 10 4),
      SameBlock C σ ρ ∧ SameBlock C τ η ∧ (ρ ≠ σ ∨ η ≠ τ) ∧
      coeffMinor α β ρ η ≠ 0 ∧ α ρ ≠ 0 ∧ residual α β lam η ≠ 0 ∧
      β ρ = lam * α ρ ∧ runCoverBound ρ C < 7 ∧
      runCoverBound η C = 7 ∧ oddGapCount C η = 0 ∧
      coeffMinor α β σ η ≠ 0 ∧ coeffMinor α β ρ τ ≠ 0 ∧
      E ∈ Cs ∧ G ∈ Ds ++ Cs.map (scale (-lam)) ∧
      E.coeff ≠ 0 ∧ cubeVec (F := F) E.edges E.base ρ ≠ 0 ∧
      G.coeff ≠ 0 ∧ cubeVec (F := F) G.edges G.base η ≠ 0 ∧
      (E.coeff * cubeVec (F := F) E.edges E.base ρ) *
        (G.coeff * cubeVec (F := F) G.edges G.base η) ≠ 0 ∧
      (G ∈ Ds ∨ ∃ H ∈ Cs, scale (-lam) H = G) := by
  obtain ⟨ρ, η, hρblock, hηblock, hnew, hminor, hαρ, hresη,
    hβρ, hρrun, hηrun, hηodd, hση, hρτ⟩ :=
    Zpd.PaperM2.PluckerScalarSwitch.exists_targetFour_plucker_support_competitor_card_four
      hP hCdet hCcard hC hασ hσrun hτ
  have hρzero : residual α β lam ρ = 0 :=
    Zpd.PaperM2.ResidualRunCover.residual_apply_eq_zero_of_runCoverBound_lt
      hP hCdet hC hρrun
  obtain ⟨E, hEmem, G, hGmem, hEcoeff, hEcube, hGcoeff, hGcube,
    hproduct, horigin⟩ := exists_source_residual_cubeTerms_of_competitor
      hα hβ hρzero hminor
  exact ⟨ρ, η, E, G, hρblock, hηblock, hnew, hminor, hαρ, hresη,
    hβρ, hρrun, hηrun, hηodd, hση, hρτ, hEmem, hGmem,
    hEcoeff, hEcube, hGcoeff, hGcube, hproduct, horigin⟩

/-- **Normalized target-minimal-four package.**  No expansion or competitor
existence is assumed: the source and inherited target low-margin kernels supply
both fixed expansions, while the target-minimal four-set supplies the initial
low-ratio and high-residual words.  The conclusion exhibits the two actual
cube terms together with the exact coefficient, block and run certificate. -/
theorem exists_cubeResolved_competitor_of_target_minimalDetected_four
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
      (E.coeff * cubeVec (F := F) E.edges E.base ρ) *
        (G.coeff * cubeVec (F := F) G.edges G.base η) ≠ 0 ∧
      (G ∈ Ds ∨ ∃ H ∈ Cs, scale (-lamC) H = G) := by
  obtain ⟨lamC, σ, τ, hlamC, hCmin, hC, hασ, _hβσ, hσrun, hτ, _hsep⟩ :=
    Zpd.PaperM2.TargetFourCoefficientSeparator.exists_ratio_separated_words_of_target_minimalDetected_four
      hP hK hconfig hCminβ hCcard
  have hKβ : LowMarginKernel β 4 :=
    Zpd.PaperM2.ProperZeroSplit.lowMarginKernel_target_of_partitionProp hP hK
  obtain ⟨Cs, hCs⟩ := exists_evalList_of_mem_cubeSpan
    (lowMarginKernel_le_cubeSpan (F := F) (m := 10) (t := 4)
      (by exact of_decide_eq_true rfl) hK)
  obtain ⟨Ds, hDs⟩ := exists_evalList_of_mem_cubeSpan
    (lowMarginKernel_le_cubeSpan (F := F) (m := 10) (t := 4)
      (by exact of_decide_eq_true rfl) hKβ)
  obtain ⟨ρ, η, E, G, _hρblock, _hηblock, _hnew, hminor, hαρ, hresη,
    hβρ, hρrun, hηrun, hηodd, _hση, _hρτ, hEmem, hGmem,
    hEcoeff, hEcube, hGcoeff, hGcube, hproduct, horigin⟩ :=
    exists_cubeResolved_targetFour_competitor_card_four
      hP hCmin.1 hCcard hC hCs hDs hασ hσrun hτ
  exact ⟨Cs, Ds, lamC, ρ, η, E, G, hCs, hDs, hlamC, hCmin, hC,
    hminor, hαρ, hresη, hβρ, hρrun, hηrun, hηodd, hEmem, hGmem,
    hEcoeff, hEcube, hGcoeff, hGcube, hproduct, horigin⟩

end Zpd.PaperM2.TargetFourCubeMinor
