import Research.Zpd.PaperNullstellensatzM2CubeTermCoherence
import Research.Zpd.PaperNullstellensatzM2CubeTransversalUnique

/-!
# Coherent cube cancellation in the normalized zero-four/five case

At the exact remaining normalized configuration, fixed source and target
expansions are used at both support words. Their signed sums change from the
nonzero scalar `mu` at the isolated word to zero target sum at the `A`-good
word. At the isolated word, both expansions also have genuine cancelling cube
terms. Complementary isolation makes each term's cancelling four-subset
unique.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.ZeroFourFiveCubeCoherence

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.CubeBlockSign
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.SimultaneousResidual
open Zpd.PaperM2.CubeTransversalUnique

variable {F : Type*} [Field F]

/-- **Normalized two-word, two-expansion cancellation certificate.** The
source and target lists are fixed throughout. The first two signed-sum
equations hold at `σ`, the next two at the distinct word `τ`. The final two
existentials give aligned source and target cancellation terms at `σ`; every
other four-subset of `T` covering the same cube is equal to the exhibited
cancelling subset. No contradiction or scalar synchronization is asserted. -/
theorem exists_coherent_unique_cancellation_of_zeroFourFive
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) {A T : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt
      α β A T mu) :
    ∃ (Cs Ds : List (CubeTerm F 10 4)) (σ τ : Equiv.Perm (Fin 10)),
      α = evalList Cs ∧ β = evalList Ds ∧
      Isolates T σ ∧ Isolates Tᶜ σ ∧ σ ≠ τ ∧
      (Cs.map (fun C => C.coeff *
        cubeVec (F := F) C.edges C.base σ)).sum ≠ 0 ∧
      (Ds.map (fun D => D.coeff *
        cubeVec (F := F) D.edges D.base σ)).sum = mu *
          (Cs.map (fun C => C.coeff *
            cubeVec (F := F) C.edges C.base σ)).sum ∧
      (Cs.map (fun C => C.coeff *
        cubeVec (F := F) C.edges C.base τ)).sum ≠ 0 ∧
      (Ds.map (fun D => D.coeff *
        cubeVec (F := F) D.edges D.base τ)).sum = 0 ∧
      (∃ C ∈ Cs, ∃ S : Finset (Fin 10),
        S ⊂ T ∧ S.card = 4 ∧ ¬ Detected α S ∧
        cubeVec (F := F) C.edges C.base σ ≠ 0 ∧
        C.coeff * partSum (cubeVec (F := F) C.edges C.base) T σ ≠ 0 ∧
        partSum (cubeVec (F := F) C.edges C.base) S σ =
          partSum (cubeVec (F := F) C.edges C.base) T σ ∧
        ∀ V : Finset (Fin 10), V ⊆ T → V.card = 4 →
          EdgeCover C.edges C.base V → V = S) ∧
      (∃ D ∈ Ds, ∃ R : Finset (Fin 10),
        R ⊂ T ∧ R.card = 4 ∧ ¬ Detected β R ∧
        cubeVec (F := F) D.edges D.base σ ≠ 0 ∧
        D.coeff * partSum (cubeVec (F := F) D.edges D.base) T σ ≠ 0 ∧
        partSum (cubeVec (F := F) D.edges D.base) R σ =
          partSum (cubeVec (F := F) D.edges D.base) T σ ∧
        ∀ V : Finset (Fin 10), V ⊆ T → V.card = 4 →
          EdgeCover D.edges D.base V → V = R) := by
  obtain ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, _hinter⟩ := hconfig
  have hA : ∀ σ, partSum β A σ = 0 * partSum α A σ := by
    intro σ
    rw [hAzero σ, zero_mul]
  have hne : (0 : F) ≠ mu := Ne.symm hmu
  obtain ⟨Cs, Ds, σ, τ, hCs, hDs, _hresExp, hTisol, hTCisol, hστ,
    hασ, hresσ, _hατ, _hresτ, hCsumσ, hDsumσ, _hRsumσ,
    hCsumτ, hDsumτ, _hRsumτ⟩ :=
    CubeTermCoherence.exists_twoWord_signed_cube_equations_of_scalar_ne
      hP hK hAmin hTmin hAcard hTcard hA hT hne
  rw [zero_mul] at hDsumτ
  obtain ⟨hαsum, _hασ', hβσ⟩ := source_ne_zero_of_residual_isolates
    hT hTisol hresσ
  have hβsum : partSum β T σ ≠ 0 := by
    rw [partSum_of_singleton _ hTisol, hβσ]
    exact mul_ne_zero hmu hασ
  have hTallowed : T.card < 7 := by
    rw [hTcard]
    exact of_decide_eq_true rfl
  have hβMin : MinimalDetected β T :=
    minimalDetected_target_of_scalar_ne_zero hP hTmin hTallowed hT hmu
  obtain ⟨C, hCCs, S, hSproper, hScard, hSundet, hCσ, hCT,
    hSeq, hT_eqC, _hClen, _hCSsum⟩ :=
    exists_four_cancellation_of_minimalDetected_five_of_evalList
      hCs hTmin hTcard hTisol hαsum
  obtain ⟨D, hDDs, R, hRproper, hRcard, hRundet, hDσ, hDT,
    hReq, hT_eqD, _hDlen, _hDRsum⟩ :=
    exists_four_cancellation_of_minimalDetected_five_of_evalList
      hDs hβMin hTcard hTisol hβsum
  have hCpartS : partSum (cubeVec (F := F) C.edges C.base) S σ ≠ 0 := by
    rw [hSeq, hT_eqC]
    exact hCσ
  have hDpartR : partSum (cubeVec (F := F) D.edges D.base) R σ ≠ 0 := by
    rw [hReq, hT_eqD]
    exact hDσ
  have hScover : EdgeCover C.edges C.base S :=
    (detected_cubeVec_iff_edgeCover (F := F) C.edges C.disjoint C.base S).mp
      ⟨σ, hCpartS⟩
  have hRcover : EdgeCover D.edges D.base R :=
    (detected_cubeVec_iff_edgeCover (F := F) D.edges D.disjoint D.base R).mp
      ⟨σ, hDpartR⟩
  have hCunique : ∀ V : Finset (Fin 10), V ⊆ T → V.card = 4 →
      EdgeCover C.edges C.base V → V = S := by
    intro V hVT hVcard hVcover
    exact minimum_transversal_unique_of_isolates_compl C hTisol hTCisol hCσ
      hVT (hVcard.trans C.length_eq.symm) hVcover
      hSproper.1 (hScard.trans C.length_eq.symm) hScover
  have hDunique : ∀ V : Finset (Fin 10), V ⊆ T → V.card = 4 →
      EdgeCover D.edges D.base V → V = R := by
    intro V hVT hVcard hVcover
    exact minimum_transversal_unique_of_isolates_compl D hTisol hTCisol hDσ
      hVT (hVcard.trans D.length_eq.symm) hVcover
      hRproper.1 (hRcard.trans D.length_eq.symm) hRcover
  refine ⟨Cs, Ds, σ, τ, hCs, hDs, hTisol, hTCisol, hστ,
    hCsumσ, hDsumσ, hCsumτ, hDsumτ, ?_, ?_⟩
  · exact ⟨C, hCCs, S, hSproper, hScard, hSundet, hCσ, hCT, hSeq, hCunique⟩
  · exact ⟨D, hDDs, R, hRproper, hRcard, hRundet, hDσ, hDT, hReq, hDunique⟩

end Zpd.PaperM2.ZeroFourFiveCubeCoherence
