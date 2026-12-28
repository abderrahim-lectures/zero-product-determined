import Research.Zpd.PaperNullstellensatzM2ResidualMixed
import Research.Zpd.PaperNullstellensatzM2GlobalCubeSign
import Research.Zpd.PaperNullstellensatzM2AlternatingParity
import Research.Zpd.PaperNullstellensatzM2ProperZeroSplit

/-!
# Same-word signed-cube cancellation for a split-two residual

P129 chooses the source and residual cancellation words independently. The
residual minimality theorem lets us instead start at a residual witness. Its
local scalar equation then proves that the same word detects the source, so
both finite cube expansions cancel at that one word. Minimality also gives
cross-vanishing on every proper subset of the balanced set.

A nonzero local scalar transports minimality to the target. Consequently the
normalized zero-four/nonzero-five configuration has aligned source and target
cancellation certificates as well.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SimultaneousResidual

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.CubeBlockSign
open Zpd.PaperM2.SupportedParityPath
open Zpd.PaperM2.GlobalCubeSign

variable {F : Type*} [Field F]

/-- A nonzero local scalar transports inclusion-minimality from the source to
the target. On an allowed proper subset, the forward partition equation
shows that target detection implies source detection. -/
theorem minimalDetected_target_of_scalar_ne_zero {m d : ℕ}
    {α β : Equiv.Perm (Fin m) → F} (hP : PartitionProp α β d)
    {T : Finset (Fin m)} (hTmin : MinimalDetected α T)
    (hTcard : T.card < d) {lam : F}
    (hT : ∀ σ, partSum β T σ = lam * partSum α T σ)
    (hlam : lam ≠ 0) : MinimalDetected β T := by
  have hTdet : Detected β T := by
    obtain ⟨σ, hσ⟩ := hTmin.1
    refine ⟨σ, ?_⟩
    rw [hT σ]
    exact mul_ne_zero hlam hσ
  refine ⟨hTdet, ?_⟩
  intro S hS hSdet
  apply hTmin.2 S hS
  obtain ⟨σ, hσ⟩ := hSdet
  have hScard : S.card < d :=
    lt_trans (Finset.card_lt_card hS) hTcard
  obtain ⟨lamS, hSscalar⟩ := hP S hScard
  refine ⟨σ, ?_⟩
  intro hαzero
  apply hσ
  rw [hSscalar σ, hαzero, mul_zero]

/-- At a residual isolated word, the unequal local scalars force the source
block sum to be nonzero and identify both coefficients explicitly. -/
lemma source_ne_zero_of_residual_isolates {α β : Equiv.Perm (Fin 10) → F}
    {T : Finset (Fin 10)} {σ : Equiv.Perm (Fin 10)} {lamA lamT : F}
    (hT : ∀ τ, partSum β T τ = lamT * partSum α T τ)
    (hTisol : Isolates T σ) (hres : residual α β lamA σ ≠ 0) :
    partSum α T σ ≠ 0 ∧ α σ ≠ 0 ∧ β σ = lamT * α σ := by
  have hresT : partSum (residual α β lamA) T σ ≠ 0 := by
    rw [partSum_of_singleton _ hTisol]
    exact hres
  have heq : partSum (residual α β lamA) T σ =
      (lamT - lamA) * partSum α T σ := by
    rw [partSum_residual, hT σ]
    ring
  have hsum : partSum α T σ ≠ 0 := by
    intro hzero
    apply hresT
    rw [heq, hzero, mul_zero]
  have hασ : α σ ≠ 0 := by
    rw [partSum_of_singleton α hTisol] at hsum
    exact hsum
  have hβσ : β σ = lamT * α σ := by
    have h := hT σ
    rw [partSum_of_singleton β hTisol, partSum_of_singleton α hTisol] at h
    exact h
  exact ⟨hsum, hασ, hβσ⟩

/-- **Same-word source/residual cancellation.** Unequal scalars at a minimal
four-set `A` and a minimal five-set `T` give a word at which both `α` and its
residual have signed depth-four cancellations. Every proper subset of `T`
gives a simultaneous zero equation in both expansions. The word also carries
the split-two maximal-run and endpoint-parity conclusions. -/
theorem exists_sameWord_source_residual_four_cancellation_of_scalar_ne
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) {A T : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hAcard : A.card = 4) (hTcard : T.card = 5)
    {lamA lamT : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hne : lamA ≠ lamT) :
    ∃ (Cs Ds : List (CubeTerm F 10 4)) (σ : Equiv.Perm (Fin 10)),
      α = evalList Cs ∧ residual α β lamA = evalList Ds ∧
      MinimalDetected (residual α β lamA) T ∧
      Isolates T σ ∧ Isolates Tᶜ σ ∧ α σ ≠ 0 ∧
      residual α β lamA σ ≠ 0 ∧ (A ∩ T).card = 2 ∧
      runCoverBound σ A = 7 ∧ oddGapCount A σ = 0 ∧
      (T = parityCover (q := 5) σ 0 ∨ T = parityCover (q := 5) σ 5) ∧
      (∀ S : Finset (Fin 10), S ⊂ T →
        (Cs.map (fun C => C.coeff *
          partSum (cubeVec (F := F) C.edges C.base) S σ)).sum = 0 ∧
        (Ds.map (fun D => D.coeff *
          partSum (cubeVec (F := F) D.edges D.base) S σ)).sum = 0) ∧
      (∃ C ∈ Cs, ∃ S : Finset (Fin 10), S ⊂ T ∧ S.card = 4 ∧
        ¬ Detected α S ∧ cubeVec (F := F) C.edges C.base σ ≠ 0 ∧
        C.coeff * partSum (cubeVec (F := F) C.edges C.base) T σ ≠ 0 ∧
        partSum (cubeVec (F := F) C.edges C.base) S σ =
          partSum (cubeVec (F := F) C.edges C.base) T σ ∧
        partSum (cubeVec (F := F) C.edges C.base) T σ =
          cubeVec (F := F) C.edges C.base σ ∧ 2 ≤ Cs.length) ∧
      (∃ D ∈ Ds, ∃ R : Finset (Fin 10), R ⊂ T ∧ R.card = 4 ∧
        ¬ Detected (residual α β lamA) R ∧
        cubeVec (F := F) D.edges D.base σ ≠ 0 ∧
        D.coeff * partSum (cubeVec (F := F) D.edges D.base) T σ ≠ 0 ∧
        partSum (cubeVec (F := F) D.edges D.base) R σ =
          partSum (cubeVec (F := F) D.edges D.base) T σ ∧
        partSum (cubeVec (F := F) D.edges D.base) T σ =
          cubeVec (F := F) D.edges D.base σ ∧ 2 ≤ Ds.length) := by
  obtain ⟨_hsupport, hresK, _hPres, _hdet, hresMin, _hnonprop⟩ :=
    Zpd.PaperM2.ResidualMixed.splitTwo_residual_descent_package
      hP hK hAmin hTmin hAcard hTcard hA hT hne
  obtain ⟨Ds, σ, hresExp, hTisol, hTCisol, hresσ, D, hDDs, R,
    hRproper, hRcard, hRundet, hDσ, hDT, hReq, hT_eqD, hDlen, _hDsum⟩ :=
    exists_four_cancellation_of_minimalDetected_five hresK hresMin hTcard
  obtain ⟨hαsum, hασ, _hβσ⟩ := source_ne_zero_of_residual_isolates
    hT hTisol hresσ
  obtain ⟨Cs, hαExp⟩ := exists_evalList_of_mem_cubeSpan
    (lowMarginKernel_le_cubeSpan (F := F) (m := 10) (t := 4)
      (by exact of_decide_eq_true rfl) hK)
  obtain ⟨C, hCCs, S, hSproper, hScard, hSundet, hCσ, hCT, hSeq,
    hT_eqC, hClen, _hCsum⟩ :=
    exists_four_cancellation_of_minimalDetected_five_of_evalList
      hαExp hTmin hTcard hTisol hαsum
  have hcross : ∀ V : Finset (Fin 10), V ⊂ T →
      (Cs.map (fun E => E.coeff *
        partSum (cubeVec (F := F) E.edges E.base) V σ)).sum = 0 ∧
      (Ds.map (fun E => E.coeff *
        partSum (cubeVec (F := F) E.edges E.base) V σ)).sum = 0 := by
    intro V hV
    have hαVzero : partSum α V σ = 0 := by
      by_contra hnezero
      exact hTmin.2 V hV ⟨σ, hnezero⟩
    have hresVzero : partSum (residual α β lamA) V σ = 0 := by
      by_contra hnezero
      exact hresMin.2 V hV ⟨σ, hnezero⟩
    rw [hαExp, partSum_evalList] at hαVzero
    rw [hresExp, partSum_evalList] at hresVzero
    exact ⟨hαVzero, hresVzero⟩
  have hinter : (A ∩ T).card = 2 := by
    by_contra hnot
    exact hne (Zpd.PaperM2.MixedRankScalar.scalar_eq_of_card_inter_ne_two
      hP hAmin hTmin hAcard hTcard hnot hA hT)
  have hoddLe :=
    Zpd.PaperM2.RunGap.oddGapCount_add_four_le_card_of_residual_apply_ne_zero
      (q := 5) hP hAmin.1 hA hresσ
  rw [hAcard] at hoddLe
  have hodd : oddGapCount A σ = 0 := by
    have hle : oddGapCount A σ ≤ 0 := Nat.le_of_add_le_add_right hoddLe
    exact Nat.eq_zero_of_le_zero hle
  have hboundGe :=
    Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hAmin.1 hA hresσ
  have hboundLe := runCoverBound_le_parity σ A
  rw [hAcard] at hboundLe
  have hparityBound : (10 + 4) / 2 = 7 := rfl
  rw [hparityBound] at hboundLe
  have hbound : runCoverBound σ A = 7 := Nat.le_antisymm hboundLe hboundGe
  have hend : T = parityCover (q := 5) σ 0 ∨
      T = parityCover (q := 5) σ 5 :=
    Zpd.PaperM2.AlternatingParity.eq_parityCover_zero_or_of_isolates_compl
      (q := 5) (σ := σ) (T := T) hTcard hTisol hTCisol
  refine ⟨Cs, Ds, σ, hαExp, hresExp, hresMin, hTisol, hTCisol, hασ,
    hresσ, hinter, hbound, hodd, hend, hcross, ?_, ?_⟩
  · exact ⟨C, hCCs, S, hSproper, hScard, hSundet, hCσ, hCT, hSeq,
      hT_eqC, hClen⟩
  · exact ⟨D, hDDs, R, hRproper, hRcard, hRundet, hDσ, hDT, hReq,
      hT_eqD, hDlen⟩

/-- In the normalized zero-four/nonzero-five configuration, one word carries
source and **target** signed-cube cancellations. The target is itself minimal
detected at `T`, and both expansion lists satisfy every proper-subset
cross-vanishing equation. A second, provably distinct `A`-good word carries
support deletion and the complementary maximal-run equations. -/
theorem exists_sameWord_source_target_four_cancellation_of_zeroFourFive
    {α β : Equiv.Perm (Fin 10) → F} (hP : PartitionProp α β 7)
    (hK : LowMarginKernel α 4) {A T : Finset (Fin 10)} {mu : F}
    (hconfig : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt
      α β A T mu) :
    ∃ (Cs Ds : List (CubeTerm F 10 4)) (σ : Equiv.Perm (Fin 10)),
      α = evalList Cs ∧ β = evalList Ds ∧ MinimalDetected β T ∧
      Isolates T σ ∧ Isolates Tᶜ σ ∧ α σ ≠ 0 ∧ β σ ≠ 0 ∧
      (A ∩ T).card = 2 ∧ runCoverBound σ A = 7 ∧ oddGapCount A σ = 0 ∧
      (T = parityCover (q := 5) σ 0 ∨ T = parityCover (q := 5) σ 5) ∧
      (∀ S : Finset (Fin 10), S ⊂ T →
        (Cs.map (fun C => C.coeff *
          partSum (cubeVec (F := F) C.edges C.base) S σ)).sum = 0 ∧
        (Ds.map (fun D => D.coeff *
          partSum (cubeVec (F := F) D.edges D.base) S σ)).sum = 0) ∧
      (∃ C ∈ Cs, ∃ S : Finset (Fin 10), S ⊂ T ∧ S.card = 4 ∧
        ¬ Detected α S ∧ cubeVec (F := F) C.edges C.base σ ≠ 0 ∧
        C.coeff * partSum (cubeVec (F := F) C.edges C.base) T σ ≠ 0 ∧
        partSum (cubeVec (F := F) C.edges C.base) S σ =
          partSum (cubeVec (F := F) C.edges C.base) T σ ∧
        partSum (cubeVec (F := F) C.edges C.base) T σ =
          cubeVec (F := F) C.edges C.base σ ∧ 2 ≤ Cs.length) ∧
      (∃ D ∈ Ds, ∃ R : Finset (Fin 10), R ⊂ T ∧ R.card = 4 ∧
        ¬ Detected β R ∧ cubeVec (F := F) D.edges D.base σ ≠ 0 ∧
        D.coeff * partSum (cubeVec (F := F) D.edges D.base) T σ ≠ 0 ∧
        partSum (cubeVec (F := F) D.edges D.base) R σ =
          partSum (cubeVec (F := F) D.edges D.base) T σ ∧
        partSum (cubeVec (F := F) D.edges D.base) T σ =
          cubeVec (F := F) D.edges D.base σ ∧ 2 ≤ Ds.length) ∧
      (∃ τ : Equiv.Perm (Fin 10), σ ≠ τ ∧ α τ ≠ 0 ∧ β τ = 0 ∧
        runCoverBound τ A < 7 ∧ runCoverBound τ T = 7 ∧
        oddGapCount T τ = 1 ∧ runCoverBound τ Tᶜ = 7 ∧
        oddGapCount Tᶜ τ = 1) := by
  obtain ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hinter⟩ := hconfig
  have hA : ∀ σ, partSum β A σ = 0 * partSum α A σ := by
    intro σ
    rw [hAzero σ, zero_mul]
  have hne : (0 : F) ≠ mu := Ne.symm hmu
  have hmain := exists_sameWord_source_residual_four_cancellation_of_scalar_ne
    hP hK hAmin hTmin hAcard hTcard hA hT hne
  have hresid : residual α β 0 = β := by
    change β - (0 : F) • α = β
    rw [zero_smul, sub_zero]
  rw [hresid] at hmain
  obtain ⟨τ, hατ, hboundτ⟩ :=
    Zpd.PaperM2.DepthFourLower.exists_support_runCoverBound_lt_seven_of_minimalDetected_card_four
      hAcard hAmin
  have hconfig' : Zpd.PaperM2.ProperZeroSplit.ZeroFourFiveConfigurationAt
      α β A T mu :=
    ⟨hAmin, hAcard, hTmin, hTcard, hAzero, hT, hmu, hinter⟩
  obtain ⟨hβτ, hTbound, hTodd, hTCbound, hTCodd⟩ :=
    Zpd.PaperM2.ProperZeroSplit.complementary_runCover_certificate_of_zeroFourFiveConfigurationAt
      hP hconfig' hατ hboundτ
  obtain ⟨Cs, Ds, σ, hαExp, hβExp, hβMin, hTisol, hTCisol,
    hασ, hβσ, hinter', hbound, hodd, hend, hcross, hCwit, hDwit⟩ := hmain
  have hστ : σ ≠ τ := by
    intro heq
    subst τ
    exact hβσ hβτ
  exact ⟨Cs, Ds, σ, hαExp, hβExp, hβMin, hTisol, hTCisol,
    hασ, hβσ, hinter', hbound, hodd, hend, hcross, hCwit, hDwit,
    τ, hστ, hατ, hβτ, hboundτ, hTbound, hTodd, hTCbound, hTCodd⟩

end Zpd.PaperM2.SimultaneousResidual
