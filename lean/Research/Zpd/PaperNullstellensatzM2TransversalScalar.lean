import Research.Zpd.PaperNullstellensatzM2MinimumTransversal
import Research.Zpd.PaperNullstellensatzM2ResidualRelationCertificate

/-!
# Scalar transport on minimum transversals

For two signed-cube expansions with the same common label matching, mate
exchange negates both block sums.  Their target/source ratio is therefore
preserved, rather than merely the detected status of the source.  Induction on
the exchange distance transports this ratio between any two minimum covers.

The partition-relation corollaries make the destination reference word
arbitrary and show that a residual which is undetected at one minimum cover is
undetected at every other minimum cover.  All results stay within one common
matching; no cross-matching cancellation or middle-connectivity assertion is
made.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.TransversalScalar

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltration
open Zpd.PaperM2.GlobalCubeSign
open Zpd.PaperM2.TwoCubePosition
open Zpd.PaperM2.TwoCubeConnectivity
open Zpd.PaperM2.StaircasePencil
open Zpd.PaperM2.CubeSurvival
open Zpd.PaperM2.MinimumTransversal
open Zpd.PaperM2.ResidualRelationCertificate
open Zpd.PaperM2.PartitionRelationSpace

universe u
variable {F : Type u} [Field F]

/-- Mate exchange preserves the exact target/source block-sum ratio.  The two
negative signs cancel, including when one or both block sums are zero. -/
lemma detectedScalar_map_swap_mul_edgePerm {m t : ℕ}
    (Cs Ds : List (CubeTerm F m t)) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    {a b : Fin m} (hp : {a, b} ∈ P) (hab : a ≠ b)
    {T : Finset (Fin m)} {τ : Equiv.Perm (Fin m)} {e : Edge m}
    (haT : a ∈ T) (hbT : b ∉ T)
    (hse : (τ e.pos = a ∧ τ e.succ = b) ∨
      (τ e.pos = b ∧ τ e.succ = a)) :
    detectedScalar (evalList Cs) T τ (evalList Ds) =
      detectedScalar (evalList Cs) (T.map (Equiv.swap a b).toEmbedding)
        (τ * edgePerm e) (evalList Ds) := by
  have hsource := partSum_evalList_map_swap_mul_edgePerm
    Cs hCs hp hab haT hbT hse
  have htarget := partSum_evalList_map_swap_mul_edgePerm
    Ds hDs hp hab haT hbT hse
  unfold detectedScalar
  change partSum (evalList Ds) T τ * (partSum (evalList Cs) T τ)⁻¹ =
    partSum (evalList Ds) (T.map (Equiv.swap a b).toEmbedding) (τ * edgePerm e) *
      (partSum (evalList Cs) (T.map (Equiv.swap a b).toEmbedding)
        (τ * edgePerm e))⁻¹
  rw [hsource, htarget, inv_neg]
  ring

/-- A nonzero source block has a mate-exchanged destination block on which the
source is nonzero and the exact target/source ratio is unchanged. -/
lemma exists_detectedScalar_map_swap {m t : ℕ}
    (Cs Ds : List (CubeTerm F m t)) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    {a b : Fin m} (hp : {a, b} ∈ P) (hab : a ≠ b)
    {T : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (haT : a ∈ T) (hbT : b ∉ T)
    (hσ : partSum (evalList Cs) T σ ≠ 0) :
    ∃ ρ : Equiv.Perm (Fin m),
      partSum (evalList Cs) (T.map (Equiv.swap a b).toEmbedding) ρ ≠ 0 ∧
      detectedScalar (evalList Cs) T σ (evalList Ds) =
        detectedScalar (evalList Cs) (T.map (Equiv.swap a b).toEmbedding) ρ
          (evalList Ds) := by
  obtain ⟨τ, hστ, hτ⟩ :=
    Zpd.PaperM2.MixedDepthCubes.exists_support_of_partSum_ne_zero hσ
  obtain ⟨e, hse⟩ := exists_edge_pair_of_evalList_apply_ne_zero
    Cs hCs hp hab hτ
  have hτsum : partSum (evalList Cs) T τ ≠ 0 := by
    have hcongr := partSum_congr (evalList Cs) hστ
    rwa [← hcongr]
  have hswap := partSum_evalList_map_swap_mul_edgePerm
    Cs hCs hp hab haT hbT hse
  rw [hswap] at hτsum
  refine ⟨τ * edgePerm e, neg_ne_zero.mp hτsum, ?_⟩
  have hratio := detectedScalar_map_swap_mul_edgePerm
    Cs Ds hCs hDs hp hab haT hbT hse
  have hsource := partSum_congr (evalList Cs) hστ
  have htarget := partSum_congr (evalList Ds) hστ
  unfold detectedScalar at hratio ⊢
  change partSum (evalList Ds) T σ * (partSum (evalList Cs) T σ)⁻¹ =
    partSum (evalList Ds) (T.map (Equiv.swap a b).toEmbedding) (τ * edgePerm e) *
      (partSum (evalList Cs) (T.map (Equiv.swap a b).toEmbedding)
        (τ * edgePerm e))⁻¹
  rw [hsource, htarget]
  exact hratio

/-- **Scalar transport on minimum transversals.**  Starting at any nonzero
source block over a minimum cover, every other minimum cover has a nonzero
source block with the same target/source ratio.  Zero cube coefficients and
internal cancellation are permitted. -/
theorem exists_detectedScalar_eq_of_common_matching_of_minimalCover {m t : ℕ}
    (Cs Ds : List (CubeTerm F m t)) {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum (evalList Cs) T σ ≠ 0) :
    ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) V ρ ≠ 0 ∧
      detectedScalar (evalList Cs) T σ (evalList Ds) =
        detectedScalar (evalList Cs) V ρ (evalList Ds) := by
  suffices Main : ∀ n : ℕ, ∀ A B : Finset (Fin m), (A \ B).card = n →
      A.card = P.card → B.card = P.card → PairCover P A → PairCover P B →
      ∀ σ : Equiv.Perm (Fin m), partSum (evalList Cs) A σ ≠ 0 →
        ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) B ρ ≠ 0 ∧
          detectedScalar (evalList Cs) A σ (evalList Ds) =
            detectedScalar (evalList Cs) B ρ (evalList Ds) by
    exact Main (T \ V).card T V rfl hTcard hVcard hT hV σ hσ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro A B hdist hAcard hBcard hA hB σ hσ
      by_cases hEq : A = B
      · subst B
        exact ⟨σ, hσ, rfl⟩
      have hnotSub : ¬ A ⊆ B := by
        intro hsub
        apply hEq
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hAcard, hBcard])
      obtain ⟨a, haA, haB⟩ := Finset.not_subset.mp hnotSub
      obtain ⟨b, hbB, hbA, hp, hAcover⟩ :=
        exists_mate_exchange_of_minimalCover hP hAcard hBcard hA hB haA haB
      let A' := insert b (A.erase a)
      have hab : a ≠ b := by
        intro hab
        subst b
        exact hbA haA
      have hswap : ∃ τ : Equiv.Perm (Fin m), partSum (evalList Cs) A' τ ≠ 0 ∧
          detectedScalar (evalList Cs) A σ (evalList Ds) =
            detectedScalar (evalList Cs) A' τ (evalList Ds) := by
        have h := exists_detectedScalar_map_swap Cs Ds hCs hDs hp hab haA hbA hσ
        rw [map_swap_eq_insert_erase haA hbA] at h
        exact h
      obtain ⟨τ, hτ, hratio⟩ := hswap
      have hstepCard : CardStep P.card (P.card + 1) A A' :=
        cardStep_erase_insert haA hbA hAcard (Nat.le_refl (P.card + 1))
      have hA'card : A'.card = P.card := hstepCard.2.1
      have hcloseSub : A' \ B ⊆ A \ B := by
        intro x hx
        have hxA' := (Finset.mem_sdiff.mp hx).1
        have hxNotB := (Finset.mem_sdiff.mp hx).2
        rcases Finset.mem_insert.mp hxA' with rfl | hxErase
        · exact (hxNotB hbB).elim
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hxErase, hxNotB⟩
      have haA' : a ∉ A' := by
        intro ha
        rcases Finset.mem_insert.mp ha with hba | haErase
        · apply hbA
          rw [← hba]
          exact haA
        · exact (Finset.mem_erase.mp haErase).1 rfl
      have haDiff : a ∈ A \ B := Finset.mem_sdiff.mpr ⟨haA, haB⟩
      have haNotDiff : a ∉ A' \ B := fun h => haA' (Finset.mem_sdiff.mp h).1
      have hstrict : A' \ B ⊂ A \ B :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hcloseSub, by
          intro heq
          apply haNotDiff
          rw [heq]
          exact haDiff⟩
      have hcloser : (A' \ B).card < (A \ B).card :=
        Finset.card_lt_card hstrict
      have hrec : ∃ ρ : Equiv.Perm (Fin m), partSum (evalList Cs) B ρ ≠ 0 ∧
          detectedScalar (evalList Cs) A' τ (evalList Ds) =
            detectedScalar (evalList Cs) B ρ (evalList Ds) := by
        apply ih (A' \ B).card ?_ A' B rfl hA'card hBcard hAcover hB τ hτ
        rw [← hdist]
        exact hcloser
      obtain ⟨ρ, hρ, hrecρ⟩ := hrec
      exact ⟨ρ, hρ, hratio.trans hrecρ⟩

/-- Under `PartitionProp`, scalar transport is independent of the destination
reference word: the local scalar functional takes the same value at every
allowed detecting minimum cover. -/
theorem localScalarOnTargets_evalList_eq_of_common_matching_of_minimalCover
    {m d t : ℕ} (Cs Ds : List (CubeTerm F m t))
    {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (hrel : PartitionProp (evalList Cs) (evalList Ds) d)
    (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    (hVd : V.card < d)
    {σ ρ : Equiv.Perm (Fin m)}
    (hσ : partSum (evalList Cs) T σ ≠ 0)
    (hρ : partSum (evalList Cs) V ρ ≠ 0) :
    localScalarOnTargets (evalList Cs) T σ ⟨evalList Ds, hrel⟩ =
      localScalarOnTargets (evalList Cs) V ρ ⟨evalList Ds, hrel⟩ := by
  obtain ⟨τ, hτ, hratio⟩ := exists_detectedScalar_eq_of_common_matching_of_minimalCover
    Cs Ds hCs hDs hP hTcard hVcard hT hV hσ
  have htransport :
      localScalarOnTargets (evalList Cs) T σ ⟨evalList Ds, hrel⟩ =
        localScalarOnTargets (evalList Cs) V τ ⟨evalList Ds, hrel⟩ := by
    exact hratio
  have hreference := localScalarOnTargets_eq_of_subset
    (d := d) (U := V) (V := V) (Finset.Subset.refl V) hVd hVd hτ hρ
    ⟨evalList Ds, hrel⟩
  exact htransport.trans hreference

/-- **Residual detection on minimum transversals.**  For any subtraction
scalar, the residual has the same detected status at every allowed minimum
cover, starting from one explicitly nonzero source block. -/
theorem detected_residual_iff_of_common_matching_of_minimalCover
    {m d t : ℕ} {α β : Equiv.Perm (Fin m) → F}
    (Cs Ds : List (CubeTerm F m t))
    (hα : α = evalList Cs) (hβ : β = evalList Ds)
    {P : Finset (Finset (Fin m))}
    (hCs : ∀ C ∈ Cs, cubePairs C.edges C.base = P)
    (hDs : ∀ D ∈ Ds, cubePairs D.edges D.base = P)
    (hrel : PartitionProp α β d) (lam : F)
    (hP : PairMatching P) {T V : Finset (Fin m)}
    (hTcard : T.card = P.card) (hVcard : V.card = P.card)
    (hT : PairCover P T) (hV : PairCover P V)
    (hTd : T.card < d) (hVd : V.card < d)
    {σ : Equiv.Perm (Fin m)} (hσ : partSum α T σ ≠ 0) :
    Detected (residual α β lam) T ↔ Detected (residual α β lam) V := by
  subst α
  subst β
  obtain ⟨ρ, hρ, hratio⟩ := exists_detectedScalar_eq_of_common_matching_of_minimalCover
    Cs Ds hCs hDs hP hTcard hVcard hT hV hσ
  have hsync :
      localScalarOnTargets (evalList Cs) T σ ⟨evalList Ds, hrel⟩ =
        localScalarOnTargets (evalList Cs) V ρ ⟨evalList Ds, hrel⟩ := hratio
  have hshiftT := localScalarOnTargets_residual hrel lam hσ
  have hshiftV := localScalarOnTargets_residual hrel lam hρ
  have hresidual : localScalarOnTargets (evalList Cs) T σ
      (residualTarget hrel lam) =
      localScalarOnTargets (evalList Cs) V ρ (residualTarget hrel lam) := by
    rw [hshiftT, hshiftV, hsync]
  rw [detected_residualTarget_iff_localScalar_ne_zero hrel lam hTd hσ,
    detected_residualTarget_iff_localScalar_ne_zero hrel lam hVd hρ, hresidual]

end Zpd.PaperM2.TransversalScalar
