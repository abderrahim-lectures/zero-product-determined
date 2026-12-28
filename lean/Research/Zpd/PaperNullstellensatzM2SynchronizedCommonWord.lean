import Research.Zpd.PaperNullstellensatzM2SynchronizedBlocks
import Research.Zpd.PaperNullstellensatzM2AlternatingParity
import Research.Zpd.PaperNullstellensatzM2ResidualRunCover

/-!
# Simultaneous run-cover certificates for synchronized complement blocks

In the remaining `B.card = 4`, `W.card = 5` complement-bridge case, the word
isolated by `T` and its complement also supports the residual at the scalar of
`A`. Since `B` has that same scalar, both disjoint four-sets have equality in
the run-cover bound at this one word. We apply the canonical equality-case
construction to both sets and compare the resulting detected middle sets with
the opposite four-set. This is new unconditional structural information; it
is not a proof of global proportionality.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.SynchronizedCommonWord

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.DepthFourLower
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.MixedRankScalar
open Zpd.PaperM2.MixedRankExact
open Zpd.PaperM2.SupportedParityPath

variable {F : Type*} [Field F]

/-- At an even boundary, a nonzero residual at a detected four-set forces
exact run-cover cost `q + 2` and no odd gaps. No minimality hypothesis is
needed. -/
theorem runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
    {q : ℕ} {α β : Equiv.Perm (Fin (2 * q)) → F}
    {T : Finset (Fin (2 * q))} {lam : F} {σ : Equiv.Perm (Fin (2 * q))}
    (hP : PartitionProp α β (q + 2)) (hTdet : Detected α T)
    (hTcard : T.card = 4)
    (hT : ∀ τ, partSum β T τ = lam * partSum α T τ)
    (hσ : residual α β lam σ ≠ 0) :
    runCoverBound σ T = q + 2 ∧ oddGapCount T σ = 0 := by
  have hlower : q + 2 ≤ runCoverBound σ T :=
    Zpd.PaperM2.ResidualRunCover.le_runCoverBound_of_residual_apply_ne_zero
      hP hTdet hT hσ
  have hupper : runCoverBound σ T ≤ q + 2 := by
    have hparity := runCoverBound_le_parity σ T
    rw [hTcard] at hparity
    have harith : (2 * q + 4) / 2 = q + 2 := by omega
    rw [harith] at hparity
    exact hparity
  have hbound : runCoverBound σ T = q + 2 := Nat.le_antisymm hupper hlower
  have hoddLe : oddGapCount T σ + 4 ≤ 4 := by
    have hodd :=
      Zpd.PaperM2.RunGap.oddGapCount_add_four_le_card_of_residual_apply_ne_zero
        (q := q) hP hTdet hT hσ
    rw [hTcard] at hodd
    exact hodd
  have hodd : oddGapCount T σ = 0 := by omega
  exact ⟨hbound, hodd⟩

/-- A minimal detected four-set and an arbitrary detected five-set with
different local scalars meet in one or two labels. Intersection zero is
excluded by complement synchronization; intersection at least three gives an
allowed union and hence scalar equality. Minimality of the five-set is not
required. -/
theorem card_inter_eq_one_or_two_of_minimal_four_of_detected_five_of_scalar_ne
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) {A V : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hAcard : A.card = 4)
    (hVdet : Detected α V) (hVcard : V.card = 5)
    {lamA lamV : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hne : lamA ≠ lamV) :
    (A ∩ V).card = 1 ∨ (A ∩ V).card = 2 := by
  have hnonzero : (A ∩ V).card ≠ 0 := by
    intro hzero
    have hdisj : Disjoint A V := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp hzero)
    have heq : lamA = lamV := scalar_eq_of_disjoint_minimal_four
      hP hAmin hVdet hAcard hdisj hA hV
    exact hne heq
  have hle : (A ∩ V).card ≤ 2 := by
    by_contra hnot
    have hge : 3 ≤ (A ∩ V).card := by omega
    have hlarge : A.card < (A ∩ V).card + 2 := by
      rw [hAcard]
      have hclose : 4 < (A ∩ V).card + 2 := by omega
      exact hclose
    have heq : lamA = lamV :=
      Zpd.PaperM2.EvenBoundary.scalar_eq_of_inter_card_lt_even
        (q := 5) hP hAmin.1 hVdet hA hV hVcard hlarge
    exact hne heq
  have hpos : 1 ≤ (A ∩ V).card := Nat.pos_of_ne_zero hnonzero
  have hfinal : (A ∩ V).card = 1 ∨ (A ∩ V).card = 2 := by omega
  exact hfinal

/-- **Common-word two-block reduction in the self-dual complement case.**

Let `A,T` be unequal-scalar minimal detected sets of sizes four and five.
Suppose `B` is a minimal detected four-set with the scalar of `A`, and
`W ⊆ Tᶜ` has size five. Then `W = Tᶜ`, and at one word isolated by both `T`
and `W`, both `A` and `B` have exact run-cover cost seven and no odd gaps.
The two canonical equality-case constructions produce detected five-sets
`VA,VB`, detected by the residual at `lamA`, with scalars different from
`lamA`. Each `VA` meets `A` in two labels and `VB` meets `B` in two labels;
the cross intersections `B ∩ VA` and `A ∩ VB` each have one or two labels.

All conclusions are obtained from the stated configuration, with no extra
connectivity or existence premise. The theorem does not assert that the two
new scalars agree with each other or with `lamT`; that is the residual gap. -/
theorem exists_common_word_two_middle_reduction_of_complement_four_five
    {α β : Equiv.Perm (Fin 10) → F}
    (hP : PartitionProp α β 7) {A T B W : Finset (Fin 10)}
    (hAmin : MinimalDetected α A) (hTmin : MinimalDetected α T)
    (hBmin : MinimalDetected α B)
    (hAcard : A.card = 4) (hTcard : T.card = 5) (hBcard : B.card = 4)
    (hWC : W ⊆ Tᶜ) (hWcard : W.card = 5)
    {lamA lamT lamB : F}
    (hA : ∀ σ, partSum β A σ = lamA * partSum α A σ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hB : ∀ σ, partSum β B σ = lamB * partSum α B σ)
    (hBlam : lamB = lamA) (hne : lamA ≠ lamT) :
    ∃ (σ : Equiv.Perm (Fin 10)) (UA VA UB VB : Finset (Fin 10))
      (lamVA lamVB : F),
      α σ ≠ 0 ∧ residual α β lamA σ ≠ 0 ∧ W = Tᶜ ∧
      Isolates T σ ∧ Isolates W σ ∧
      (T = parityCover (q := 5) σ 0 ∨ T = parityCover (q := 5) σ 5) ∧
      runCoverBound σ A = 7 ∧ oddGapCount A σ = 0 ∧
      runCoverBound σ B = 7 ∧ oddGapCount B σ = 0 ∧
      A ⊆ UA ∧ Isolates UA σ ∧ UA.card = 7 ∧ VA ⊆ UA ∧ VA.card = 5 ∧
      Detected α VA ∧ Detected (residual α β lamA) VA ∧
      (∀ τ, partSum β VA τ = lamVA * partSum α VA τ) ∧ lamVA ≠ lamA ∧
      UA = A ∪ VA ∧ (A ∩ VA).card = 2 ∧
      B ⊆ UB ∧ Isolates UB σ ∧ UB.card = 7 ∧ VB ⊆ UB ∧ VB.card = 5 ∧
      Detected α VB ∧ Detected (residual α β lamA) VB ∧
      (∀ τ, partSum β VB τ = lamVB * partSum α VB τ) ∧ lamVB ≠ lamA ∧
      UB = B ∪ VB ∧ (B ∩ VB).card = 2 ∧
      ((B ∩ VA).card = 1 ∨ (B ∩ VA).card = 2) ∧
      ((A ∩ VB).card = 1 ∨ (A ∩ VB).card = 2) := by
  have hCcard : Tᶜ.card = 5 := by
    rw [Finset.card_compl, Fintype.card_fin, hTcard]
  have hWeq : W = Tᶜ := by
    apply Finset.eq_of_subset_of_card_le hWC
    rw [hCcard, hWcard]
  obtain ⟨σ, hTisol, hTCisol, hTsum, hTCsum, hend⟩ :=
    Zpd.PaperM2.AlternatingParity.exists_isolates_compl_parityEndpoint_of_minimalDetected_balanced
      (q := 5) (α := α) (T := T) hTcard hTmin
  have hασ : α σ ≠ 0 := by
    rw [partSum_of_singleton α hTisol] at hTsum
    exact hTsum
  have hβσ : β σ = lamT * α σ := by
    have heq := hT σ
    rw [partSum_of_singleton β hTisol, partSum_of_singleton α hTisol] at heq
    exact heq
  have hres : residual α β lamA σ ≠ 0 := by
    change β σ - lamA * α σ ≠ 0
    rw [hβσ]
    apply sub_ne_zero.mpr
    intro heq
    have hcancel : lamT = lamA := mul_right_cancel₀ hασ heq
    exact hne hcancel.symm
  have hArun := runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
    (q := 5) hP hAmin.1 hAcard hA hres
  have hB' : ∀ τ, partSum β B τ = lamA * partSum α B τ := by
    intro τ
    rw [← hBlam]
    exact hB τ
  have hBrun := runCover_eq_and_oddGap_eq_zero_of_residual_ne_zero_of_card_four
    (q := 5) hP hBmin.1 hBcard hB' hres
  obtain ⟨UA, VA, lamVA, hAUA, hUAisol, hUAcard, hVAUA, hVAcard,
    hVAdet, hVAres, hVA, hVAne, hUAunion, hAVAinter⟩ :=
    Zpd.PaperM2.ResidualRunCover.exists_isolating_union_of_residual_apply_ne_zero_of_runCoverBound_eq
      (q := 5) hP hAmin.1 hA hres hArun.1
  obtain ⟨UB, VB, lamVB, hBUB, hUBisol, hUBcard, hVBUB, hVBcard,
    hVBdet, hVBres, hVB, hVBne, hUBunion, hBVBinter⟩ :=
    Zpd.PaperM2.ResidualRunCover.exists_isolating_union_of_residual_apply_ne_zero_of_runCoverBound_eq
      (q := 5) hP hBmin.1 hB' hres hBrun.1
  have hAVA : (A ∩ VA).card = 2 := by
    rw [hAcard] at hAVAinter
    have hclose : (A ∩ VA).card = 2 := by omega
    exact hclose
  have hBVB : (B ∩ VB).card = 2 := by
    rw [hBcard] at hBVBinter
    have hclose : (B ∩ VB).card = 2 := by omega
    exact hclose
  have hBneVA : lamB ≠ lamVA := by
    intro heq
    have hVAeq : lamVA = lamA := heq.symm.trans hBlam
    exact hVAne hVAeq
  have hcrossA := card_inter_eq_one_or_two_of_minimal_four_of_detected_five_of_scalar_ne
    hP hBmin hBcard hVAdet hVAcard hB hVA hBneVA
  have hcrossB := card_inter_eq_one_or_two_of_minimal_four_of_detected_five_of_scalar_ne
    hP hAmin hAcard hVBdet hVBcard hA hVB hVBne.symm
  have hWisol : Isolates W σ := by
    rw [hWeq]
    exact hTCisol
  exact ⟨σ, UA, VA, UB, VB, lamVA, lamVB, hασ, hres, hWeq,
    hTisol, hWisol, hend, hArun.1, hArun.2, hBrun.1, hBrun.2,
    hAUA, hUAisol, hUAcard, hVAUA, hVAcard, hVAdet, hVAres, hVA, hVAne,
    hUAunion, hAVA, hBUB, hUBisol, hUBcard, hVBUB, hVBcard, hVBdet, hVBres,
    hVB, hVBne, hUBunion, hBVB, hcrossA, hcrossB⟩

end Zpd.PaperM2.SynchronizedCommonWord
