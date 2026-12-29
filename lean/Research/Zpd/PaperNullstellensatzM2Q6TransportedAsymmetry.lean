import Research.Zpd.PaperNullstellensatzM2Q6TransportedInvolution

/-!
# Exact transported asymmetry on q=6 root-free blocks

The transported involution exchanges the two non-root ratio predicates, but
its action on coefficients need not be trivial.  This module retains the
coefficient difference on every supported `R`-word.  Its block sum is exactly
the difference of the two ratio sums.  Consequently the aggregate asymmetry
is zero exactly when the three local scalars satisfy the scalar identity from
P150.  If that identity fails, an actual supported asymmetric mate pair is
produced; no coefficient-symmetry premise is introduced.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6TransportedAsymmetry

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.Q6TripartiteColorGeometry
open Zpd.PaperM2.Q6OtherColorBlockGeometry
open Zpd.PaperM2.Q6TransportedInvolution

universe u
variable {F : Type u} [Field F]

/-- Compare an `R`-ratio summand with the transported `V`-ratio summand at
its mate.  Both supported and one-sided (orphan) contributions are retained. -/
noncomputable def transportedAsymmetry
    (α β : Equiv.Perm (Fin 12) → F) (lamV lamR : F)
    (σ ξ τ : Equiv.Perm (Fin 12)) : F :=
  ratioTerm α β lamR τ -
    ratioTerm α β lamV (transportedBlockInvolution σ ξ τ)

/-- Sum of the transported ratio-summand differences over one staircase block. -/
noncomputable def blockTransportedAsymmetry
    (α β : Equiv.Perm (Fin 12) → F) (lamV lamR : F) (T : Finset (Fin 12))
    (σ ξ : Equiv.Perm (Fin 12)) : F :=
  ∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ),
    transportedAsymmetry α β lamV lamR σ ξ τ

/-- Reindexing a block involution computes the exact aggregate transported
asymmetry.  Unlike P150's symmetric-color theorem, neither coefficient nor
support invariance is assumed; one-sided contributions remain in the sums. -/
theorem blockTransportedAsymmetry_eq_ratioSum_sub
    {α β : Equiv.Perm (Fin 12) → F} {T : Finset (Fin 12)}
    (σ ξ : Equiv.Perm (Fin 12)) (lamV lamR : F)
    (hξblock : SameBlock T σ (σ * ξ)) (hξ : ξ * ξ = 1) :
    blockTransportedAsymmetry α β lamV lamR T σ ξ =
      blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ := by
  let B := Finset.univ.filter (fun τ => SameBlock T σ τ)
  change (∑ τ ∈ B, (ratioTerm α β lamR τ -
    ratioTerm α β lamV (transportedBlockInvolution σ ξ τ))) = _
  calc
    (∑ τ ∈ B, (ratioTerm α β lamR τ -
        ratioTerm α β lamV (transportedBlockInvolution σ ξ τ))) =
        (∑ τ ∈ B, ratioTerm α β lamR τ) -
          ∑ τ ∈ B, ratioTerm α β lamV (transportedBlockInvolution σ ξ τ) := by
      rw [Finset.sum_sub_distrib]
    _ = (∑ τ ∈ B, ratioTerm α β lamR τ) -
        ∑ τ ∈ B, ratioTerm α β lamV τ := by
      rw [← sum_block_eq_sum_transportedBlockInvolution σ ξ hξblock hξ
        (ratioTerm α β lamV)]
    _ = blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ := by
      rfl

/-- The two root-free block equations combine into a scalar-defect formula.
This is a field calculation, with both input equations retained explicitly. -/
theorem ratioSum_sub_mul_eq_scalarDefect_mul_partSum {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    {lamT lamV lamR : F} (σ : Equiv.Perm (Fin m))
    (hsum : partSum α T σ =
      blockRatioSum α β lamV T σ + blockRatioSum α β lamR T σ)
    (hrel : (lamV - lamT) * blockRatioSum α β lamV T σ +
      (lamR - lamT) * blockRatioSum α β lamR T σ = 0) :
    (lamV - lamR) *
        (blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ) =
      (lamV + lamR - 2 * lamT) * partSum α T σ := by
  calc
    (lamV - lamR) *
        (blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ) =
        (lamV + lamR - 2 * lamT) *
          (blockRatioSum α β lamV T σ + blockRatioSum α β lamR T σ) -
        2 * ((lamV - lamT) * blockRatioSum α β lamV T σ +
          (lamR - lamT) * blockRatioSum α β lamR T σ) := by ring
    _ = (lamV + lamR - 2 * lamT) * partSum α T σ := by
      rw [← hsum, hrel, mul_zero, sub_zero]

/-- **Exact transported-asymmetry identity on a root-free block.**
The scalar gap `lamV - lamR` times the aggregate transported asymmetry is
the scalar defect times the source block sum.  The involution only reindexes
the sum; no coefficient or support symmetry is used. -/
theorem scalarDefect_mul_blockTransportedAsymmetry_of_rootFree
    {α β : Equiv.Perm (Fin 12) → F} {T : Finset (Fin 12)}
    {lamT lamV lamR : F} {σ ξ : Equiv.Perm (Fin 12)}
    (hξblock : SameBlock T σ (σ * ξ)) (hξ : ξ * ξ = 1)
    (hcolors : ∀ τ, β τ = lamT * α τ ∨ β τ = lamV * α τ ∨
      β τ = lamR * α τ)
    (hT : partSum β T σ = lamT * partSum α T σ)
    (hRneV : lamR ≠ lamV)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ) :
    (lamV - lamR) * blockTransportedAsymmetry α β lamV lamR T σ ξ =
      (lamV + lamR - 2 * lamT) * partSum α T σ := by
  have hasym := blockTransportedAsymmetry_eq_ratioSum_sub
    (α := α) (β := β) σ ξ lamV lamR hξblock hξ
  have hdecomp := partSum_eq_two_blockRatioSums_of_rootFree σ hcolors hfree hRneV
  have hrel : (lamV - lamT) * blockRatioSum α β lamV T σ +
      (lamR - lamT) * blockRatioSum α β lamR T σ = 0 := by
    calc
      (lamV - lamT) * blockRatioSum α β lamV T σ +
          (lamR - lamT) * blockRatioSum α β lamR T σ =
          (lamV * blockRatioSum α β lamV T σ +
            lamR * blockRatioSum α β lamR T σ) -
          lamT * (blockRatioSum α β lamV T σ + blockRatioSum α β lamR T σ) := by
        ring
      _ = partSum β T σ - lamT * partSum α T σ := by
        rw [← hdecomp.2, ← hdecomp.1]
      _ = 0 := by
        rw [hT]
        ring
  have hid := ratioSum_sub_mul_eq_scalarDefect_mul_partSum σ hdecomp.1 hrel
  rw [← hasym] at hid
  exact hid

/-- **Scalar identity or an individual transported asymmetry at q=6.**
The conclusion is not merely aggregate: failure of the scalar identity
produces a particular word in the given root-free block whose transported
ratio-summand difference is nonzero. -/
theorem scalarIdentity_or_exists_transportedAsymmetry_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hTmin : MinimalDetected α T) (hVmin : MinimalDetected α V)
    (hRmin : MinimalDetected α (T ∪ V)ᶜ)
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hdisj : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {σ : Equiv.Perm (Fin 12)} {g : List ℕ} {p : List (Fin 3)}
    (hp : List.ofFn (fun i => tripartiteColor T V (σ i)) = p)
    (hmem : (g, p) ∈ otherColorVTable)
    (hpart : partSum α T σ ≠ 0)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ) :
    lamV + lamR = 2 * lamT ∨
      ∃ τ, SameBlock T σ τ ∧
        SameBlock T σ (transportedBlockInvolution σ
          (otherColorPositionInvolution p) τ) ∧
        transportedAsymmetry α β lamV lamR σ
          (otherColorPositionInvolution p) τ ≠ 0 ∧
        α τ ≠ α (transportedBlockInvolution σ
          (otherColorPositionInvolution p) τ) ∧
        ((α τ ≠ 0 ∧ (β τ = lamV * α τ ∨ β τ = lamR * α τ)) ∨
          (α (transportedBlockInvolution σ (otherColorPositionInvolution p) τ) ≠ 0 ∧
            (β (transportedBlockInvolution σ (otherColorPositionInvolution p) τ) =
                lamV * α (transportedBlockInvolution σ
                  (otherColorPositionInvolution p) τ) ∨
              β (transportedBlockInvolution σ (otherColorPositionInvolution p) τ) =
                lamR * α (transportedBlockInvolution σ
                  (otherColorPositionInvolution p) τ)))) := by
  let ξ := otherColorPositionInvolution p
  have hTcolor : ∀ x, x ∈ T ↔ tripartiteColor T V x = 0 :=
    mem_iff_tripartiteColor_eq_zero T V
  have hξblock : SameBlock T σ (σ * ξ) := by
    dsimp only [ξ]
    exact sameBlock_otherColorPositionInvolution (tripartiteColor T V)
      hTcolor σ hp hmem
  have hξtwo : ξ * ξ = 1 := by
    dsimp only [ξ]
    exact otherColorPositionInvolution_involutive hmem
  have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  have hξcolor : ∀ i, tripartiteColor T V (σ (ξ i)) =
      swapVR (tripartiteColor T V (σ i)) := by
    dsimp only [ξ]
    exact color_otherColorPositionInvolution σ hp hmem
  have hzero_of_coeff_eq : ∀ τ, SameBlock T σ τ →
      α τ = α (transportedBlockInvolution σ ξ τ) →
      transportedAsymmetry α β lamV lamR σ ξ τ = 0 := by
    intro τ hτ heq
    by_cases hα : α τ = 0
    · have hαmate : α (transportedBlockInvolution σ ξ τ) = 0 := by
        rw [← heq]
        exact hα
      have hRfalse : ¬ (α τ ≠ 0 ∧ β τ = lamR * α τ) :=
        fun h => h.1 hα
      have hVfalse : ¬ (α (transportedBlockInvolution σ ξ τ) ≠ 0 ∧
          β (transportedBlockInvolution σ ξ τ) =
            lamV * α (transportedBlockInvolution σ ξ τ)) :=
        fun h => h.1 hαmate
      unfold transportedAsymmetry ratioTerm
      rw [ite_eq_right hRfalse, ite_eq_right hVfalse, sub_self]
    · have hαmate : α (transportedBlockInvolution σ ξ τ) ≠ 0 := by
        rw [← heq]
        exact hα
      rcases hcolors τ with hroot | hratioV | hratioR
      · exact (hfree τ hτ hα hroot).elim
      · have hlistV := otherColorVList_of_ratioV_qSix hP hTmin hVmin hRmin
          hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
          hunique hα hratioV
        have hlistRmate := otherColorRList_transportedBlockInvolution
          σ ξ hξcolor τ hlistV
        have hratioRmate := ratioR_of_otherColorRList_qSix hP hTmin hVmin hRmin
          hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
          hunique (transportedBlockInvolution σ ξ τ) hlistRmate
        have hRfalse : ¬ (α τ ≠ 0 ∧ β τ = lamR * α τ) := by
          intro hRτ
          have hscalar : lamV = lamR :=
            mul_right_cancel₀ hα (hratioV.symm.trans hRτ.2)
          exact hRneV hscalar.symm
        have hVfalse : ¬ (α (transportedBlockInvolution σ ξ τ) ≠ 0 ∧
            β (transportedBlockInvolution σ ξ τ) =
              lamV * α (transportedBlockInvolution σ ξ τ)) := by
          intro hVmate
          have hscalar : lamR = lamV :=
            mul_right_cancel₀ hαmate (hratioRmate.symm.trans hVmate.2)
          exact hRneV hscalar
        unfold transportedAsymmetry ratioTerm
        rw [ite_eq_right hRfalse, ite_eq_right hVfalse, sub_self]
      · have hlistR := otherColorRList_of_ratioR_qSix hP hTmin hVmin hRmin
          hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
          hunique hα hratioR
        have hlistVmate := otherColorVList_transportedBlockInvolution
          σ ξ hξcolor τ hlistR
        have hratioVmate := ratioV_of_otherColorVList_qSix hP hTmin hVmin hRmin
          hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
          hunique (transportedBlockInvolution σ ξ τ) hlistVmate
        have hRτ : α τ ≠ 0 ∧ β τ = lamR * α τ := ⟨hα, hratioR⟩
        have hVmate : α (transportedBlockInvolution σ ξ τ) ≠ 0 ∧
            β (transportedBlockInvolution σ ξ τ) =
              lamV * α (transportedBlockInvolution σ ξ τ) :=
          ⟨hαmate, hratioVmate⟩
        unfold transportedAsymmetry ratioTerm
        rw [ite_eq_left hRτ, ite_eq_left hVmate, ← heq, sub_self]
  have hid := scalarDefect_mul_blockTransportedAsymmetry_of_rootFree
    hξblock hξtwo hcolors (hT σ) hRneV hfree
  by_cases hscalar : lamV + lamR = 2 * lamT
  · exact Or.inl hscalar
  · right
    have hdefect : lamV + lamR - 2 * lamT ≠ 0 := sub_ne_zero.mpr hscalar
    have hD : blockTransportedAsymmetry α β lamV lamR T σ ξ ≠ 0 := by
      intro hzero
      have hprod : (lamV - lamR) *
          blockTransportedAsymmetry α β lamV lamR T σ ξ ≠ 0 := by
        rw [hid]
        exact mul_ne_zero hdefect hpart
      apply hprod
      rw [hzero, mul_zero]
    have hex : ∃ τ, SameBlock T σ τ ∧
        transportedAsymmetry α β lamV lamR σ ξ τ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hD
      unfold blockTransportedAsymmetry
      apply Finset.sum_eq_zero
      intro τ hτ
      exact hnone τ (Finset.mem_filter.mp hτ).2
    obtain ⟨τ, hτ, hasym⟩ := hex
    have hmateblock : SameBlock T σ (transportedBlockInvolution σ ξ τ) :=
      sameBlock_transportedBlockInvolution σ ξ τ hξblock hτ
    have hcoeff : α τ ≠ α (transportedBlockInvolution σ ξ τ) := by
      intro heq
      exact hasym (hzero_of_coeff_eq τ hτ heq)
    have hsupp : α τ ≠ 0 ∨ α (transportedBlockInvolution σ ξ τ) ≠ 0 := by
      by_cases hατ : α τ ≠ 0
      · exact Or.inl hατ
      · right
        intro hαmate
        apply hasym
        have hRfalse : ¬ (α τ ≠ 0 ∧ β τ = lamR * α τ) :=
          fun h => hατ h.1
        have hVfalse : ¬ (α (transportedBlockInvolution σ ξ τ) ≠ 0 ∧
            β (transportedBlockInvolution σ ξ τ) =
              lamV * α (transportedBlockInvolution σ ξ τ)) :=
          fun h => h.1 hαmate
        unfold transportedAsymmetry ratioTerm
        rw [ite_eq_right hRfalse, ite_eq_right hVfalse, sub_self]
    refine ⟨τ, hτ, hmateblock, hasym, hcoeff, ?_⟩
    rcases hsupp with hτsupp | hmatesupp
    · left
      refine ⟨hτsupp, ?_⟩
      rcases hcolors τ with hroot | hratioV | hratioR
      · exact (hfree τ hτ hτsupp hroot).elim
      · exact Or.inl hratioV
      · exact Or.inr hratioR
    · right
      refine ⟨hmatesupp, ?_⟩
      rcases hcolors (transportedBlockInvolution σ ξ τ) with
        hroot | hratioV | hratioR
      · exact (hfree (transportedBlockInvolution σ ξ τ) hmateblock
          hmatesupp hroot).elim
      · exact Or.inl hratioV
      · exact Or.inr hratioR

end Zpd.PaperM2.Q6TransportedAsymmetry
