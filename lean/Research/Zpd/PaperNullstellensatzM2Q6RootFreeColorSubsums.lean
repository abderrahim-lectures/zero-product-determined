import Research.Zpd.PaperNullstellensatzM2Q6OtherColorBlockGeometry
import Research.Zpd.PaperNullstellensatzM2Q6TransportedColorCancellation

/-!
# Root-free q=6 color sums and isolating double cosets

The sixteen-type other-color theorem finds support words of both non-root
colors in a nonzero root-free block.  This module retains the actual sums over
those colors.  The local scalar equation and the source block sum imply that
*both* aggregate color sums are nonzero, with an exact scalar-gap relation.

The standard seven-position run covers also give explicit double cosets on
which only one geometric color subsum occurs.  At a `V`-support word the
`V`-subsum is the nonzero source coefficient and the `R`-subsum is zero; at an
`R`-support word the roles reverse.  Consequently no universally vanishing
fixed color subsum can be used to exclude the q=6 configuration.  These are
intermediate coefficient and geometry results, not a tripartite exclusion.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6RootFreeColorSubsums

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.Q6OtherColorBlockGeometry
open Zpd.PaperM2.Q6TripartiteColorGeometry
open Zpd.PaperM2.Q6TransportedColorCancellation
open Zpd.PaperM2.Q6TransportedCertificate
open Zpd.PaperM2.Q6TransportedUniqueColor

universe u
variable {F : Type u} [Field F]

/-- The source sum over one pointwise ratio color in a fixed staircase block.
The filter retains every word in the block; the indicator selects the color
without discarding any cancellation inside that color. -/
noncomputable def blockColorSubsum {m : ℕ}
    (α β : Equiv.Perm (Fin m) → F) (T : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) (lam : F) : F :=
  (Finset.univ.filter (fun τ => SameBlock T σ τ)).sum
    (fun τ => if β τ = lam * α τ then α τ else 0)

/-- In a root-free three-color block, the source block sum is exactly the sum
of the two non-root color subsums. -/
theorem partSum_eq_two_blockColorSubsums_of_rootFree {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    {lam0 lamV lamR : F}
    (hcolors : ∀ τ, β τ = lam0 * α τ ∨ β τ = lamV * α τ ∨
      β τ = lamR * α τ)
    (hRneV : lamR ≠ lamV)
    {σ : Equiv.Perm (Fin m)}
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lam0 * α τ) :
    partSum α T σ = blockColorSubsum α β T σ lamV +
      blockColorSubsum α β T σ lamR := by
  unfold partSum blockColorSubsum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro τ hτ
  have hblock : SameBlock T σ τ := (Finset.mem_filter.mp hτ).2
  by_cases hα : α τ = 0
  · simp only [hα, mul_zero, ite_self, add_zero]
  · have hnroot := hfree τ hblock hα
    rcases hcolors τ with hroot | hV | hR
    · exact (hnroot hroot).elim
    · have hnotR : β τ ≠ lamR * α τ := by
        intro hbad
        have heq : lamV = lamR :=
          mul_right_cancel₀ hα (hV.symm.trans hbad)
        exact hRneV heq.symm
      rw [ite_eq_left hV, ite_eq_right hnotR, add_zero]
    · have hnotV : β τ ≠ lamV * α τ := by
        intro hbad
        have heq : lamV = lamR :=
          mul_right_cancel₀ hα (hbad.symm.trans hR)
        exact hRneV heq.symm
      rw [ite_eq_right hnotV, ite_eq_left hR, zero_add]

/-- The residual block sum is the scalar-gap combination of the two non-root
color subsums.  This is a direct pointwise sum calculation. -/
theorem partSum_residual_eq_two_blockColorSubsums_of_rootFree {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    {lam0 lamV lamR : F}
    (hcolors : ∀ τ, β τ = lam0 * α τ ∨ β τ = lamV * α τ ∨
      β τ = lamR * α τ)
    (hRneV : lamR ≠ lamV)
    {σ : Equiv.Perm (Fin m)}
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lam0 * α τ) :
    partSum (residual α β lam0) T σ =
      (lamV - lam0) * blockColorSubsum α β T σ lamV +
        (lamR - lam0) * blockColorSubsum α β T σ lamR := by
  rw [partSum_residual]
  unfold partSum blockColorSubsum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro τ hτ
  have hblock : SameBlock T σ τ := (Finset.mem_filter.mp hτ).2
  by_cases hα : α τ = 0
  · have hβ : β τ = 0 := by
      rcases hcolors τ with hroot | hV | hR
      · rw [hroot, hα, mul_zero]
      · rw [hV, hα, mul_zero]
      · rw [hR, hα, mul_zero]
    simp only [hα, hβ, mul_zero, sub_self, ite_self, add_zero]
  · have hnroot := hfree τ hblock hα
    rcases hcolors τ with hroot | hV | hR
    · exact (hnroot hroot).elim
    · have hnotR : β τ ≠ lamR * α τ := by
        intro hbad
        have heq : lamV = lamR :=
          mul_right_cancel₀ hα (hV.symm.trans hbad)
        exact hRneV heq.symm
      rw [ite_eq_left hV, ite_eq_right hnotR, hV, mul_zero, add_zero]
      ring
    · have hnotV : β τ ≠ lamV * α τ := by
        intro hbad
        have heq : lamV = lamR :=
          mul_right_cancel₀ hα (hbad.symm.trans hR)
        exact hRneV heq.symm
      rw [ite_eq_right hnotV, ite_eq_left hR, hR, mul_zero, zero_add]
      ring

/-- **Root-free aggregate nonvanishing.**  In a nonzero root-free block with
three pairwise distinct local scalars, neither non-root aggregate color sum
can vanish.  Their weighted sum vanishes, while their unweighted sum is the
nonzero source block sum. -/
theorem blockColorSubsums_ne_zero_of_rootFree {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    {lam0 lamV lamR : F}
    (hcolors : ∀ τ, β τ = lam0 * α τ ∨ β τ = lamV * α τ ∨
      β τ = lamR * α τ)
    (h0 : ∀ τ, partSum β T τ = lam0 * partSum α T τ)
    (h0neV : lam0 ≠ lamV) (h0neR : lam0 ≠ lamR) (hRneV : lamR ≠ lamV)
    {σ : Equiv.Perm (Fin m)} (hpart : partSum α T σ ≠ 0)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lam0 * α τ) :
    blockColorSubsum α β T σ lamV ≠ 0 ∧
      blockColorSubsum α β T σ lamR ≠ 0 ∧
      (lamV - lam0) * blockColorSubsum α β T σ lamV +
        (lamR - lam0) * blockColorSubsum α β T σ lamR = 0 ∧
      partSum α T σ = blockColorSubsum α β T σ lamV +
        blockColorSubsum α β T σ lamR := by
  have hsum := partSum_eq_two_blockColorSubsums_of_rootFree
    hcolors hRneV hfree
  have hres := partSum_residual_eq_two_blockColorSubsums_of_rootFree
    hcolors hRneV hfree
  have hreszero : partSum (residual α β lam0) T σ = 0 := by
    rw [partSum_residual, h0 σ]
    ring
  have hrel : (lamV - lam0) * blockColorSubsum α β T σ lamV +
      (lamR - lam0) * blockColorSubsum α β T σ lamR = 0 := by
    rw [← hres]
    exact hreszero
  have hgapV : lamV - lam0 ≠ 0 := sub_ne_zero.mpr h0neV.symm
  have hgapR : lamR - lam0 ≠ 0 := sub_ne_zero.mpr h0neR.symm
  have hVne : blockColorSubsum α β T σ lamV ≠ 0 := by
    intro hVzero
    rw [hVzero, mul_zero, zero_add] at hrel
    have hRzero : blockColorSubsum α β T σ lamR = 0 :=
      (mul_eq_zero.mp hrel).resolve_left hgapR
    rw [hVzero, hRzero, add_zero] at hsum
    exact hpart hsum
  have hRne : blockColorSubsum α β T σ lamR ≠ 0 := by
    intro hRzero
    rw [hRzero, mul_zero, add_zero] at hrel
    have hVzero : blockColorSubsum α β T σ lamV = 0 :=
      (mul_eq_zero.mp hrel).resolve_left hgapV
    rw [hVzero, hRzero, add_zero] at hsum
    exact hpart hsum
  exact ⟨hVne, hRne, hrel, hsum⟩

/-- A standard selected-position certificate gives run-cover cost seven.
The proof uses the canonical label/position connector, not another finite
color-pattern enumeration. -/
theorem runCoverBound_eq_seven_of_standard_indices
    (S : Finset (Fin 12)) (r : Fin 3) (color : Fin 12 → Fin 3)
    (hS : ∀ x, x ∈ S ↔ color x = r) (σ : Equiv.Perm (Fin 12))
    (hindices : runCoverIndices
      (List.ofFn (fun i => color (σ i))) r = standardOtherRunCover) :
    runCoverBound σ S = 7 := by
  have hlabels := runCoverLabels_eq_map_runCoverIndices S r color hS σ
  rw [hindices] at hlabels
  have hlen : (runCoverLabels S (List.ofFn σ) 0).length = 7 := by
    rw [hlabels]
    exact of_decide_eq_true rfl
  unfold runCoverBound
  rw [runCoverCost_eq_length, hlen]

/-- Every subgroup element of an isolating staircase block is the identity. -/
theorem eq_one_of_mem_blockSubgroup_of_isolates {m : ℕ}
    {U : Finset (Fin m)} {σ : Equiv.Perm (Fin m)}
    (hisol : Isolates U σ) {π : Equiv.Perm (Fin m)}
    (hπ : π ∈ blockSubgroup U σ) : π = 1 := by
  have hblock : SameBlock U σ (σ * π) :=
    (mem_blockSubgroup_iff U σ π).mp hπ
  have heq : σ * π = σ := hisol (σ * π) hblock
  apply mul_left_cancel (a := σ)
  simpa only [mul_one] using heq

/-- On an isolating label set, with both symmetrizers anchored at the isolated
word, a geometric transported color subsum collapses to one source block sum.
No color or partition hypothesis is needed for this group calculation. -/
theorem transportedColorSubsum_eq_of_isolates {m : ℕ}
    (α : Equiv.Perm (Fin m) → F) (S W : Finset (Fin m))
    (w : Equiv.Perm (Fin m)) (hisol : Isolates W w) :
    transportedColorSubsum α S W W w w w =
      if S ⊆ W then partSum α W w else 0 := by
  classical
  have hone : ∀ η : blockSubgroup W w, η = 1 := by
    intro η
    apply Subtype.ext
    exact eq_one_of_mem_blockSubgroup_of_isolates hisol η.property
  unfold transportedColorSubsum
  rw [Fintype.sum_eq_single (1 : blockSubgroup W w)]
  · change (if S ⊆ W.image ((w * (1 : Equiv.Perm (Fin m))⁻¹) * w⁻¹) then
      ((toPermAlgebra α) * blockSymmetrizer F W w).coeff
        (w * (1 : Equiv.Perm (Fin m))⁻¹) else 0) = _
    have hgroup : (w * (1 : Equiv.Perm (Fin m))⁻¹) * w⁻¹ = 1 := by
      group
    have honeWord : w * (1 : Equiv.Perm (Fin m))⁻¹ = w := by
      group
    have himage : W.image (1 : Equiv.Perm (Fin m)) = W := by
      exact Finset.image_id'
    rw [hgroup, honeWord, himage, coeff_mul_blockSymmetrizer_at_eq_partSum_image]
    have hww : w * w⁻¹ = (1 : Equiv.Perm (Fin m)) := by
      group
    rw [hww, himage]
  · intro η hne
    exact (hne (hone η)).elim

/-- At a `V`-admissible support word, its own run cover gives an explicit
double coset with nonzero `V`-subsum and zero `R`-subsum. -/
theorem transportedColorSubsums_of_otherColorVList
    {α : Equiv.Perm (Fin 12) → F} {T V : Finset (Fin 12)}
    (hVcard : V.card = 4) (hRcard : (T ∪ V)ᶜ.card = 4)
    (hdisj : Disjoint T V) (hVR : Disjoint V (T ∪ V)ᶜ)
    {σ : Equiv.Perm (Fin 12)} (_hα : α σ ≠ 0)
    (hVlist : OtherColorVList
      (List.ofFn (fun i => tripartiteColor T V (σ i)))) :
    transportedColorSubsum α V (runCoverSet σ V) (runCoverSet σ V) σ σ σ = α σ ∧
      transportedColorSubsum α (T ∪ V)ᶜ (runCoverSet σ V)
        (runCoverSet σ V) σ σ σ = 0 := by
  let color : Fin 12 → Fin 3 := tripartiteColor T V
  have hcolorV : ∀ x, x ∈ V ↔ color x = 1 :=
    mem_iff_tripartiteColor_eq_one hdisj
  have hbound : runCoverBound σ V = 7 :=
    runCoverBound_eq_seven_of_standard_indices V 1 color hcolorV σ
      (runCoverIndices_of_otherColorVList hVlist)
  have hisol : Isolates (runCoverSet σ V) σ :=
    isolates_of_positionCover (positionCover_runCoverSet σ V)
  have hVsub : V ⊆ runCoverSet σ V := subset_runCoverSet σ V
  have hWcard : (runCoverSet σ V).card < 8 := by
    have hle := card_runCoverSet_le σ V
    rw [hbound] at hle
    exact lt_of_le_of_lt hle (of_decide_eq_true rfl)
  have hRnot : ¬ (T ∪ V)ᶜ ⊆ runCoverSet σ V := by
    intro hRsub
    exact not_two_four_subsets_of_card_lt_eight hVcard hRcard hVR hWcard
      ⟨hVsub, hRsub⟩
  have hcollapseV := transportedColorSubsum_eq_of_isolates
    α V (runCoverSet σ V) σ hisol
  have hcollapseR := transportedColorSubsum_eq_of_isolates
    α (T ∪ V)ᶜ (runCoverSet σ V) σ hisol
  rw [ite_eq_left hVsub, partSum_of_singleton α hisol] at hcollapseV
  rw [ite_eq_right hRnot] at hcollapseR
  exact ⟨hcollapseV, hcollapseR⟩

/-- The symmetric calculation at an `R`-admissible support word. -/
theorem transportedColorSubsums_of_otherColorRList
    {α : Equiv.Perm (Fin 12) → F} {T V : Finset (Fin 12)}
    (hVcard : V.card = 4) (hRcard : (T ∪ V)ᶜ.card = 4)
    (hVR : Disjoint V (T ∪ V)ᶜ)
    {σ : Equiv.Perm (Fin 12)} (_hα : α σ ≠ 0)
    (hRlist : OtherColorRList
      (List.ofFn (fun i => tripartiteColor T V (σ i)))) :
    transportedColorSubsum α (T ∪ V)ᶜ (runCoverSet σ (T ∪ V)ᶜ)
        (runCoverSet σ (T ∪ V)ᶜ) σ σ σ = α σ ∧
      transportedColorSubsum α V (runCoverSet σ (T ∪ V)ᶜ)
        (runCoverSet σ (T ∪ V)ᶜ) σ σ σ = 0 := by
  let color : Fin 12 → Fin 3 := tripartiteColor T V
  have hcolorR : ∀ x, x ∈ (T ∪ V)ᶜ ↔ color x = 2 :=
    mem_compl_union_iff_tripartiteColor_eq_two_direct T V
  have hbound : runCoverBound σ (T ∪ V)ᶜ = 7 :=
    runCoverBound_eq_seven_of_standard_indices (T ∪ V)ᶜ 2 color hcolorR σ
      (runCoverIndices_of_otherColorRList hRlist)
  have hisol : Isolates (runCoverSet σ (T ∪ V)ᶜ) σ :=
    isolates_of_positionCover (positionCover_runCoverSet σ (T ∪ V)ᶜ)
  have hRsub : (T ∪ V)ᶜ ⊆ runCoverSet σ (T ∪ V)ᶜ :=
    subset_runCoverSet σ (T ∪ V)ᶜ
  have hWcard : (runCoverSet σ (T ∪ V)ᶜ).card < 8 := by
    have hle := card_runCoverSet_le σ (T ∪ V)ᶜ
    rw [hbound] at hle
    exact lt_of_le_of_lt hle (of_decide_eq_true rfl)
  have hVnot : ¬ V ⊆ runCoverSet σ (T ∪ V)ᶜ := by
    intro hVsub
    exact not_two_four_subsets_of_card_lt_eight hRcard hVcard hVR.symm hWcard
      ⟨hRsub, hVsub⟩
  have hcollapseR := transportedColorSubsum_eq_of_isolates
    α (T ∪ V)ᶜ (runCoverSet σ (T ∪ V)ᶜ) σ hisol
  have hcollapseV := transportedColorSubsum_eq_of_isolates
    α V (runCoverSet σ (T ∪ V)ᶜ) σ hisol
  rw [ite_eq_left hRsub, partSum_of_singleton α hisol] at hcollapseR
  rw [ite_eq_right hVnot] at hcollapseV
  exact ⟨hcollapseR, hcollapseV⟩

/-- **Canonical q=6 root-free coefficient normal form.**  The tripartite
pointwise color theorem turns the general aggregate argument into the exact
nonvanishing and scalar-gap statement on every nonzero root-free block. -/
theorem blockColorSubsums_ne_zero_of_rootFree_block_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    {T V : Finset (Fin 12)} {lamT lamV lamR : F}
    (hT : ∀ σ, partSum β T σ = lamT * partSum α T σ)
    (hV : ∀ σ, partSum β V σ = lamV * partSum α V σ)
    (hR : ∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (hunique : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ)
    {σ : Equiv.Perm (Fin 12)} (hpart : partSum α T σ ≠ 0)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ) :
    blockColorSubsum α β T σ lamV ≠ 0 ∧
      blockColorSubsum α β T σ lamR ≠ 0 ∧
      (lamV - lamT) * blockColorSubsum α β T σ lamV +
        (lamR - lamT) * blockColorSubsum α β T σ lamR = 0 ∧
      partSum α T σ = blockColorSubsum α β T σ lamV +
        blockColorSubsum α β T σ lamR := by
  have hcolors := Zpd.PaperM2.Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  exact blockColorSubsums_ne_zero_of_rootFree hcolors hT hne hRneT.symm
    hRneV hpart hfree

/-- **Paired one-color double cosets from a root-free q=6 block.**  The two
P149 support words supply their own standard run covers.  On the first cover
only the `V` geometric subsum occurs, and on the second only the `R` subsum
occurs.  Both retained source coefficients are nonzero.  This rules out a
universal fixed-color-vanishing continuation while preserving the possibility
of cancellation between different double-coset sums. -/
theorem exists_paired_oneColor_doubleCosets_of_rootFree_block_qSix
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
    {σ : Equiv.Perm (Fin 12)} (hpart : partSum α T σ ≠ 0)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ) :
    ∃ τV τR,
      SameBlock T σ τV ∧ SameBlock T σ τR ∧ α τV ≠ 0 ∧ α τR ≠ 0 ∧
      transportedColorSubsum α V (runCoverSet τV V) (runCoverSet τV V)
        τV τV τV = α τV ∧
      transportedColorSubsum α (T ∪ V)ᶜ (runCoverSet τV V)
        (runCoverSet τV V) τV τV τV = 0 ∧
      transportedColorSubsum α (T ∪ V)ᶜ (runCoverSet τR (T ∪ V)ᶜ)
        (runCoverSet τR (T ∪ V)ᶜ) τR τR τR = α τR ∧
      transportedColorSubsum α V (runCoverSet τR (T ∪ V)ᶜ)
        (runCoverSet τR (T ∪ V)ᶜ) τR τR τR = 0 := by
  obtain ⟨τV, τR, p, hblockV, hαV, hratioV, hblockR, hαR, hratioR,
    hptable, hpV, hpR, _hrunV, _hrunR⟩ :=
      exists_paired_otherColor_support_of_rootFree_block_qSix
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique hpart hfree
  have hVlistP : OtherColorVList p :=
    (otherColorVList_and_gaps_of_mem_otherColorVTable hptable).1
  have hVlist : OtherColorVList
      (List.ofFn (fun i => tripartiteColor T V (τV i))) := by
    rw [hpV]
    exact hVlistP
  have hRlist : OtherColorRList
      (List.ofFn (fun i => tripartiteColor T V (τR i))) := by
    rw [hpR]
    have hRtable : (colorGapsList
        (List.ofFn (fun i => tripartiteColor T V (τV i))) 0,
        p.map swapVR) ∈ otherColorRTable := by
      apply List.mem_map.mpr
      exact ⟨(colorGapsList
        (List.ofFn (fun i => tripartiteColor T V (τV i))) 0, p), hptable, rfl⟩
    exact (otherColorRList_and_gaps_of_mem_otherColorRTable hRtable).1
  obtain ⟨hCV, hCRzero⟩ := transportedColorSubsums_of_otherColorVList
    hVcard hRcard hdisj hVR hαV hVlist
  obtain ⟨hCR, hCVzero⟩ := transportedColorSubsums_of_otherColorRList
    hVcard hRcard hVR hαR hRlist
  exact ⟨τV, τR, hblockV, hblockR, hαV, hαR, hCV, hCRzero, hCR, hCVzero⟩

end Zpd.PaperM2.Q6RootFreeColorSubsums
