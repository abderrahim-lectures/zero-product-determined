import Research.Zpd.PaperNullstellensatzM2Q6TransportedColorCancellation
import Research.Zpd.PaperNullstellensatzM2Q6OtherColorBlockGeometry

/-!
# Transported involutions on the q=6 other-color blocks

The sixteen other-color patterns have an involution inside the root-block
stabilizer. Unlike a bare bijection of color words, this involution also acts
on coefficient vectors. We make the resulting transported coefficient sums
explicit, and separately record a two-word obstruction showing that pairing
alone does not imply aggregate noncancellation.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6TransportedInvolution

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.Q6TripartiteColorGeometry
open Zpd.PaperM2.Q6OtherColorBlockGeometry

/-- Read a color at one of the twelve positions, using color zero outside the
supplied list. Every list to which the main specification applies has length
exactly twelve. -/
def patternAt (p : List (Fin 3)) (i : Fin 12) : Fin 3 :=
  (p[i.val]?).getD 0

/-- The root-color positions of a pattern. -/
def rootPositions (p : List (Fin 3)) : Finset (Fin 12) :=
  Finset.univ.filter (fun i => patternAt p i = 0)

/-- The mate of position one. Which adjacent position is used is determined
by the first root gap. -/
def firstMate (p : List (Fin 3)) : Fin 12 :=
  if patternAt p 0 = 0 then 2 else 0

/-- The mate of position four, determined by the second root gap. -/
def secondMate (p : List (Fin 3)) : Fin 12 :=
  if patternAt p 3 = 0 then 5 else 3

/-- The mate of position seven, determined by the third root gap. -/
def thirdMate (p : List (Fin 3)) : Fin 12 :=
  if patternAt p 6 = 0 then 8 else 6

/-- The mate of position ten, determined by the last root gap. -/
def fourthMate (p : List (Fin 3)) : Fin 12 :=
  if patternAt p 9 = 0 then 11 else 9

/-- Four disjoint transpositions implement the color exchange. The same
parametric formula covers all sixteen table entries. -/
def otherColorPositionInvolution (p : List (Fin 3)) : Equiv.Perm (Fin 12) :=
  Equiv.swap 1 (firstMate p) * Equiv.swap 4 (secondMate p) *
    Equiv.swap 7 (thirdMate p) * Equiv.swap 10 (fourthMate p)

/-- The exact finite specification: the position map is an involution, it
exchanges colors one and two while fixing color zero, and it preserves the
root staircase block at the identity. -/
theorem otherColorPositionInvolution_spec :
    ∀ x ∈ otherColorVTable,
      let p := x.2
      let ξ := otherColorPositionInvolution p
      ξ * ξ = 1 ∧
      (∀ i, patternAt p (ξ i) = swapVR (patternAt p i)) := by
  exact of_decide_eq_true rfl

/-- Root-block preservation is checked separately so that the computational
`before` counters are fully exposed to kernel reduction. -/
theorem otherColorPositionInvolution_sameBlock :
    ∀ x ∈ otherColorVTable,
      SameBlock (rootPositions x.2) 1 (otherColorPositionInvolution x.2) := by
  unfold SameBlock before
  exact of_decide_eq_true rfl

/-- Pointwise evaluation agrees with `patternAt` for a twelve-entry `ofFn`
color word. -/
theorem patternAt_eq_of_ofFn_eq {color : Fin 12 → Fin 3} {p : List (Fin 3)}
    (hp : List.ofFn color = p) (i : Fin 12) : patternAt p i = color i := by
  unfold patternAt
  rw [← hp]
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]

/-- The inverse image of the root labels is exactly the computational root
position set of the color pattern. -/
theorem rootImage_eq_rootPositions {T : Finset (Fin 12)}
    (color : Fin 12 → Fin 3) (hT : ∀ x, x ∈ T ↔ color x = 0)
    (σ : Equiv.Perm (Fin 12)) {p : List (Fin 3)}
    (hp : List.ofFn (fun i => color (σ i)) = p) :
    T.image (σ⁻¹ : Equiv.Perm (Fin 12)) = rootPositions p := by
  ext i
  simp only [Finset.mem_image, rootPositions, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hxT, rfl⟩
    have hcolor : color (σ (σ⁻¹ x)) = 0 := by
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (hT x).mp hxT
    rw [patternAt_eq_of_ofFn_eq hp]
    exact hcolor
  · intro hi
    refine ⟨σ i, ?_, σ.symm_apply_apply i⟩
    apply (hT (σ i)).mpr
    rw [← patternAt_eq_of_ofFn_eq hp]
    exact hi

/-- Transport the finite stabilizer certificate from the identity to an
arbitrary word having the displayed root color pattern. -/
theorem sameBlock_otherColorPositionInvolution {T : Finset (Fin 12)}
    (color : Fin 12 → Fin 3) (hT : ∀ x, x ∈ T ↔ color x = 0)
    (σ : Equiv.Perm (Fin 12)) {g : List ℕ} {p : List (Fin 3)}
    (hp : List.ofFn (fun i => color (σ i)) = p)
    (hmem : (g, p) ∈ otherColorVTable) :
    SameBlock T σ (σ * otherColorPositionInvolution p) := by
  have hcanonical := otherColorPositionInvolution_sameBlock (g, p) hmem
  have hroot := rootImage_eq_rootPositions color hT σ hp
  rw [← hroot] at hcanonical
  have htransport := (Zpd.PaperM2.SeparatorTransport.sameBlock_relabel_iff
    σ 1 (otherColorPositionInvolution p) (T.image (σ⁻¹ : Equiv.Perm (Fin 12)))).mpr
      hcanonical
  have himage : (T.image (σ⁻¹ : Equiv.Perm (Fin 12))).image σ = T := by
    simpa only [Equiv.Perm.inv_def, Equiv.symm_symm] using
      (Zpd.PaperM2.SeparatorTransport.image_image_symm σ.symm T)
  rw [himage, mul_one] at htransport
  exact htransport

/-- The transported involution exchanges the two non-root colors at every
position of every word, after conjugating it to the current anchor. -/
theorem color_otherColorPositionInvolution {color : Fin 12 → Fin 3}
    (σ : Equiv.Perm (Fin 12)) {g : List ℕ} {p : List (Fin 3)}
    (hp : List.ofFn (fun i => color (σ i)) = p)
    (hmem : (g, p) ∈ otherColorVTable) (i : Fin 12) :
    color (σ (otherColorPositionInvolution p i)) =
      swapVR (color (σ i)) := by
  have hspec := otherColorPositionInvolution_spec (g, p) hmem
  have hi := hspec.2 i
  rw [patternAt_eq_of_ofFn_eq hp, patternAt_eq_of_ofFn_eq hp] at hi
  exact hi

/-- The finite position map really is involutive. -/
theorem otherColorPositionInvolution_involutive {g : List ℕ} {p : List (Fin 3)}
    (hmem : (g, p) ∈ otherColorVTable) :
    otherColorPositionInvolution p * otherColorPositionInvolution p = 1 := by
  exact (otherColorPositionInvolution_spec (g, p) hmem).1

/-- Conjugate the position involution to an arbitrary anchor and let it act on
permutation words. This is not right multiplication by `ξ`; conjugation is
what makes the color-swap formula hold at every word. -/
def transportedBlockInvolution (σ ξ τ : Equiv.Perm (Fin 12)) :
    Equiv.Perm (Fin 12) := σ * ξ * σ⁻¹ * τ

/-- The conjugated action swaps colors at every position of every word. -/
theorem color_transportedBlockInvolution {color : Fin 12 → Fin 3}
    (σ ξ : Equiv.Perm (Fin 12))
    (hξ : ∀ i, color (σ (ξ i)) = swapVR (color (σ i)))
    (τ : Equiv.Perm (Fin 12)) (i : Fin 12) :
    color (transportedBlockInvolution σ ξ τ i) = swapVR (color (τ i)) := by
  have hi := hξ (σ⁻¹ (τ i))
  simpa only [transportedBlockInvolution, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hi

/-- Squaring the position map to one makes the conjugated word action an
involution on the full symmetric group. -/
theorem transportedBlockInvolution_involutive (σ ξ : Equiv.Perm (Fin 12))
    (hξ : ξ * ξ = 1) : Function.Involutive (transportedBlockInvolution σ ξ) := by
  intro τ
  unfold transportedBlockInvolution
  calc
    σ * ξ * σ⁻¹ * (σ * ξ * σ⁻¹ * τ) = σ * (ξ * ξ) * σ⁻¹ * τ := by group
    _ = σ * 1 * σ⁻¹ * τ := by rw [hξ]
    _ = τ := by group

/-- The conjugated action preserves the root staircase block whenever the
position map belongs to that block's stabilizer. -/
theorem sameBlock_transportedBlockInvolution {T : Finset (Fin 12)}
    (σ ξ τ : Equiv.Perm (Fin 12))
    (hξblock : SameBlock T σ (σ * ξ)) (hτblock : SameBlock T σ τ) :
    SameBlock T σ (transportedBlockInvolution σ ξ τ) := by
  have hξmem : ξ ∈ Zpd.PaperM2.GroupAlgebra.blockSubgroup T σ :=
    (Zpd.PaperM2.GroupAlgebra.mem_blockSubgroup_iff T σ ξ).mpr hξblock
  have hτmem : σ⁻¹ * τ ∈ Zpd.PaperM2.GroupAlgebra.blockSubgroup T σ :=
    (Zpd.PaperM2.GroupAlgebra.sameBlock_iff_mem_blockSubgroup T σ τ).mp hτblock
  have hprod := mul_mem hξmem hτmem
  have hblock := (Zpd.PaperM2.GroupAlgebra.mem_blockSubgroup_iff
    T σ (ξ * (σ⁻¹ * τ))).mp hprod
  have hword : σ * (ξ * (σ⁻¹ * τ)) = transportedBlockInvolution σ ξ τ := by
    unfold transportedBlockInvolution
    group
  rw [← hword]
  exact hblock

/-- Color words at a word and at its transported mate differ exactly by
`swapVR`. -/
theorem colorWord_transportedBlockInvolution {color : Fin 12 → Fin 3}
    (σ ξ : Equiv.Perm (Fin 12))
    (hξ : ∀ i, color (σ (ξ i)) = swapVR (color (σ i)))
    (τ : Equiv.Perm (Fin 12)) :
    List.ofFn (fun i => color (transportedBlockInvolution σ ξ τ i)) =
      (List.ofFn (fun i => color (τ i))).map swapVR := by
  rw [List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext i
  exact color_transportedBlockInvolution σ ξ hξ τ i

/-- Even complementary gaps are incompatible with the root normal form:
the latter has an odd gap of length one at each end. -/
theorem not_evenColorGapsList_rootGapNormalList (w : List (Fin 3)) (r : Fin 3)
    (heven : EvenColorGapsList w r) (hroot : RootGapNormalList w r) : False := by
  have hmem : 1 ∈ colorGapsList w r := by
    unfold RootGapNormalList at hroot
    rw [hroot]
    exact List.mem_cons_self
  have hmod := heven 1 hmem
  have hone : (1 : ℕ) % 2 ≠ 0 := of_decide_eq_false rfl
  exact hone hmod

/-- The symmetric direction of the existing color-swap theorem. -/
theorem otherColorRList_map_swapVR_of_otherColorVList {w : List (Fin 3)}
    (hw : OtherColorVList w) : OtherColorRList (w.map swapVR) := by
  obtain ⟨hlen, hbal, heven0, heven2, hroot⟩ := hw
  refine ⟨?_, balancedColorList_map_swapVR hbal,
    evenColorGapsList_map_swapVR_zero heven0,
    evenColorGapsList_map_swapVR_two heven2, ?_⟩
  · exact (length_map_swapVR w).trans hlen
  · unfold RootGapNormalList
    rw [colorGapsList_map_swapVR_two]
    exact hroot

universe u
variable {F : Type u} [Field F]

/-- An exact color-two pattern forces the third pointwise scalar. The other
ratio alternatives contradict parity, while source-zero implies target-zero
by source-range support inclusion. -/
theorem ratioR_of_otherColorRList_qSix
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
    (τ : Equiv.Perm (Fin 12))
    (hlist : OtherColorRList (List.ofFn (fun i => tripartiteColor T V (τ i)))) :
    β τ = lamR * α τ := by
  by_cases hα : α τ = 0
  · have hβ : β τ = 0 :=
      Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hP hα
    calc
      β τ = 0 := hβ
      _ = lamR * α τ := by rw [hα, mul_zero]
  · have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
      hP hT hV hR hunique τ
    rcases hcolors with hratioT | hratioV | hratioR
    · exfalso
      have hroot := gapVector_and_isolates_compl_of_ratio_qSix
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique hα hratioT
      have hnormal := rootGapNormalList_of_gapVector 0 (tripartiteColor T V)
        (mem_iff_tripartiteColor_eq_zero T V) τ hTcard hroot.1
      exact not_evenColorGapsList_rootGapNormalList _ 0 hlist.2.2.1 hnormal
    · exfalso
      have hVlist := otherColorVList_of_ratioV_qSix hP hTmin hVmin hRmin
        hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
        hunique hα hratioV
      exact not_evenColorGapsList_rootGapNormalList _ 2 hVlist.2.2.2.1 hlist.2.2.2.2
    · exact hratioR

/-- The color-one analogue of `ratioR_of_otherColorRList_qSix`. -/
theorem ratioV_of_otherColorVList_qSix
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
    (τ : Equiv.Perm (Fin 12))
    (hlist : OtherColorVList (List.ofFn (fun i => tripartiteColor T V (τ i)))) :
    β τ = lamV * α τ := by
  by_cases hα : α τ = 0
  · have hβ : β τ = 0 :=
      Zpd.PaperM2.TranspositionSync.support_subset_of_partitionProp_source
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) hP hα
    calc
      β τ = 0 := hβ
      _ = lamV * α τ := by rw [hα, mul_zero]
  · have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
      hP hT hV hR hunique τ
    rcases hcolors with hratioT | hratioV | hratioR
    · exfalso
      have hroot := gapVector_and_isolates_compl_of_ratio_qSix
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique hα hratioT
      have hnormal := rootGapNormalList_of_gapVector 0 (tripartiteColor T V)
        (mem_iff_tripartiteColor_eq_zero T V) τ hTcard hroot.1
      exact not_evenColorGapsList_rootGapNormalList _ 0 hlist.2.2.1 hnormal
    · exact hratioV
    · exfalso
      have hRlist := otherColorRList_of_ratioR_qSix hP hTmin hVmin hRmin
        hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
        hunique hα hratioR
      exact not_evenColorGapsList_rootGapNormalList _ 1 hRlist.2.2.2.1 hlist.2.2.2.2

/-- The transported mate of a color-one admissible word is color-two
admissible. -/
theorem otherColorRList_transportedBlockInvolution {color : Fin 12 → Fin 3}
    (σ ξ : Equiv.Perm (Fin 12))
    (hξ : ∀ i, color (σ (ξ i)) = swapVR (color (σ i)))
    (τ : Equiv.Perm (Fin 12))
    (hlist : OtherColorVList (List.ofFn (fun i => color (τ i)))) :
    OtherColorRList
      (List.ofFn (fun i => color (transportedBlockInvolution σ ξ τ i))) := by
  rw [colorWord_transportedBlockInvolution σ ξ hξ]
  exact otherColorRList_map_swapVR_of_otherColorVList hlist

/-- The transported mate of a color-two admissible word is color-one
admissible. -/
theorem otherColorVList_transportedBlockInvolution {color : Fin 12 → Fin 3}
    (σ ξ : Equiv.Perm (Fin 12))
    (hξ : ∀ i, color (σ (ξ i)) = swapVR (color (σ i)))
    (τ : Equiv.Perm (Fin 12))
    (hlist : OtherColorRList (List.ofFn (fun i => color (τ i)))) :
    OtherColorVList
      (List.ofFn (fun i => color (transportedBlockInvolution σ ξ τ i))) := by
  rw [colorWord_transportedBlockInvolution σ ξ hξ]
  exact otherColorVList_map_swapVR_of_otherColorRList hlist

/-- Reindex any staircase-block sum by a block-preserving involution. The
coefficient at the transported word is kept on the right-hand side. -/
theorem sum_block_eq_sum_transportedBlockInvolution {A : Type*} [AddCommGroup A]
    {T : Finset (Fin 12)} (σ ξ : Equiv.Perm (Fin 12))
    (hξblock : SameBlock T σ (σ * ξ)) (hξ : ξ * ξ = 1)
    (f : Equiv.Perm (Fin 12) → A) :
    (∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ), f τ) =
      ∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ),
        f (transportedBlockInvolution σ ξ τ) := by
  let J := transportedBlockInvolution σ ξ
  let B := Finset.univ.filter (fun τ => SameBlock T σ τ)
  have hJ : Function.Involutive J := transportedBlockInvolution_involutive σ ξ hξ
  let e : Equiv.Perm (Fin 12) ↪ Equiv.Perm (Fin 12) := ⟨J, hJ.injective⟩
  have hset : B.map e = B := by
    ext ρ
    simp only [Finset.mem_map, B, e, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact sameBlock_transportedBlockInvolution σ ξ τ hξblock hτ
    · intro hρ
      refine ⟨J ρ, sameBlock_transportedBlockInvolution σ ξ ρ hξblock hρ, ?_⟩
      exact hJ ρ
  change (∑ τ ∈ B, f τ) = ∑ τ ∈ B, f (J τ)
  calc
    (∑ τ ∈ B, f τ) = ∑ τ ∈ B.map e, f τ := by rw [hset]
    _ = ∑ τ ∈ B, f (J τ) := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro τ _hτ
      rfl

/-- One supported summand of a prescribed pointwise ratio. Requiring the
source coefficient to be nonzero prevents a zero word from belonging to every
color. -/
noncomputable def ratioTerm {m : ℕ} (α β : Equiv.Perm (Fin m) → F)
    (lam : F) (τ : Equiv.Perm (Fin m)) : F :=
  if α τ ≠ 0 ∧ β τ = lam * α τ then α τ else 0

/-- Sum of the supported words of one ratio in a staircase block. -/
noncomputable def blockRatioSum {m : ℕ} (α β : Equiv.Perm (Fin m) → F)
    (lam : F) (T : Finset (Fin m)) (σ : Equiv.Perm (Fin m)) : F :=
  ∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ), ratioTerm α β lam τ

/-- Pointwise two-color decomposition on a root-free block. -/
theorem coeff_eq_two_ratioTerms_of_rootFree {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    {lamT lamV lamR : F} (σ τ : Equiv.Perm (Fin m))
    (hblock : SameBlock T σ τ)
    (hcolors : ∀ ξ, β ξ = lamT * α ξ ∨ β ξ = lamV * α ξ ∨ β ξ = lamR * α ξ)
    (hfree : ∀ ξ, SameBlock T σ ξ → α ξ ≠ 0 → β ξ ≠ lamT * α ξ)
    (hRneV : lamR ≠ lamV) :
    α τ = ratioTerm α β lamV τ + ratioTerm α β lamR τ ∧
      β τ = lamV * ratioTerm α β lamV τ + lamR * ratioTerm α β lamR τ := by
  by_cases hα : α τ = 0
  · have hβ : β τ = 0 := by
      rcases hcolors τ with hroot | hV | hR
      · rw [hroot, hα, mul_zero]
      · rw [hV, hα, mul_zero]
      · rw [hR, hα, mul_zero]
    have hVfalse : ¬ (α τ ≠ 0 ∧ β τ = lamV * α τ) := fun h => h.1 hα
    have hRfalse : ¬ (α τ ≠ 0 ∧ β τ = lamR * α τ) := fun h => h.1 hα
    unfold ratioTerm
    rw [ite_eq_right hVfalse, ite_eq_right hRfalse, hα, hβ]
    constructor <;> ring
  · have hnroot := hfree τ hblock hα
    rcases hcolors τ with hroot | hratioV | hratioR
    · exact (hnroot hroot).elim
    · have hV : α τ ≠ 0 ∧ β τ = lamV * α τ := ⟨hα, hratioV⟩
      have hRfalse : ¬ (α τ ≠ 0 ∧ β τ = lamR * α τ) := by
        intro hR
        have heq : lamV = lamR := mul_right_cancel₀ hα (hratioV.symm.trans hR.2)
        exact hRneV heq.symm
      unfold ratioTerm
      rw [ite_eq_left hV, ite_eq_right hRfalse]
      constructor
      · ring
      · rw [hratioV]
        ring
    · have hR : α τ ≠ 0 ∧ β τ = lamR * α τ := ⟨hα, hratioR⟩
      have hVfalse : ¬ (α τ ≠ 0 ∧ β τ = lamV * α τ) := by
        intro hV
        have heq : lamR = lamV := mul_right_cancel₀ hα (hratioR.symm.trans hV.2)
        exact hRneV heq
      unfold ratioTerm
      rw [ite_eq_left hR, ite_eq_right hVfalse]
      constructor
      · ring
      · rw [hratioR]
        ring

/-- Exact source and target decompositions into the two supported-ratio
subsums of a root-free block. -/
theorem partSum_eq_two_blockRatioSums_of_rootFree {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    {lamT lamV lamR : F} (σ : Equiv.Perm (Fin m))
    (hcolors : ∀ ξ, β ξ = lamT * α ξ ∨ β ξ = lamV * α ξ ∨ β ξ = lamR * α ξ)
    (hfree : ∀ ξ, SameBlock T σ ξ → α ξ ≠ 0 → β ξ ≠ lamT * α ξ)
    (hRneV : lamR ≠ lamV) :
    partSum α T σ = blockRatioSum α β lamV T σ + blockRatioSum α β lamR T σ ∧
      partSum β T σ = lamV * blockRatioSum α β lamV T σ +
        lamR * blockRatioSum α β lamR T σ := by
  constructor
  · unfold partSum blockRatioSum
    calc
      (∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ), α τ) =
          ∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ),
            (ratioTerm α β lamV τ + ratioTerm α β lamR τ) := by
        apply Finset.sum_congr rfl
        intro τ hτ
        exact (coeff_eq_two_ratioTerms_of_rootFree σ τ
          (Finset.mem_filter.mp hτ).2 hcolors hfree hRneV).1
      _ = (∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ), ratioTerm α β lamV τ) +
          ∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ), ratioTerm α β lamR τ := by
        rw [Finset.sum_add_distrib]
  · unfold partSum blockRatioSum
    calc
      (∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ), β τ) =
          ∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ),
            (lamV * ratioTerm α β lamV τ + lamR * ratioTerm α β lamR τ) := by
        apply Finset.sum_congr rfl
        intro τ hτ
        exact (coeff_eq_two_ratioTerms_of_rootFree σ τ
          (Finset.mem_filter.mp hτ).2 hcolors hfree hRneV).2
      _ = lamV * (∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ),
            ratioTerm α β lamV τ) +
          lamR * (∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ),
            ratioTerm α β lamR τ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- If coefficients are invariant under the block involution and it exchanges
the two supported-ratio predicates, then the two color subsums are equal. -/
theorem blockRatioSum_eq_of_transportedInvolution
    {α β : Equiv.Perm (Fin 12) → F} {T : Finset (Fin 12)}
    (σ ξ : Equiv.Perm (Fin 12)) (lamV lamR : F)
    (hξblock : SameBlock T σ (σ * ξ)) (hξ : ξ * ξ = 1)
    (hcoeff : ∀ τ, SameBlock T σ τ →
      α (transportedBlockInvolution σ ξ τ) = α τ)
    (hswap : ∀ τ, SameBlock T σ τ →
      ((α (transportedBlockInvolution σ ξ τ) ≠ 0 ∧
        β (transportedBlockInvolution σ ξ τ) =
          lamV * α (transportedBlockInvolution σ ξ τ)) ↔
       (α τ ≠ 0 ∧ β τ = lamR * α τ))) :
    blockRatioSum α β lamV T σ = blockRatioSum α β lamR T σ := by
  unfold blockRatioSum
  calc
    (∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ), ratioTerm α β lamV τ) =
        ∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ),
          ratioTerm α β lamV (transportedBlockInvolution σ ξ τ) :=
      sum_block_eq_sum_transportedBlockInvolution σ ξ hξblock hξ _
    _ = ∑ τ ∈ Finset.univ.filter (fun τ => SameBlock T σ τ), ratioTerm α β lamR τ := by
      apply Finset.sum_congr rfl
      intro τ hτ
      have hblock := (Finset.mem_filter.mp hτ).2
      by_cases hV : α (transportedBlockInvolution σ ξ τ) ≠ 0 ∧
          β (transportedBlockInvolution σ ξ τ) =
            lamV * α (transportedBlockInvolution σ ξ τ)
      · have hR := (hswap τ hblock).mp hV
        unfold ratioTerm
        rw [ite_eq_left hV, ite_eq_left hR]
        exact hcoeff τ hblock
      · have hR : ¬ (α τ ≠ 0 ∧ β τ = lamR * α τ) :=
          fun h => hV ((hswap τ hblock).mpr h)
        unfold ratioTerm
        rw [ite_eq_right hV, ite_eq_right hR]

/-- **Symmetric transported-involutions identity at q=6.** On a nonzero
root-free block, invariance of the source coefficients under the geometric
color-swap involution identifies the two color subsums. The root scalar then
forces the displayed arithmetic relation. No such conclusion is made without
`hcoeff`; the next section constructs non-symmetric cancelling pairs. -/
theorem scalar_sum_eq_two_root_of_symm_transportedInvolution_qSix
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
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ)
    (hcoeff : ∀ τ, SameBlock T σ τ →
      α (transportedBlockInvolution σ (otherColorPositionInvolution p) τ) = α τ) :
    lamV + lamR = 2 * lamT := by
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
  have hξcolor : ∀ i, tripartiteColor T V (σ (ξ i)) =
      swapVR (tripartiteColor T V (σ i)) := by
    dsimp only [ξ]
    exact color_otherColorPositionInvolution σ hp hmem
  have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  have hswap : ∀ τ, SameBlock T σ τ →
      ((α (transportedBlockInvolution σ ξ τ) ≠ 0 ∧
        β (transportedBlockInvolution σ ξ τ) =
          lamV * α (transportedBlockInvolution σ ξ τ)) ↔
       (α τ ≠ 0 ∧ β τ = lamR * α τ)) := by
    intro τ hτ
    constructor
    · intro hVmate
      have hlistVmate := otherColorVList_of_ratioV_qSix hP hTmin hVmin hRmin
        hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
        hunique hVmate.1 hVmate.2
      have hlistRdouble := otherColorRList_transportedBlockInvolution
        σ ξ hξcolor (transportedBlockInvolution σ ξ τ) hlistVmate
      have hdouble : transportedBlockInvolution σ ξ
          (transportedBlockInvolution σ ξ τ) = τ :=
        transportedBlockInvolution_involutive σ ξ hξtwo τ
      rw [hdouble] at hlistRdouble
      have hratioR := ratioR_of_otherColorRList_qSix hP hTmin hVmin hRmin
        hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
        hunique τ hlistRdouble
      have hα : α τ ≠ 0 := by
        intro hzero
        exact hVmate.1 ((hcoeff τ hτ).trans hzero)
      exact ⟨hα, hratioR⟩
    · intro hRτ
      have hlistR := otherColorRList_of_ratioR_qSix hP hTmin hVmin hRmin
        hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
        hunique hRτ.1 hRτ.2
      have hlistVmate := otherColorVList_transportedBlockInvolution
        σ ξ hξcolor τ hlistR
      have hratioVmate := ratioV_of_otherColorVList_qSix hP hTmin hVmin hRmin
        hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
        hunique (transportedBlockInvolution σ ξ τ) hlistVmate
      have hαmate : α (transportedBlockInvolution σ ξ τ) ≠ 0 := by
        intro hzero
        exact hRτ.1 ((hcoeff τ hτ).symm.trans hzero)
      exact ⟨hαmate, hratioVmate⟩
  have hsums : blockRatioSum α β lamV T σ = blockRatioSum α β lamR T σ := by
    exact blockRatioSum_eq_of_transportedInvolution σ ξ lamV lamR
      hξblock hξtwo hcoeff hswap
  have hdecomp := partSum_eq_two_blockRatioSums_of_rootFree σ hcolors hfree hRneV
  let S := blockRatioSum α β lamV T σ
  have hαsum : partSum α T σ = S + S := by
    rw [hdecomp.1, ← hsums]
  have hβsum : partSum β T σ = lamV * S + lamR * S := by
    rw [hdecomp.2, ← hsums]
  have heq : lamV * S + lamR * S = lamT * (S + S) := by
    rw [← hβsum, hT σ, hαsum]
  have hS : S ≠ 0 := by
    intro hzero
    apply hpart
    rw [hαsum, hzero]
    ring
  have hprod : (lamV + lamR - 2 * lamT) * S = 0 := by
    calc
      (lamV + lamR - 2 * lamT) * S =
          (lamV * S + lamR * S) - lamT * (S + S) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  have hfactor : lamV + lamR - 2 * lamT = 0 :=
    (mul_eq_zero.mp hprod).resolve_right hS
  exact sub_eq_zero.mp hfactor

/-- If only two words can support a coefficient vector, its block sum is the
sum of those two coefficients. -/
theorem partSum_eq_pair_of_support {m : ℕ} {α : Equiv.Perm (Fin m) → F}
    {T : Finset (Fin m)} {σ a b : Equiv.Perm (Fin m)}
    (hab : a ≠ b) (ha : SameBlock T σ a) (hb : SameBlock T σ b)
    (hsupport : ∀ τ, α τ ≠ 0 → τ = a ∨ τ = b) :
    partSum α T σ = α a + α b := by
  let B := Finset.univ.filter (fun τ => SameBlock T σ τ)
  have hsub : ({a, b} : Finset (Equiv.Perm (Fin m))) ⊆ B := by
    intro τ hτ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  have hsum := Finset.sum_subset (f := α) hsub (fun τ hτ hnot => by
    by_contra hne
    rcases hsupport τ hne with rfl | rfl
    · exact hnot (Finset.mem_insert_self _ _)
    · exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  change (∑ τ ∈ B, α τ) = α a + α b
  rw [← hsum]
  exact Finset.sum_pair hab

/-- The canonical root positions and the two other color classes. -/
def obstructionT : Finset (Fin 12) := {0, 3, 6, 9}
def obstructionV : Finset (Fin 12) := {1, 4, 7, 10}

/-- The canonical color-one pattern and its position involution. -/
def obstructionPattern : List (Fin 3) := [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
def obstructionXi : Equiv.Perm (Fin 12) := otherColorPositionInvolution obstructionPattern

/-- The canonical pattern is the first entry of the sixteen-type table. -/
theorem obstructionPattern_mem :
    (([0, 2, 2, 2, 2] : List ℕ), obstructionPattern) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

/-- The two displayed words share the canonical root block. -/
theorem obstruction_sameBlock : SameBlock obstructionT 1 obstructionXi := by
  have h := otherColorPositionInvolution_sameBlock _ obstructionPattern_mem
  unfold SameBlock before at h ⊢
  exact of_decide_eq_true rfl

/-- The identity and its mate are distinct. -/
theorem obstructionXi_ne_one : obstructionXi ≠ 1 := by
  intro h
  have happ := congrArg (fun ξ : Equiv.Perm (Fin 12) => ξ (1 : Fin 12)) h
  exact (of_decide_eq_false rfl) happ

/-- The identity has the canonical color-one word. -/
theorem obstruction_colorWord_one :
    List.ofFn (fun i => tripartiteColor obstructionT obstructionV
      ((1 : Equiv.Perm (Fin 12)) i)) = obstructionPattern := by
  exact of_decide_eq_true rfl

/-- The position involution has the paired color-two word. -/
theorem obstruction_colorWord_xi :
    List.ofFn (fun i => tripartiteColor obstructionT obstructionV (obstructionXi i)) =
      obstructionPattern.map swapVR := by
  exact of_decide_eq_true rfl

/-- The two source coefficients are the two scalar gaps, with opposite signs
on the paired words. -/
noncomputable def obstructionAlpha (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12)) : F :=
  if τ = 1 then lamR - lamT else if τ = obstructionXi then -(lamV - lamT) else 0

/-- The target uses `lamV` on the first word and `lamR` on its mate. -/
noncomputable def obstructionBeta (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12)) : F :=
  if τ = 1 then lamV * (lamR - lamT)
    else if τ = obstructionXi then lamR * (-(lamV - lamT)) else 0

/-- Support of the explicit source. -/
theorem obstructionAlpha_support (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12)) (hτ : obstructionAlpha lamT lamV lamR τ ≠ 0) :
    τ = 1 ∨ τ = obstructionXi := by
  by_cases hone : τ = 1
  · exact Or.inl hone
  · by_cases hxi : τ = obstructionXi
    · exact Or.inr hxi
    · unfold obstructionAlpha at hτ
      rw [ite_eq_right hone, ite_eq_right hxi] at hτ
      exact (hτ rfl).elim

/-- Support of the explicit target. -/
theorem obstructionBeta_support (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12)) (hτ : obstructionBeta lamT lamV lamR τ ≠ 0) :
    τ = 1 ∨ τ = obstructionXi := by
  by_cases hone : τ = 1
  · exact Or.inl hone
  · by_cases hxi : τ = obstructionXi
    · exact Or.inr hxi
    · unfold obstructionBeta at hτ
      rw [ite_eq_right hone, ite_eq_right hxi] at hτ
      exact (hτ rfl).elim

/-- Exact source block sum of the two-word model. -/
theorem partSum_obstructionAlpha (lamT lamV lamR : F) :
    partSum (obstructionAlpha lamT lamV lamR) obstructionT 1 = lamR - lamV := by
  have hne : (1 : Equiv.Perm (Fin 12)) ≠ obstructionXi := obstructionXi_ne_one.symm
  rw [partSum_eq_pair_of_support hne (sameBlock_refl _ _) obstruction_sameBlock
    (obstructionAlpha_support lamT lamV lamR)]
  unfold obstructionAlpha
  rw [ite_eq_left rfl, ite_eq_right obstructionXi_ne_one, ite_eq_left rfl]
  ring

/-- Exact target block sum of the two-word model. -/
theorem partSum_obstructionBeta (lamT lamV lamR : F) :
    partSum (obstructionBeta lamT lamV lamR) obstructionT 1 =
      lamV * (lamR - lamT) - lamR * (lamV - lamT) := by
  have hne : (1 : Equiv.Perm (Fin 12)) ≠ obstructionXi := obstructionXi_ne_one.symm
  rw [partSum_eq_pair_of_support hne (sameBlock_refl _ _) obstruction_sameBlock
    (obstructionBeta_support lamT lamV lamR)]
  unfold obstructionBeta
  rw [ite_eq_left rfl, ite_eq_right obstructionXi_ne_one, ite_eq_left rfl]
  ring

/-- The residual coefficients at the two mates. -/
theorem residual_obstruction_one (lamT lamV lamR : F) :
    residual (obstructionAlpha lamT lamV lamR) (obstructionBeta lamT lamV lamR)
      lamT 1 = (lamV - lamT) * (lamR - lamT) := by
  unfold Zpd.PaperM2.PartitionKernel.residual
  change obstructionBeta lamT lamV lamR 1 -
    lamT * obstructionAlpha lamT lamV lamR 1 = _
  unfold obstructionAlpha obstructionBeta
  rw [ite_eq_left rfl, ite_eq_left rfl]
  ring

/-- The mate residual has the opposite gap order and remains nonzero whenever
the three scalars are distinct. -/
theorem residual_obstruction_xi (lamT lamV lamR : F) :
    residual (obstructionAlpha lamT lamV lamR) (obstructionBeta lamT lamV lamR)
      lamT obstructionXi = -(lamV - lamT) * (lamR - lamT) := by
  unfold Zpd.PaperM2.PartitionKernel.residual
  change obstructionBeta lamT lamV lamR obstructionXi -
    lamT * obstructionAlpha lamT lamV lamR obstructionXi = _
  unfold obstructionAlpha obstructionBeta
  rw [ite_eq_right obstructionXi_ne_one, ite_eq_left rfl,
    ite_eq_right obstructionXi_ne_one, ite_eq_left rfl]
  ring

/-- **Sharp two-word q=6 obstruction.** The canonical paired words support
nonzero `V`- and `R`-residual coefficients, the root block is nonzero, yet its
aggregate residual vanishes. Thus the exact pairing and the root scalar do not
imply aggregate noncancellation. This is a block-local obstruction: no global
`PartitionProp` or tripartite-minimality assertion is included. -/
theorem twoWord_qSix_cancellation_obstruction
    {lamT lamV lamR : F} (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT)
    (hRneV : lamR ≠ lamV) :
    SameBlock obstructionT 1 obstructionXi ∧
      OtherColorVList (List.ofFn (fun i => tripartiteColor obstructionT obstructionV
        ((1 : Equiv.Perm (Fin 12)) i))) ∧
      OtherColorRList (List.ofFn (fun i => tripartiteColor obstructionT obstructionV
        (obstructionXi i))) ∧
      partSum (obstructionAlpha lamT lamV lamR) obstructionT 1 ≠ 0 ∧
      (∀ τ, SameBlock obstructionT 1 τ →
        obstructionAlpha lamT lamV lamR τ ≠ 0 →
        obstructionBeta lamT lamV lamR τ ≠
          lamT * obstructionAlpha lamT lamV lamR τ) ∧
      partSum (obstructionBeta lamT lamV lamR) obstructionT 1 =
        lamT * partSum (obstructionAlpha lamT lamV lamR) obstructionT 1 ∧
      partSum (residual (obstructionAlpha lamT lamV lamR)
        (obstructionBeta lamT lamV lamR) lamT) obstructionT 1 = 0 ∧
      residual (obstructionAlpha lamT lamV lamR) (obstructionBeta lamT lamV lamR)
        lamT 1 ≠ 0 ∧
      residual (obstructionAlpha lamT lamV lamR) (obstructionBeta lamT lamV lamR)
        lamT obstructionXi ≠ 0 := by
  refine ⟨obstruction_sameBlock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [obstruction_colorWord_one]
    exact otherColorVList_canonical
  · rw [obstruction_colorWord_xi]
    exact otherColorRList_canonical
  · rw [partSum_obstructionAlpha]
    exact sub_ne_zero.mpr hRneV
  · intro τ _hτ hα
    rcases obstructionAlpha_support lamT lamV lamR τ hα with rfl | rfl
    · unfold obstructionAlpha obstructionBeta
      rw [ite_eq_left rfl, ite_eq_left rfl]
      intro heq
      have hgap : lamR - lamT ≠ 0 := sub_ne_zero.mpr hRneT
      have hscalar : lamV = lamT := mul_right_cancel₀ hgap heq
      exact hne hscalar.symm
    · unfold obstructionAlpha obstructionBeta
      rw [ite_eq_right obstructionXi_ne_one, ite_eq_left rfl,
        ite_eq_right obstructionXi_ne_one, ite_eq_left rfl]
      intro heq
      have hgap : -(lamV - lamT) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hne.symm)
      have hscalar : lamR = lamT := mul_right_cancel₀ hgap heq
      exact hRneT hscalar
  · rw [partSum_obstructionAlpha, partSum_obstructionBeta]
    ring
  · rw [partSum_residual, partSum_obstructionAlpha, partSum_obstructionBeta]
    ring
  · rw [residual_obstruction_one]
    exact mul_ne_zero (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr hRneT)
  · rw [residual_obstruction_xi]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hne.symm))
      (sub_ne_zero.mpr hRneT)

end Zpd.PaperM2.Q6TransportedInvolution
