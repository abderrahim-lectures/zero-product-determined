import Research.Zpd.PaperNullstellensatzM2Q6TransportedAsymmetry

/-!
# Global tripartite transported asymmetry at `q = 6`

The fixed-block involutions from P150/P151 can be patched using the color word
of each permutation.  The patched map exchanges the global color-one and
color-two admissible word sets.  It does not preserve coefficients: its
transported asymmetry sum is exactly the difference of the two global color
sums.

Under zero source and target totals, failure of the arithmetic-progression
scalar identity therefore reduces global asymmetry vanishing to vanishing of
all three global color sums.  No aggregate noncancellation is inferred from
reindexing.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6GlobalTripartiteAsymmetry

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.Q6TripartiteColorGeometry
open Zpd.PaperM2.Q6OtherColorBlockGeometry
open Zpd.PaperM2.Q6TransportedInvolution
open Zpd.PaperM2.Q6TransportedAsymmetry

universe u
variable {F : Type u} [Field F]

/-- The color word of a permutation in the displayed tripartite geometry. -/
def tripartiteWord (T V : Finset (Fin 12)) (σ : Equiv.Perm (Fin 12)) :
    List (Fin 3) :=
  List.ofFn (fun i => tripartiteColor T V (σ i))

/-- Patch the sixteen position involutions according to the current word. -/
def globalOtherColorMate (T V : Finset (Fin 12))
    (σ : Equiv.Perm (Fin 12)) : Equiv.Perm (Fin 12) :=
  σ * otherColorPositionInvolution (tripartiteWord T V σ)

/-- All globally color-one admissible permutation words. -/
noncomputable def globalVWords (T V : Finset (Fin 12)) :
    Finset (Equiv.Perm (Fin 12)) :=
  Finset.univ.filter (fun σ => OtherColorVList (tripartiteWord T V σ))

/-- All globally color-two admissible permutation words. -/
noncomputable def globalRWords (T V : Finset (Fin 12)) :
    Finset (Equiv.Perm (Fin 12)) :=
  Finset.univ.filter (fun σ => OtherColorRList (tripartiteWord T V σ))

/-- Global source sum of one supported ratio color. -/
noncomputable def totalRatioSum {m : ℕ} (α β : Equiv.Perm (Fin m) → F)
    (lam : F) : F :=
  ∑ σ, ratioTerm α β lam σ

/-- The color-one global ratio sum, restricted to its exact pattern set. -/
noncomputable def globalVRatioSum (α β : Equiv.Perm (Fin 12) → F)
    (lamV : F) (T V : Finset (Fin 12)) : F :=
  ∑ σ ∈ globalVWords T V, ratioTerm α β lamV σ

/-- The color-two global ratio sum, restricted to its exact pattern set. -/
noncomputable def globalRRatioSum (α β : Equiv.Perm (Fin 12) → F)
    (lamR : F) (T V : Finset (Fin 12)) : F :=
  ∑ σ ∈ globalRWords T V, ratioTerm α β lamR σ

/-- Sum the one-sided transported differences over all color-one patterns.
The mate of a color-one word is color-two admissible, so this is a global
version of the P151 asymmetry rather than a fixed-block sum. -/
noncomputable def globalTransportedAsymmetry
    (α β : Equiv.Perm (Fin 12) → F) (lamV lamR : F)
    (T V : Finset (Fin 12)) : F :=
  ∑ σ ∈ globalVWords T V,
    (ratioTerm α β lamR (globalOtherColorMate T V σ) -
      ratioTerm α β lamV σ)

/-- The color-two table has the same involution and color-swap specification
as the color-one table.  This is ordinary kernel reduction on sixteen entries. -/
theorem otherColorPositionInvolution_r_spec :
    ∀ x ∈ otherColorRTable,
      let p := x.2
      let ξ := otherColorPositionInvolution p
      ξ * ξ = 1 ∧
        (∀ i, patternAt p (ξ i) = swapVR (patternAt p i)) := by
  exact of_decide_eq_true rfl

/-- Swapping the two non-root colors does not change the position involution.
The computational definition depends only on the root positions. -/
theorem otherColorPositionInvolution_map_swapVR_of_mem_v {g : List ℕ}
    {p : List (Fin 3)} (hp : (g, p) ∈ otherColorVTable) :
    otherColorPositionInvolution (p.map swapVR) =
      otherColorPositionInvolution p := by
  have hcertificate : ∀ x ∈ otherColorVTable,
      otherColorPositionInvolution (x.2.map swapVR) =
        otherColorPositionInvolution x.2 := by
    exact of_decide_eq_true rfl
  exact hcertificate (g, p) hp

/-- Pointwise color swap for a color-two table entry. -/
theorem color_otherColorPositionInvolution_of_r {color : Fin 12 → Fin 3}
    (σ : Equiv.Perm (Fin 12)) {g : List ℕ} {p : List (Fin 3)}
    (hp : List.ofFn (fun i => color (σ i)) = p)
    (hmem : (g, p) ∈ otherColorRTable) (i : Fin 12) :
    color (σ (otherColorPositionInvolution p i)) =
      swapVR (color (σ i)) := by
  have hspec := (otherColorPositionInvolution_r_spec (g, p) hmem).2 i
  rw [patternAt_eq_of_ofFn_eq hp, patternAt_eq_of_ofFn_eq hp] at hspec
  exact hspec

/-- The patched mate swaps the two non-root colors of a color-one word. -/
theorem tripartiteWord_globalOtherColorMate_of_v {T V : Finset (Fin 12)}
    {σ : Equiv.Perm (Fin 12)}
    (hlist : OtherColorVList (tripartiteWord T V σ)) :
    tripartiteWord T V (globalOtherColorMate T V σ) =
      (tripartiteWord T V σ).map swapVR := by
  let p := tripartiteWord T V σ
  have hmem : (colorGapsList p 0, p) ∈ otherColorVTable :=
    mem_otherColorVTable_of_otherColorVList p hlist
  have hswap := color_otherColorPositionInvolution
    (color := tripartiteColor T V) σ (g := colorGapsList p 0)
    (p := p) rfl hmem
  unfold tripartiteWord globalOtherColorMate
  change List.ofFn (fun i => tripartiteColor T V
    ((σ * otherColorPositionInvolution p) i)) = p.map swapVR
  dsimp only [p, tripartiteWord]
  rw [List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext i
  exact hswap i

/-- The patched mate swaps the two non-root colors of a color-two word. -/
theorem tripartiteWord_globalOtherColorMate_of_r {T V : Finset (Fin 12)}
    {σ : Equiv.Perm (Fin 12)}
    (hlist : OtherColorRList (tripartiteWord T V σ)) :
    tripartiteWord T V (globalOtherColorMate T V σ) =
      (tripartiteWord T V σ).map swapVR := by
  let p := tripartiteWord T V σ
  have hmem : (colorGapsList p 0, p) ∈ otherColorRTable :=
    mem_otherColorRTable_of_otherColorRList hlist
  have hswap := color_otherColorPositionInvolution_of_r
    (color := tripartiteColor T V) σ (g := colorGapsList p 0)
    (p := p) rfl hmem
  unfold tripartiteWord globalOtherColorMate
  change List.ofFn (fun i => tripartiteColor T V
    ((σ * otherColorPositionInvolution p) i)) = p.map swapVR
  dsimp only [p, tripartiteWord]
  rw [List.map_ofFn]
  apply List.ofFn_inj.mpr
  funext i
  exact hswap i

/-- The patched map sends the global color-one set to the global color-two set. -/
theorem globalOtherColorMate_mem_r_of_v {T V : Finset (Fin 12)}
    {σ : Equiv.Perm (Fin 12)} (hσ : σ ∈ globalVWords T V) :
    globalOtherColorMate T V σ ∈ globalRWords T V := by
  have hlist := (Finset.mem_filter.mp hσ).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [tripartiteWord_globalOtherColorMate_of_v hlist]
  exact otherColorRList_map_swapVR_of_otherColorVList hlist

/-- The patched map sends the global color-two set to the global color-one set. -/
theorem globalOtherColorMate_mem_v_of_r {T V : Finset (Fin 12)}
    {σ : Equiv.Perm (Fin 12)} (hσ : σ ∈ globalRWords T V) :
    globalOtherColorMate T V σ ∈ globalVWords T V := by
  have hlist := (Finset.mem_filter.mp hσ).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [tripartiteWord_globalOtherColorMate_of_r hlist]
  exact otherColorVList_map_swapVR_of_otherColorRList hlist

/-- The patched map is involutive on color-one admissible words. -/
theorem globalOtherColorMate_involutive_of_v {T V : Finset (Fin 12)}
    {σ : Equiv.Perm (Fin 12)}
    (hlist : OtherColorVList (tripartiteWord T V σ)) :
    globalOtherColorMate T V (globalOtherColorMate T V σ) = σ := by
  let p := tripartiteWord T V σ
  let ξ := otherColorPositionInvolution p
  have hmem : (colorGapsList p 0, p) ∈ otherColorVTable :=
    mem_otherColorVTable_of_otherColorVList p hlist
  have hξtwo : ξ * ξ = 1 := otherColorPositionInvolution_involutive hmem
  have hword := tripartiteWord_globalOtherColorMate_of_v hlist
  have hξmate : otherColorPositionInvolution
      (tripartiteWord T V (globalOtherColorMate T V σ)) = ξ := by
    rw [hword]
    exact otherColorPositionInvolution_map_swapVR_of_mem_v hmem
  change globalOtherColorMate T V σ * otherColorPositionInvolution
    (tripartiteWord T V (globalOtherColorMate T V σ)) = σ
  rw [hξmate]
  change (σ * ξ) * ξ = σ
  calc
    (σ * ξ) * ξ = σ * (ξ * ξ) := by group
    _ = σ * 1 := by rw [hξtwo]
    _ = σ := by group

/-- The patched map is involutive on color-two admissible words. -/
theorem globalOtherColorMate_involutive_of_r {T V : Finset (Fin 12)}
    {σ : Equiv.Perm (Fin 12)}
    (hlist : OtherColorRList (tripartiteWord T V σ)) :
    globalOtherColorMate T V (globalOtherColorMate T V σ) = σ := by
  let p := tripartiteWord T V σ
  let ξ := otherColorPositionInvolution p
  have hmem : (colorGapsList p 0, p) ∈ otherColorRTable :=
    mem_otherColorRTable_of_otherColorRList hlist
  have hξtwo : ξ * ξ = 1 :=
    (otherColorPositionInvolution_r_spec (colorGapsList p 0, p) hmem).1
  have hword := tripartiteWord_globalOtherColorMate_of_r hlist
  have hvlist : OtherColorVList (p.map swapVR) :=
    otherColorVList_map_swapVR_of_otherColorRList hlist
  have hvmem : (colorGapsList (p.map swapVR) 0, p.map swapVR) ∈
      otherColorVTable := mem_otherColorVTable_of_otherColorVList _ hvlist
  have hξmate : otherColorPositionInvolution
      (tripartiteWord T V (globalOtherColorMate T V σ)) = ξ := by
    rw [hword]
    have hswap := otherColorPositionInvolution_map_swapVR_of_mem_v hvmem
    have hcomp : (p.map swapVR).map swapVR = p := by
      rw [List.map_map]
      have hfun : swapVR ∘ swapVR = id := funext swapVR_involutive
      rw [hfun, List.map_id]
    rw [hcomp] at hswap
    exact hswap.symm
  change globalOtherColorMate T V σ * otherColorPositionInvolution
    (tripartiteWord T V (globalOtherColorMate T V σ)) = σ
  rw [hξmate]
  change (σ * ξ) * ξ = σ
  calc
    (σ * ξ) * ξ = σ * (ξ * ξ) := by group
    _ = σ * 1 := by rw [hξtwo]
    _ = σ := by group

/-- Each global summand is literally the canonical P151 transported
asymmetry at the mate of its color-one word. -/
theorem globalTransportedAsymmetry_eq_sum_transportedAsymmetry
    (α β : Equiv.Perm (Fin 12) → F) (lamV lamR : F)
    (T V : Finset (Fin 12)) :
    globalTransportedAsymmetry α β lamV lamR T V =
      ∑ σ ∈ globalVWords T V,
        transportedAsymmetry α β lamV lamR σ
          (otherColorPositionInvolution (tripartiteWord T V σ))
          (globalOtherColorMate T V σ) := by
  unfold globalTransportedAsymmetry
  apply Finset.sum_congr rfl
  intro σ hσ
  have hlist := (Finset.mem_filter.mp hσ).2
  let p := tripartiteWord T V σ
  let ξ := otherColorPositionInvolution p
  have hmem : (colorGapsList p 0, p) ∈ otherColorVTable :=
    mem_otherColorVTable_of_otherColorVList p hlist
  have hξtwo : ξ * ξ = 1 := otherColorPositionInvolution_involutive hmem
  have hreturn : transportedBlockInvolution σ ξ (globalOtherColorMate T V σ) = σ := by
    unfold transportedBlockInvolution globalOtherColorMate
    change σ * ξ * σ⁻¹ * (σ * ξ) = σ
    calc
      σ * ξ * σ⁻¹ * (σ * ξ) = σ * (ξ * ξ) := by group
      _ = σ * 1 := by rw [hξtwo]
      _ = σ := by group
  unfold transportedAsymmetry
  rw [hreturn]

/-- Reindexing by the patched mate computes the transported half of the
global asymmetry.  The summand on the left is transported; no coefficient
invariance is used. -/
theorem sum_globalOtherColorMate_ratioTerm
    (α β : Equiv.Perm (Fin 12) → F) (lamR : F) (T V : Finset (Fin 12)) :
    (∑ σ ∈ globalVWords T V,
      ratioTerm α β lamR (globalOtherColorMate T V σ)) =
      ∑ τ ∈ globalRWords T V, ratioTerm α β lamR τ := by
  apply Finset.sum_nbij (i := globalOtherColorMate T V)
  · intro σ hσ
    exact globalOtherColorMate_mem_r_of_v hσ
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have hσ₁list := (Finset.mem_filter.mp hσ₁).2
    have hσ₂list := (Finset.mem_filter.mp hσ₂).2
    calc
      σ₁ = globalOtherColorMate T V (globalOtherColorMate T V σ₁) :=
        (globalOtherColorMate_involutive_of_v hσ₁list).symm
      _ = globalOtherColorMate T V (globalOtherColorMate T V σ₂) := by rw [heq]
      _ = σ₂ := globalOtherColorMate_involutive_of_v hσ₂list
  · intro τ hτ
    have hτlist := (Finset.mem_filter.mp hτ).2
    refine ⟨globalOtherColorMate T V τ, globalOtherColorMate_mem_v_of_r hτ, ?_⟩
    exact globalOtherColorMate_involutive_of_r hτlist
  · intro σ _hσ
    rfl

/-- **Exact global asymmetry formula.**  The patched transported sum is the
color-two global ratio sum minus the color-one global ratio sum. -/
theorem globalTransportedAsymmetry_eq_globalRRatioSum_sub_globalVRatioSum
    (α β : Equiv.Perm (Fin 12) → F) (lamV lamR : F)
    (T V : Finset (Fin 12)) :
    globalTransportedAsymmetry α β lamV lamR T V =
      globalRRatioSum α β lamR T V - globalVRatioSum α β lamV T V := by
  unfold globalTransportedAsymmetry globalRRatioSum globalVRatioSum
  rw [Finset.sum_sub_distrib, sum_globalOtherColorMate_ratioTerm]

/-- Pointwise source and target decomposition into three supported ratio
terms.  Pairwise distinct scalars make the three indicators disjoint. -/
theorem coeff_eq_three_ratioTerms {m : ℕ} {α β : Equiv.Perm (Fin m) → F}
    {lamT lamV lamR : F}
    (hcolors : ∀ σ, β σ = lamT * α σ ∨ β σ = lamV * α σ ∨
      β σ = lamR * α σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV)
    (σ : Equiv.Perm (Fin m)) :
    α σ = ratioTerm α β lamT σ + ratioTerm α β lamV σ +
        ratioTerm α β lamR σ ∧
      β σ = lamT * ratioTerm α β lamT σ + lamV * ratioTerm α β lamV σ +
        lamR * ratioTerm α β lamR σ := by
  by_cases hα : α σ = 0
  · have hβ : β σ = 0 := by
      rcases hcolors σ with hratio | hratio | hratio
      · rw [hratio, hα, mul_zero]
      · rw [hratio, hα, mul_zero]
      · rw [hratio, hα, mul_zero]
    have hTfalse : ¬ (α σ ≠ 0 ∧ β σ = lamT * α σ) := fun h => h.1 hα
    have hVfalse : ¬ (α σ ≠ 0 ∧ β σ = lamV * α σ) := fun h => h.1 hα
    have hRfalse : ¬ (α σ ≠ 0 ∧ β σ = lamR * α σ) := fun h => h.1 hα
    unfold ratioTerm
    rw [ite_eq_right hTfalse, ite_eq_right hVfalse, ite_eq_right hRfalse,
      hα, hβ]
    constructor <;> ring
  · rcases hcolors σ with hratioT | hratioV | hratioR
    · have hT : α σ ≠ 0 ∧ β σ = lamT * α σ := ⟨hα, hratioT⟩
      have hVfalse : ¬ (α σ ≠ 0 ∧ β σ = lamV * α σ) := by
        intro hV
        have heq : lamT = lamV :=
          mul_right_cancel₀ hα (hratioT.symm.trans hV.2)
        exact hne heq
      have hRfalse : ¬ (α σ ≠ 0 ∧ β σ = lamR * α σ) := by
        intro hR
        have heq : lamT = lamR :=
          mul_right_cancel₀ hα (hratioT.symm.trans hR.2)
        exact hRneT heq.symm
      unfold ratioTerm
      rw [ite_eq_left hT, ite_eq_right hVfalse, ite_eq_right hRfalse]
      constructor
      · ring
      · rw [hratioT]
        ring
    · have hV : α σ ≠ 0 ∧ β σ = lamV * α σ := ⟨hα, hratioV⟩
      have hTfalse : ¬ (α σ ≠ 0 ∧ β σ = lamT * α σ) := by
        intro hT
        have heq : lamT = lamV :=
          mul_right_cancel₀ hα (hT.2.symm.trans hratioV)
        exact hne heq
      have hRfalse : ¬ (α σ ≠ 0 ∧ β σ = lamR * α σ) := by
        intro hR
        have heq : lamV = lamR :=
          mul_right_cancel₀ hα (hratioV.symm.trans hR.2)
        exact hRneV heq.symm
      unfold ratioTerm
      rw [ite_eq_right hTfalse, ite_eq_left hV, ite_eq_right hRfalse]
      constructor
      · ring
      · rw [hratioV]
        ring
    · have hR : α σ ≠ 0 ∧ β σ = lamR * α σ := ⟨hα, hratioR⟩
      have hTfalse : ¬ (α σ ≠ 0 ∧ β σ = lamT * α σ) := by
        intro hT
        have heq : lamT = lamR :=
          mul_right_cancel₀ hα (hT.2.symm.trans hratioR)
        exact hRneT heq.symm
      have hVfalse : ¬ (α σ ≠ 0 ∧ β σ = lamV * α σ) := by
        intro hV
        have heq : lamV = lamR :=
          mul_right_cancel₀ hα (hV.2.symm.trans hratioR)
        exact hRneV heq.symm
      unfold ratioTerm
      rw [ite_eq_right hTfalse, ite_eq_right hVfalse, ite_eq_left hR]
      constructor
      · ring
      · rw [hratioR]
        ring

/-- The total source and target sums split into the three explicit global
ratio sums. -/
theorem totalSum_eq_three_totalRatioSums {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {lamT lamV lamR : F}
    (hcolors : ∀ σ, β σ = lamT * α σ ∨ β σ = lamV * α σ ∨
      β σ = lamR * α σ)
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT) (hRneV : lamR ≠ lamV) :
    (∑ σ, α σ) = totalRatioSum α β lamT + totalRatioSum α β lamV +
        totalRatioSum α β lamR ∧
      (∑ σ, β σ) = lamT * totalRatioSum α β lamT +
        lamV * totalRatioSum α β lamV + lamR * totalRatioSum α β lamR := by
  have hcoeff := coeff_eq_three_ratioTerms hcolors hne hRneT hRneV
  constructor
  · unfold totalRatioSum
    calc
      (∑ σ, α σ) = ∑ σ, (ratioTerm α β lamT σ + ratioTerm α β lamV σ +
          ratioTerm α β lamR σ) := by
        apply Finset.sum_congr rfl
        intro σ _hσ
        exact (hcoeff σ).1
      _ = (∑ σ, ratioTerm α β lamT σ) + (∑ σ, ratioTerm α β lamV σ) +
          ∑ σ, ratioTerm α β lamR σ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  · unfold totalRatioSum
    calc
      (∑ σ, β σ) = ∑ σ, (lamT * ratioTerm α β lamT σ +
          lamV * ratioTerm α β lamV σ + lamR * ratioTerm α β lamR σ) := by
        apply Finset.sum_congr rfl
        intro σ _hσ
        exact (hcoeff σ).2
      _ = lamT * (∑ σ, ratioTerm α β lamT σ) +
          lamV * (∑ σ, ratioTerm α β lamV σ) +
          lamR * ∑ σ, ratioTerm α β lamR σ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

/-- The exact pattern restrictions do not lose any supported ratio terms.
This uses both directions of the P150 color-pattern/ratio correspondence. -/
theorem globalVRatioSum_eq_totalRatioSum_and_globalRRatioSum_eq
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
      E = T ∨ E = V ∨ E = (T ∪ V)ᶜ) :
    globalVRatioSum α β lamV T V = totalRatioSum α β lamV ∧
      globalRRatioSum α β lamR T V = totalRatioSum α β lamR := by
  constructor
  · unfold globalVRatioSum totalRatioSum globalVWords
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro σ _hσuniv hσnot
    have hnotlist : ¬ OtherColorVList (tripartiteWord T V σ) := by
      intro hlist
      apply hσnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlist⟩
    unfold ratioTerm
    rw [ite_eq_right]
    intro hsupported
    apply hnotlist
    exact otherColorVList_of_ratioV_qSix hP hTmin hVmin hRmin
      hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
      hunique hsupported.1 hsupported.2
  · unfold globalRRatioSum totalRatioSum globalRWords
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro σ _hσuniv hσnot
    have hnotlist : ¬ OtherColorRList (tripartiteWord T V σ) := by
      intro hlist
      apply hσnot
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlist⟩
    unfold ratioTerm
    rw [ite_eq_right]
    intro hsupported
    apply hnotlist
    exact otherColorRList_of_ratioR_qSix hP hTmin hVmin hRmin
      hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
      hunique hsupported.1 hsupported.2

/-- **Sharp zero-total global alternative.**  If the arithmetic-progression
scalar identity fails, vanishing of the patched global transported asymmetry
is equivalent to vanishing of all three global ratio sums.  In particular,
zero asymmetry does not by itself prove the scalar identity. -/
theorem globalAsymmetry_eq_zero_iff_colorSums_eq_zero_of_zeroTotal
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
    (hαtotal : (∑ σ, α σ) = 0) (hβtotal : (∑ σ, β σ) = 0)
    (hdefect : lamV + lamR - 2 * lamT ≠ 0) :
    globalTransportedAsymmetry α β lamV lamR T V = 0 ↔
      totalRatioSum α β lamV = 0 ∧ totalRatioSum α β lamR = 0 ∧
        totalRatioSum α β lamT = 0 := by
  have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  have hdecomp := totalSum_eq_three_totalRatioSums hcolors hne hRneT hRneV
  have hsource : totalRatioSum α β lamT + totalRatioSum α β lamV +
      totalRatioSum α β lamR = 0 := by
    rw [← hdecomp.1]
    exact hαtotal
  have htarget : lamT * totalRatioSum α β lamT +
      lamV * totalRatioSum α β lamV + lamR * totalRatioSum α β lamR = 0 := by
    rw [← hdecomp.2]
    exact hβtotal
  have hpatterns := globalVRatioSum_eq_totalRatioSum_and_globalRRatioSum_eq
    hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
    hT hV hR hne hRneT hRneV hunique
  have hD : globalTransportedAsymmetry α β lamV lamR T V =
      totalRatioSum α β lamR - totalRatioSum α β lamV := by
    rw [globalTransportedAsymmetry_eq_globalRRatioSum_sub_globalVRatioSum,
      hpatterns.1, hpatterns.2]
  constructor
  · intro hzero
    have hRV : totalRatioSum α β lamR = totalRatioSum α β lamV := by
      apply sub_eq_zero.mp
      rw [← hD]
      exact hzero
    have hweighted : (lamV - lamT) * totalRatioSum α β lamV +
        (lamR - lamT) * totalRatioSum α β lamR = 0 := by
      linear_combination htarget - lamT * hsource
    rw [hRV] at hweighted
    have hprod : (lamV + lamR - 2 * lamT) * totalRatioSum α β lamV = 0 := by
      linear_combination hweighted
    have hVzero : totalRatioSum α β lamV = 0 := by
      rcases mul_eq_zero.mp hprod with hzeroDefect | hzeroV
      · exact (hdefect hzeroDefect).elim
      · exact hzeroV
    have hRzero : totalRatioSum α β lamR = 0 := by
      rw [hRV]
      exact hVzero
    have hTzero : totalRatioSum α β lamT = 0 := by
      rw [hVzero, hRzero] at hsource
      linear_combination hsource
    exact ⟨hVzero, hRzero, hTzero⟩
  · rintro ⟨hVzero, hRzero, _hTzero⟩
    rw [hD, hVzero, hRzero]
    ring

/-- The unconditional trichotomy left by the global argument.  The middle
alternative is the precise remaining aggregate obstruction; the last is the
fully cancelling global-color case. -/
theorem scalarIdentity_or_globalAsymmetry_ne_zero_or_colorSums_eq_zero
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
    (hαtotal : (∑ σ, α σ) = 0) (hβtotal : (∑ σ, β σ) = 0) :
    lamV + lamR = 2 * lamT ∨
      globalTransportedAsymmetry α β lamV lamR T V ≠ 0 ∨
        (totalRatioSum α β lamV = 0 ∧ totalRatioSum α β lamR = 0 ∧
          totalRatioSum α β lamT = 0) := by
  by_cases hscalar : lamV + lamR = 2 * lamT
  · exact Or.inl hscalar
  · right
    by_cases hzero : globalTransportedAsymmetry α β lamV lamR T V = 0
    · right
      have hdefect : lamV + lamR - 2 * lamT ≠ 0 := sub_ne_zero.mpr hscalar
      exact (globalAsymmetry_eq_zero_iff_colorSums_eq_zero_of_zeroTotal
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique hαtotal hβtotal hdefect).mp hzero
    · exact Or.inl hzero

end Zpd.PaperM2.Q6GlobalTripartiteAsymmetry
