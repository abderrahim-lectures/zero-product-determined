import Research.Zpd.PaperNullstellensatzM2Q6GlobalTripartiteAsymmetry

/-!
# P154: global cross-block cancellation at `q = 6`

The patched global involution preserves every root staircase block.  We use
actual block finsets as fibers of the global transported asymmetry.  Thus the
global coefficient is the sum, without omissions or normalization factors, of
all block color differences `C_R - C_V`.

On a root-free block the canonical two-color equations identify that difference
with the source block sum times an explicit scalar factor.  Consequently a
nonzero isolated block contribution cannot be the only nonzero contribution
when the global asymmetry vanishes.  This is a relation among all blocks, not a
claim that the global residual is nonzero.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6GlobalCrossBlock

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.Q6TripartiteColorGeometry
open Zpd.PaperM2.Q6OtherColorBlockGeometry
open Zpd.PaperM2.Q6TransportedInvolution
open Zpd.PaperM2.Q6TransportedAsymmetry
open Zpd.PaperM2.Q6GlobalTripartiteAsymmetry

universe u
variable {F : Type u} [Field F]

set_option maxHeartbeats 800000 in
/-- The actual finite staircase block, exposed as an index for global fibers. -/
noncomputable def staircaseBlock {m : ℕ} (T : Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter (fun τ => SameBlock T σ τ)

/-- The `V`-admissible words in one root staircase block. -/
noncomputable def blockVWords (T V : Finset (Fin 12))
    (σ : Equiv.Perm (Fin 12)) : Finset (Equiv.Perm (Fin 12)) :=
  (staircaseBlock T σ).filter (fun τ => τ ∈ globalVWords T V)

/-- The `R`-admissible words in one root staircase block. -/
noncomputable def blockRWords (T V : Finset (Fin 12))
    (σ : Equiv.Perm (Fin 12)) : Finset (Equiv.Perm (Fin 12)) :=
  (staircaseBlock T σ).filter (fun τ => τ ∈ globalRWords T V)

@[simp] theorem mem_staircaseBlock {m : ℕ} {T : Finset (Fin m)}
    {σ τ : Equiv.Perm (Fin m)} :
    τ ∈ staircaseBlock T σ ↔ SameBlock T σ τ := by
  unfold staircaseBlock
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; done

@[simp] theorem mem_globalVWords_iff {T V : Finset (Fin 12)}
    {σ : Equiv.Perm (Fin 12)} :
    σ ∈ globalVWords T V ↔ OtherColorVList (tripartiteWord T V σ) := by
  unfold globalVWords
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; done

@[simp] theorem mem_globalRWords_iff {T V : Finset (Fin 12)}
    {σ : Equiv.Perm (Fin 12)} :
    σ ∈ globalRWords T V ↔ OtherColorRList (tripartiteWord T V σ) := by
  unfold globalRWords
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; done

@[simp] theorem mem_blockVWords_iff {T V : Finset (Fin 12)}
    {σ τ : Equiv.Perm (Fin 12)} :
    τ ∈ blockVWords T V σ ↔ SameBlock T σ τ ∧ τ ∈ globalVWords T V := by
  unfold blockVWords
  simp only [Finset.mem_filter, mem_staircaseBlock]; done

@[simp] theorem mem_blockRWords_iff {T V : Finset (Fin 12)}
    {σ τ : Equiv.Perm (Fin 12)} :
    τ ∈ blockRWords T V σ ↔ SameBlock T σ τ ∧ τ ∈ globalRWords T V := by
  unfold blockRWords
  simp only [Finset.mem_filter, mem_staircaseBlock]; done

/-- Equality of actual block finsets is the canonical `SameBlock` relation. -/
theorem staircaseBlock_eq_iff {m : ℕ} {T : Finset (Fin m)}
    {σ τ : Equiv.Perm (Fin m)} :
    staircaseBlock T σ = staircaseBlock T τ ↔ SameBlock T σ τ := by
  constructor
  · intro heq
    have hτ : τ ∈ staircaseBlock T σ := by
      rw [heq]
      exact mem_staircaseBlock.mpr (sameBlock_refl T τ)
    exact mem_staircaseBlock.mp hτ
  · intro hblock
    ext ρ
    constructor
    · intro hρ
      exact mem_staircaseBlock.mpr
        (sameBlock_trans (sameBlock_symm hblock) (mem_staircaseBlock.mp hρ))
    · intro hρ
      exact mem_staircaseBlock.mpr
        (sameBlock_trans hblock (mem_staircaseBlock.mp hρ))

/-- Right multiplication by a table involution preserves every word with the
corresponding root positions; no non-root color pattern is needed. -/
theorem sameBlock_right_otherColorPositionInvolution_of_rootImage
    {T : Finset (Fin 12)} {σ : Equiv.Perm (Fin 12)} {g : List ℕ}
    {p : List (Fin 3)} (hroot : T.image (σ⁻¹ : Equiv.Perm (Fin 12)) = rootPositions p)
    (hmem : (g, p) ∈ otherColorVTable) :
    SameBlock T σ (σ * otherColorPositionInvolution p) := by
  have hcanonical := otherColorPositionInvolution_sameBlock (g, p) hmem
  rw [← hroot] at hcanonical
  have htransport := (Zpd.PaperM2.SeparatorTransport.sameBlock_relabel_iff
    σ 1 (otherColorPositionInvolution p) (T.image (σ⁻¹ : Equiv.Perm (Fin 12)))).mpr
      hcanonical
  have himage : (T.image (σ⁻¹ : Equiv.Perm (Fin 12))).image σ = T := by
    simpa only [Equiv.Perm.inv_def, Equiv.symm_symm] using
      (Zpd.PaperM2.SeparatorTransport.image_image_symm σ.symm T)
  rw [himage, mul_one] at htransport
  exact htransport

/-- The patched global mate preserves the root staircase block. -/
theorem sameBlock_globalOtherColorMate {T V : Finset (Fin 12)}
    {σ τ : Equiv.Perm (Fin 12)} (hblock : SameBlock T σ τ)
    (hlist : OtherColorVList (tripartiteWord T V τ)) :
    SameBlock T σ (globalOtherColorMate T V τ) := by
  let p := tripartiteWord T V τ
  have hmem : (colorGapsList p 0, p) ∈ otherColorVTable :=
    mem_otherColorVTable_of_otherColorVList p hlist
  have hmate : SameBlock T τ (globalOtherColorMate T V τ) := by
    exact sameBlock_otherColorPositionInvolution (tripartiteColor T V)
      (mem_iff_tripartiteColor_eq_zero T V) τ rfl hmem
  exact sameBlock_trans hblock hmate

set_option maxHeartbeats 800000 in
/-- Reindex one block's transported `R`-sum by the patched global mate. -/
theorem sum_globalMate_ratioTerm_blockVWords
    (α β : Equiv.Perm (Fin 12) → F) (lamR : F)
    (T V : Finset (Fin 12)) (σ : Equiv.Perm (Fin 12)) :
    (∑ τ ∈ blockVWords T V σ,
      ratioTerm α β lamR (globalOtherColorMate T V τ)) =
      ∑ ρ ∈ blockRWords T V σ, ratioTerm α β lamR ρ := by
  apply Finset.sum_nbij (i := globalOtherColorMate T V)
  · intro τ hτ
    have hdata := mem_blockVWords_iff.mp hτ
    have hlist := mem_globalVWords_iff.mp hdata.2
    exact mem_blockRWords_iff.mpr
      ⟨sameBlock_globalOtherColorMate hdata.1 hlist,
        globalOtherColorMate_mem_r_of_v hdata.2⟩
  · intro τ₁ hτ₁ τ₂ hτ₂ heq
    have hlist₁ := mem_globalVWords_iff.mp (mem_blockVWords_iff.mp hτ₁).2
    have hlist₂ := mem_globalVWords_iff.mp (mem_blockVWords_iff.mp hτ₂).2
    calc
      τ₁ = globalOtherColorMate T V (globalOtherColorMate T V τ₁) :=
        (globalOtherColorMate_involutive_of_v hlist₁).symm
      _ = globalOtherColorMate T V (globalOtherColorMate T V τ₂) := by rw [heq]
      _ = τ₂ := globalOtherColorMate_involutive_of_v hlist₂
  · intro ρ hρ
    have hdata := mem_blockRWords_iff.mp hρ
    have hlist := mem_globalRWords_iff.mp hdata.2
    have hmateV : globalOtherColorMate T V ρ ∈ globalVWords T V :=
      globalOtherColorMate_mem_v_of_r hdata.2
    have hmateList := mem_globalVWords_iff.mp hmateV
    have hmateBlock : SameBlock T σ (globalOtherColorMate T V ρ) := by
      let p := tripartiteWord T V ρ
      have hmate : SameBlock T ρ (globalOtherColorMate T V ρ) := by
        have hswap := tripartiteWord_globalOtherColorMate_of_r hlist
        have hmateList' : OtherColorVList (p.map swapVR) := by
          rw [← hswap]
          exact hmateList
        have hvmem : (colorGapsList (p.map swapVR) 0, p.map swapVR) ∈
            otherColorVTable := mem_otherColorVTable_of_otherColorVList _ hmateList'
        have hrmem : (colorGapsList p 0, p) ∈ otherColorRTable :=
          mem_otherColorRTable_of_otherColorRList hlist
        have hξ : otherColorPositionInvolution p =
            otherColorPositionInvolution (p.map swapVR) := by
          have hcert := otherColorPositionInvolution_map_swapVR_of_mem_v hvmem
          have hcomp : (p.map swapVR).map swapVR = p := by
            rw [List.map_map]
            have hfun : swapVR ∘ swapVR = id := funext swapVR_involutive
            rw [hfun, List.map_id]
          rw [hcomp] at hcert
          exact hcert
        have hroots : rootPositions p = rootPositions (p.map swapVR) := by
          have hcertificate : ∀ x ∈ otherColorRTable,
              rootPositions x.2 = rootPositions (x.2.map swapVR) := by
            exact of_decide_eq_true rfl
          exact hcertificate (colorGapsList p 0, p) hrmem
        have hroot : T.image (ρ⁻¹ : Equiv.Perm (Fin 12)) =
            rootPositions (p.map swapVR) := by
          rw [← hroots]
          exact rootImage_eq_rootPositions (tripartiteColor T V)
            (mem_iff_tripartiteColor_eq_zero T V) ρ rfl
        have hstable := sameBlock_right_otherColorPositionInvolution_of_rootImage
          hroot hvmem
        unfold globalOtherColorMate
        rw [hξ]
        exact hstable
      exact sameBlock_trans hdata.1 hmate
    refine ⟨globalOtherColorMate T V ρ,
      mem_blockVWords_iff.mpr ⟨hmateBlock, hmateV⟩, ?_⟩
    exact globalOtherColorMate_involutive_of_r hlist
  · intro τ _hτ
    rfl


/-- The global fiber over an actual block is exactly its admissible `V`-set. -/
theorem globalVFiber_eq_blockVWords (T V : Finset (Fin 12))
    (σ : Equiv.Perm (Fin 12)) :
    (globalVWords T V).filter
      (fun τ => staircaseBlock T τ = staircaseBlock T σ) = blockVWords T V σ := by
  ext τ
  constructor
  · intro hτ
    have hdata := Finset.mem_filter.mp hτ
    have hblock : SameBlock T τ σ := staircaseBlock_eq_iff.mp hdata.2
    exact mem_blockVWords_iff.mpr ⟨sameBlock_symm hblock, hdata.1⟩
  · intro hτ
    have hdata := mem_blockVWords_iff.mp hτ
    exact Finset.mem_filter.mpr ⟨hdata.2,
      staircaseBlock_eq_iff.mpr (sameBlock_symm hdata.1)⟩

set_option maxHeartbeats 800000 in
/-- Both supported-ratio block sums are sums over their exact admissible
color sets.  Terms outside those sets vanish by the canonical `q = 6`
ratio-to-pattern theorem. -/
theorem blockRatioSums_eq_admissible_qSix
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
    (σ : Equiv.Perm (Fin 12)) :
    blockRatioSum α β lamV T σ = ∑ τ ∈ blockVWords T V σ, ratioTerm α β lamV τ ∧
      blockRatioSum α β lamR T σ = ∑ τ ∈ blockRWords T V σ, ratioTerm α β lamR τ := by
  constructor
  · unfold blockRatioSum
    change (∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamV τ) = _
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro τ hτ hτnot
    have hblock := mem_staircaseBlock.mp hτ
    have hnotlist : ¬ OtherColorVList (tripartiteWord T V τ) := by
      intro hlist
      apply hτnot
      exact mem_blockVWords_iff.mpr ⟨hblock, mem_globalVWords_iff.mpr hlist⟩
    unfold ratioTerm
    rw [ite_eq_right]
    intro hsupported
    apply hnotlist
    exact otherColorVList_of_ratioV_qSix hP hTmin hVmin hRmin
      hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
      hunique hsupported.1 hsupported.2
  · unfold blockRatioSum
    change (∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamR τ) = _
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro τ hτ hτnot
    have hblock := mem_staircaseBlock.mp hτ
    have hnotlist : ¬ OtherColorRList (tripartiteWord T V τ) := by
      intro hlist
      apply hτnot
      exact mem_blockRWords_iff.mpr ⟨hblock, mem_globalRWords_iff.mpr hlist⟩
    unfold ratioTerm
    rw [ite_eq_right]
    intro hsupported
    apply hnotlist
    exact otherColorRList_of_ratioR_qSix hP hTmin hVmin hRmin
      hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
      hunique hsupported.1 hsupported.2

/-- One block's color difference is exactly its fiber of the patched global
asymmetry sum. -/
theorem blockRatioDifference_eq_globalFiber_qSix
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
    (σ : Equiv.Perm (Fin 12)) :
    blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ =
      ∑ τ ∈ (globalVWords T V).filter
        (fun τ => staircaseBlock T τ = staircaseBlock T σ),
        (ratioTerm α β lamR (globalOtherColorMate T V τ) -
          ratioTerm α β lamV τ) := by
  have hsums := blockRatioSums_eq_admissible_qSix hP hTmin hVmin hRmin
    hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV hunique σ
  calc
    blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ =
        (∑ τ ∈ blockVWords T V σ,
          ratioTerm α β lamR (globalOtherColorMate T V τ)) -
        ∑ τ ∈ blockVWords T V σ, ratioTerm α β lamV τ := by
      rw [hsums.1, hsums.2, sum_globalMate_ratioTerm_blockVWords]
    _ = ∑ τ ∈ blockVWords T V σ,
        (ratioTerm α β lamR (globalOtherColorMate T V τ) -
          ratioTerm α β lamV τ) := by
      rw [Finset.sum_sub_distrib]
    _ = ∑ τ ∈ (globalVWords T V).filter
        (fun τ => staircaseBlock T τ = staircaseBlock T σ),
        (ratioTerm α β lamR (globalOtherColorMate T V τ) -
          ratioTerm α β lamV τ) := by
      rw [globalVFiber_eq_blockVWords]

set_option maxHeartbeats 800000 in
/-- **Full global cross-block decomposition.**  Every patched global summand
is retained exactly once.  The indices are the actual root staircase blocks
that meet the global `V`-admissible words. -/
theorem globalTransportedAsymmetry_eq_sum_blockRatioDifferences_qSix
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
    globalTransportedAsymmetry α β lamV lamR T V =
      ∑ B ∈ (globalVWords T V).image (staircaseBlock T),
        ((∑ τ ∈ B, ratioTerm α β lamR τ) - ∑ τ ∈ B, ratioTerm α β lamV τ) := by
  have hdecomp := Finset.sum_image'
    (s := globalVWords T V) (g := staircaseBlock T)
    (f := fun B => (∑ τ ∈ B, ratioTerm α β lamR τ) -
      ∑ τ ∈ B, ratioTerm α β lamV τ)
    (h := fun τ => ratioTerm α β lamR (globalOtherColorMate T V τ) -
      ratioTerm α β lamV τ)
    (fun σ _hσ => by
      change blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ =
        ∑ τ ∈ (globalVWords T V).filter
          (fun τ => staircaseBlock T τ = staircaseBlock T σ),
          (ratioTerm α β lamR (globalOtherColorMate T V τ) -
            ratioTerm α β lamV τ)
      exact blockRatioDifference_eq_globalFiber_qSix hP hTmin hVmin hRmin
        hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV hunique σ)
  exact hdecomp.symm


/-- Root-free two-color equations give the color-difference/source-sum
identity without selecting a transported involution. -/
theorem scalarDefect_mul_blockRatioDifference_of_rootFree {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    {lamT lamV lamR : F} (σ : Equiv.Perm (Fin m))
    (hcolors : ∀ τ, β τ = lamT * α τ ∨ β τ = lamV * α τ ∨
      β τ = lamR * α τ)
    (hT : partSum β T σ = lamT * partSum α T σ)
    (hRneV : lamR ≠ lamV)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ) :
    (lamV - lamR) *
        (blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ) =
      (lamV + lamR - 2 * lamT) * partSum α T σ := by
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
  exact ratioSum_sub_mul_eq_scalarDefect_mul_partSum σ hdecomp.1 hrel

set_option maxHeartbeats 200000 in
/-- **No lone nonzero block in the zero-global-asymmetry branch.**  A detected
root-free block with nonzero scalar defect has nonzero color difference.  If
the complete patched global asymmetry vanishes, a different actual block must
also have nonzero color difference.  The theorem neither bounds the number of
further blocks nor asserts that any individual residual double coset survives. -/
theorem exists_different_block_with_nonzero_ratioDifference_of_globalZero_qSix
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
    {σ : Equiv.Perm (Fin 12)} (hσ : σ ∈ globalVWords T V)
    (hpart : partSum α T σ ≠ 0)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ)
    (hdefect : lamV + lamR - 2 * lamT ≠ 0)
    (hglobal : globalTransportedAsymmetry α β lamV lamR T V = 0) :
    ∃ B ∈ (globalVWords T V).image (staircaseBlock T),
      B ≠ staircaseBlock T σ ∧
        ((∑ τ ∈ B, ratioTerm α β lamR τ) - ∑ τ ∈ B, ratioTerm α β lamV τ) ≠ 0 := by
  let D : Finset (Equiv.Perm (Fin 12)) → F := fun B =>
    (∑ τ ∈ B, ratioTerm α β lamR τ) - ∑ τ ∈ B, ratioTerm α β lamV τ
  have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  have hid := scalarDefect_mul_blockRatioDifference_of_rootFree σ hcolors (hT σ)
    hRneV hfree
  have hDσ : D (staircaseBlock T σ) ≠ 0 := by
    intro hzero
    have hprod : (lamV - lamR) *
        (blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ) ≠ 0 := by
      rw [hid]
      exact mul_ne_zero hdefect hpart
    apply hprod
    change (lamV - lamR) * D (staircaseBlock T σ) = 0
    rw [hzero, mul_zero]
  have hσmem : staircaseBlock T σ ∈ (globalVWords T V).image (staircaseBlock T) :=
    Finset.mem_image_of_mem _ hσ
  by_contra hno
  have hzero : ∀ B ∈ (globalVWords T V).image (staircaseBlock T),
      B ≠ staircaseBlock T σ → D B = 0 := by
    intro B hB hne
    by_contra hDB
    exact hno ⟨B, hB, hne, hDB⟩
  have hsum : (∑ B ∈ (globalVWords T V).image (staircaseBlock T), D B) =
      D (staircaseBlock T σ) :=
    Finset.sum_eq_single_of_mem _ hσmem hzero
  have hdecomp := globalTransportedAsymmetry_eq_sum_blockRatioDifferences_qSix
    hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
    hT hV hR hne hRneT hRneV hunique
  have hDzero : D (staircaseBlock T σ) = 0 := by
    rw [← hsum, ← hdecomp]
    exact hglobal
  exact hDσ hDzero


set_option maxHeartbeats 800000 in
/-- **Zero-total global trichotomy with an actual cross-block consequence.**
In the fully cancelling global-color branch, a detected root-free block and
failure of the scalar identity force a different block with nonzero color
difference.  The required admissible `V`-word is constructed, not assumed. -/
theorem scalarIdentity_or_globalNonzero_or_crossBlockCancellation_of_zeroTotal_qSix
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
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ)
    (hαtotal : (∑ σ, α σ) = 0) (hβtotal : (∑ σ, β σ) = 0) :
    lamV + lamR = 2 * lamT ∨
      globalTransportedAsymmetry α β lamV lamR T V ≠ 0 ∨
        ((totalRatioSum α β lamV = 0 ∧ totalRatioSum α β lamR = 0 ∧
          totalRatioSum α β lamT = 0) ∧
        ∃ B ∈ (globalVWords T V).image (staircaseBlock T),
          B ≠ staircaseBlock T σ ∧
            ((∑ τ ∈ B, ratioTerm α β lamR τ) -
              ∑ τ ∈ B, ratioTerm α β lamV τ) ≠ 0) := by
  by_cases hscalar : lamV + lamR = 2 * lamT
  · exact Or.inl hscalar
  · right
    by_cases hglobal : globalTransportedAsymmetry α β lamV lamR T V = 0
    · right
      have hdefect : lamV + lamR - 2 * lamT ≠ 0 := sub_ne_zero.mpr hscalar
      have hsums := (globalAsymmetry_eq_zero_iff_colorSums_eq_zero_of_zeroTotal
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique hαtotal hβtotal hdefect).mp hglobal
      have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
        hP hT hV hR hunique
      obtain ⟨⟨τV, hblock, hαV, hratioV⟩, _hRsupport⟩ :=
        exists_both_otherRatios_of_rootFree_block hcolors hne hRneT.symm hT hpart hfree
      have hlist := otherColorVList_of_ratioV_qSix hP hTmin hVmin hRmin
        hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
        hunique hαV hratioV
      have hτglobal : τV ∈ globalVWords T V := mem_globalVWords_iff.mpr hlist
      have hpartτ : partSum α T τV ≠ 0 := by
        rw [← partSum_congr α hblock]
        exact hpart
      have hfreeτ : ∀ τ, SameBlock T τV τ → α τ ≠ 0 → β τ ≠ lamT * α τ := by
        intro τ hτ hατ
        exact hfree τ (sameBlock_trans hblock hτ) hατ
      have hex := exists_different_block_with_nonzero_ratioDifference_of_globalZero_qSix
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique hτglobal hpartτ hfreeτ hdefect hglobal
      have hblocks : staircaseBlock T τV = staircaseBlock T σ :=
        staircaseBlock_eq_iff.mpr (sameBlock_symm hblock)
      rw [hblocks] at hex
      exact ⟨hsums, hex⟩
    · exact Or.inl hglobal


/-- The patched mate also preserves the root block in the `R`-to-`V`
direction, by involutivity and the already proved `V`-direction. -/
theorem sameBlock_globalOtherColorMate_of_r {T V : Finset (Fin 12)}
    {σ : Equiv.Perm (Fin 12)} (hlist : OtherColorRList (tripartiteWord T V σ)) :
    SameBlock T σ (globalOtherColorMate T V σ) := by
  have hmateV : globalOtherColorMate T V σ ∈ globalVWords T V :=
    globalOtherColorMate_mem_v_of_r (mem_globalRWords_iff.mpr hlist)
  have hmateList := mem_globalVWords_iff.mp hmateV
  have hblock := sameBlock_globalOtherColorMate
    (T := T) (V := V) (σ := globalOtherColorMate T V σ)
    (τ := globalOtherColorMate T V σ)
    (sameBlock_refl T (globalOtherColorMate T V σ)) hmateList
  have hreturn : globalOtherColorMate T V (globalOtherColorMate T V σ) = σ :=
    globalOtherColorMate_involutive_of_r hlist
  rw [hreturn] at hblock
  exact sameBlock_symm hblock

/-- The global fiber over an actual block is exactly its admissible `R`-set. -/
theorem globalRFiber_eq_blockRWords (T V : Finset (Fin 12))
    (σ : Equiv.Perm (Fin 12)) :
    (globalRWords T V).filter
      (fun τ => staircaseBlock T τ = staircaseBlock T σ) = blockRWords T V σ := by
  ext τ
  constructor
  · intro hτ
    have hdata := Finset.mem_filter.mp hτ
    have hblock : SameBlock T τ σ := staircaseBlock_eq_iff.mp hdata.2
    exact mem_blockRWords_iff.mpr ⟨sameBlock_symm hblock, hdata.1⟩
  · intro hτ
    have hdata := mem_blockRWords_iff.mp hτ
    exact Finset.mem_filter.mpr ⟨hdata.2,
      staircaseBlock_eq_iff.mpr (sameBlock_symm hdata.1)⟩

/-- The patched global mate identifies the block index sets for the two
non-root colors. -/
theorem globalVBlocks_eq_globalRBlocks (T V : Finset (Fin 12)) :
    (globalVWords T V).image (staircaseBlock T) =
      (globalRWords T V).image (staircaseBlock T) := by
  ext B
  constructor
  · intro hB
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hB
    have hlist := mem_globalVWords_iff.mp hσ
    have hmateR := globalOtherColorMate_mem_r_of_v hσ
    refine Finset.mem_image.mpr ⟨globalOtherColorMate T V σ, hmateR, ?_⟩
    exact staircaseBlock_eq_iff.mpr
      (sameBlock_symm (sameBlock_globalOtherColorMate (sameBlock_refl T σ) hlist))
  · intro hB
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hB
    have hlist := mem_globalRWords_iff.mp hσ
    have hmateV := globalOtherColorMate_mem_v_of_r hσ
    refine Finset.mem_image.mpr ⟨globalOtherColorMate T V σ, hmateV, ?_⟩
    exact staircaseBlock_eq_iff.mpr
      (sameBlock_symm (sameBlock_globalOtherColorMate_of_r hlist))

/-- If the scalar defect is nonzero, vanishing of one block's color
difference forces both of its supported-ratio sums to vanish. -/
theorem colorSums_eq_zero_of_ratioDifference_eq_zero_qSix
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
    (hdefect : lamV + lamR - 2 * lamT ≠ 0)
    {σ : Equiv.Perm (Fin 12)}
    (hzero : blockRatioSum α β lamR T σ - blockRatioSum α β lamV T σ = 0) :
    blockRatioSum α β lamV T σ = 0 ∧ blockRatioSum α β lamR T σ = 0 := by
  have heq : blockRatioSum α β lamR T σ = blockRatioSum α β lamV T σ :=
    sub_eq_zero.mp hzero
  by_cases hCV : blockRatioSum α β lamV T σ = 0
  · exact ⟨hCV, heq.trans hCV⟩
  · exfalso
    change (∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamV τ) ≠ 0 at hCV
    obtain ⟨τ, hτmem, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hCV
    have hτblock := mem_staircaseBlock.mp hτmem
    have hsupported : α τ ≠ 0 ∧ β τ = lamV * α τ := by
      unfold ratioTerm at hterm
      split_ifs at hterm with h
      · exact h
      · exact (hterm rfl).elim
    have hfree : ∀ ρ, SameBlock T σ ρ → α ρ ≠ 0 → β ρ ≠ lamT * α ρ := by
      intro ρ hρ hαρ hratioT
      have hρτ : SameBlock T ρ τ := sameBlock_trans (sameBlock_symm hρ) hτblock
      have hzeroτ := eq_zero_of_sameBlock_of_otherRatio_qSix
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique hαρ hratioT hρτ
        (Or.inl hsupported.2)
      exact hsupported.1 hzeroτ
    have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
      hP hT hV hR hunique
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
          rw [hT σ]
          ring
    rw [heq] at hrel
    have hprod : (lamV + lamR - 2 * lamT) * blockRatioSum α β lamV T σ = 0 := by
      linear_combination hrel
    have hCVzero : blockRatioSum α β lamV T σ = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hdefect
    exact hCV hCVzero

set_option maxHeartbeats 800000 in
/-- Both global non-root color sums decompose over the same actual block
index set as the global asymmetry. -/
theorem globalColorSums_eq_sum_blockRatioSums_qSix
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
    globalVRatioSum α β lamV T V =
        ∑ B ∈ (globalVWords T V).image (staircaseBlock T),
          ∑ τ ∈ B, ratioTerm α β lamV τ ∧
      globalRRatioSum α β lamR T V =
        ∑ B ∈ (globalVWords T V).image (staircaseBlock T),
          ∑ τ ∈ B, ratioTerm α β lamR τ := by
  have hVdecomp := Finset.sum_image'
    (s := globalVWords T V) (g := staircaseBlock T)
    (f := fun B => ∑ τ ∈ B, ratioTerm α β lamV τ)
    (h := fun τ => ratioTerm α β lamV τ)
    (fun σ _hσ => by
      have hsums := blockRatioSums_eq_admissible_qSix hP hTmin hVmin hRmin
        hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV hunique σ
      change blockRatioSum α β lamV T σ =
        ∑ τ ∈ (globalVWords T V).filter
          (fun τ => staircaseBlock T τ = staircaseBlock T σ), ratioTerm α β lamV τ
      rw [hsums.1, globalVFiber_eq_blockVWords])
  have hRdecomp := Finset.sum_image'
    (s := globalRWords T V) (g := staircaseBlock T)
    (f := fun B => ∑ τ ∈ B, ratioTerm α β lamR τ)
    (h := fun τ => ratioTerm α β lamR τ)
    (fun σ _hσ => by
      have hsums := blockRatioSums_eq_admissible_qSix hP hTmin hVmin hRmin
        hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV hunique σ
      change blockRatioSum α β lamR T σ =
        ∑ τ ∈ (globalRWords T V).filter
          (fun τ => staircaseBlock T τ = staircaseBlock T σ), ratioTerm α β lamR τ
      rw [hsums.2, globalRFiber_eq_blockRWords])
  constructor
  · exact hVdecomp.symm
  · rw [globalVBlocks_eq_globalRBlocks]
    exact hRdecomp.symm


set_option maxHeartbeats 800000 in
/-- **Third block or exact two-block vector cancellation.**  Under zero
global asymmetry and zero global non-root color sums, a detected root-free
block with nonzero scalar defect either has two further distinct nonzero block
contributions, or one further block with which all three displayed block
quantities cancel exactly. -/
theorem threeBlocks_or_exactTwoBlockColorCancellation_of_zeroGlobal_qSix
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
    {σ : Equiv.Perm (Fin 12)} (hσ : σ ∈ globalVWords T V)
    (hpart : partSum α T σ ≠ 0)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ)
    (hdefect : lamV + lamR - 2 * lamT ≠ 0)
    (hglobal : globalTransportedAsymmetry α β lamV lamR T V = 0)
    (hVglobal : globalVRatioSum α β lamV T V = 0)
    (hRglobal : globalRRatioSum α β lamR T V = 0) :
    (∃ B₁ ∈ (globalVWords T V).image (staircaseBlock T),
      B₁ ≠ staircaseBlock T σ ∧
        ((∑ τ ∈ B₁, ratioTerm α β lamR τ) - ∑ τ ∈ B₁, ratioTerm α β lamV τ) ≠ 0 ∧
      ∃ B₂ ∈ (globalVWords T V).image (staircaseBlock T),
        B₂ ≠ staircaseBlock T σ ∧ B₂ ≠ B₁ ∧
          ((∑ τ ∈ B₂, ratioTerm α β lamR τ) - ∑ τ ∈ B₂, ratioTerm α β lamV τ) ≠ 0) ∨
    (∃ B₁ ∈ (globalVWords T V).image (staircaseBlock T),
      B₁ ≠ staircaseBlock T σ ∧
      (((∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamR τ) -
          ∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamV τ) +
        ((∑ τ ∈ B₁, ratioTerm α β lamR τ) - ∑ τ ∈ B₁, ratioTerm α β lamV τ) = 0) ∧
      ((∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamV τ) +
        (∑ τ ∈ B₁, ratioTerm α β lamV τ) = 0) ∧
      ((∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamR τ) +
        (∑ τ ∈ B₁, ratioTerm α β lamR τ) = 0)) := by
  let D : Finset (Equiv.Perm (Fin 12)) → F := fun B =>
    (∑ τ ∈ B, ratioTerm α β lamR τ) - ∑ τ ∈ B, ratioTerm α β lamV τ
  let CV : Finset (Equiv.Perm (Fin 12)) → F := fun B =>
    ∑ τ ∈ B, ratioTerm α β lamV τ
  let CR : Finset (Equiv.Perm (Fin 12)) → F := fun B =>
    ∑ τ ∈ B, ratioTerm α β lamR τ
  have hB₀ : staircaseBlock T σ ∈ (globalVWords T V).image (staircaseBlock T) :=
    Finset.mem_image_of_mem _ hσ
  obtain ⟨B₁, hB₁, hB₁₀, hD₁⟩ :=
    exists_different_block_with_nonzero_ratioDifference_of_globalZero_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hσ hpart hfree hdefect hglobal
  change D B₁ ≠ 0 at hD₁
  by_cases hthird : ∃ B₂ ∈ (globalVWords T V).image (staircaseBlock T),
      B₂ ≠ staircaseBlock T σ ∧ B₂ ≠ B₁ ∧ D B₂ ≠ 0
  · obtain ⟨B₂, hB₂, hB₂₀, hB₂₁, hD₂⟩ := hthird
    exact Or.inl ⟨B₁, hB₁, hB₁₀, hD₁, B₂, hB₂, hB₂₀, hB₂₁, hD₂⟩
  · right
    refine ⟨B₁, hB₁, hB₁₀, ?_⟩
    have hzero : ∀ C ∈ (globalVWords T V).image (staircaseBlock T),
        C ≠ staircaseBlock T σ ∧ C ≠ B₁ → D C = 0 := by
      intro C hC hne
      by_contra hDC
      exact hthird ⟨C, hC, hne.1, hne.2, hDC⟩
    have hsumD : (∑ B ∈ (globalVWords T V).image (staircaseBlock T), D B) =
        D (staircaseBlock T σ) + D B₁ :=
      Finset.sum_eq_add_of_mem _ _ hB₀ hB₁ (Ne.symm hB₁₀) hzero
    have hdecompD := globalTransportedAsymmetry_eq_sum_blockRatioDifferences_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique
    have hglobalD : (∑ B ∈ (globalVWords T V).image (staircaseBlock T), D B) = 0 := by
      rw [← hdecompD]
      exact hglobal
    have hDpair : D (staircaseBlock T σ) + D B₁ = 0 := by
      rw [← hsumD]
      exact hglobalD
    have hcolors : ∀ C ∈ (globalVWords T V).image (staircaseBlock T),
        D C = 0 → CV C = 0 ∧ CR C = 0 := by
      intro C hC hDC
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hC
      change blockRatioSum α β lamV T τ = 0 ∧ blockRatioSum α β lamR T τ = 0
      apply colorSums_eq_zero_of_ratioDifference_eq_zero_qSix
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique hdefect
      exact hDC
    have hzeroV : ∀ C ∈ (globalVWords T V).image (staircaseBlock T),
        C ≠ staircaseBlock T σ ∧ C ≠ B₁ → CV C = 0 := by
      intro C hC hne
      exact (hcolors C hC (hzero C hC hne)).1
    have hzeroR : ∀ C ∈ (globalVWords T V).image (staircaseBlock T),
        C ≠ staircaseBlock T σ ∧ C ≠ B₁ → CR C = 0 := by
      intro C hC hne
      exact (hcolors C hC (hzero C hC hne)).2
    have hsumV : (∑ B ∈ (globalVWords T V).image (staircaseBlock T), CV B) =
        CV (staircaseBlock T σ) + CV B₁ :=
      Finset.sum_eq_add_of_mem _ _ hB₀ hB₁ (Ne.symm hB₁₀) hzeroV
    have hsumR : (∑ B ∈ (globalVWords T V).image (staircaseBlock T), CR B) =
        CR (staircaseBlock T σ) + CR B₁ :=
      Finset.sum_eq_add_of_mem _ _ hB₀ hB₁ (Ne.symm hB₁₀) hzeroR
    have hdecompColors := globalColorSums_eq_sum_blockRatioSums_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique
    have hglobalV : (∑ B ∈ (globalVWords T V).image (staircaseBlock T), CV B) = 0 := by
      rw [← hdecompColors.1]
      exact hVglobal
    have hglobalR : (∑ B ∈ (globalVWords T V).image (staircaseBlock T), CR B) = 0 := by
      rw [← hdecompColors.2]
      exact hRglobal
    have hVpair : CV (staircaseBlock T σ) + CV B₁ = 0 := by
      rw [← hsumV]
      exact hglobalV
    have hRpair : CR (staircaseBlock T σ) + CR B₁ = 0 := by
      rw [← hsumR]
      exact hglobalR
    exact ⟨hDpair, hVpair, hRpair⟩


set_option maxHeartbeats 800000 in
/-- Zero-total capstone with the sharp three-block/two-block-vector
alternative in the fully cancelling global-color branch. -/
theorem scalarIdentity_or_globalNonzero_or_threeBlocksOrExactPair_of_zeroTotal_qSix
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
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ)
    (hαtotal : (∑ σ, α σ) = 0) (hβtotal : (∑ σ, β σ) = 0) :
    lamV + lamR = 2 * lamT ∨
      globalTransportedAsymmetry α β lamV lamR T V ≠ 0 ∨
        ((totalRatioSum α β lamV = 0 ∧ totalRatioSum α β lamR = 0 ∧
          totalRatioSum α β lamT = 0) ∧
        ((∃ B₁ ∈ (globalVWords T V).image (staircaseBlock T),
          B₁ ≠ staircaseBlock T σ ∧
            ((∑ τ ∈ B₁, ratioTerm α β lamR τ) -
              ∑ τ ∈ B₁, ratioTerm α β lamV τ) ≠ 0 ∧
          ∃ B₂ ∈ (globalVWords T V).image (staircaseBlock T),
            B₂ ≠ staircaseBlock T σ ∧ B₂ ≠ B₁ ∧
              ((∑ τ ∈ B₂, ratioTerm α β lamR τ) -
                ∑ τ ∈ B₂, ratioTerm α β lamV τ) ≠ 0) ∨
        (∃ B₁ ∈ (globalVWords T V).image (staircaseBlock T),
          B₁ ≠ staircaseBlock T σ ∧
          (((∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamR τ) -
              ∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamV τ) +
            ((∑ τ ∈ B₁, ratioTerm α β lamR τ) -
              ∑ τ ∈ B₁, ratioTerm α β lamV τ) = 0) ∧
          ((∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamV τ) +
            (∑ τ ∈ B₁, ratioTerm α β lamV τ) = 0) ∧
          ((∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamR τ) +
            (∑ τ ∈ B₁, ratioTerm α β lamR τ) = 0)))) := by
  by_cases hscalar : lamV + lamR = 2 * lamT
  · exact Or.inl hscalar
  · right
    by_cases hglobal : globalTransportedAsymmetry α β lamV lamR T V = 0
    · right
      have hdefect : lamV + lamR - 2 * lamT ≠ 0 := sub_ne_zero.mpr hscalar
      have hsums := (globalAsymmetry_eq_zero_iff_colorSums_eq_zero_of_zeroTotal
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique hαtotal hβtotal hdefect).mp hglobal
      have hpatterns := globalVRatioSum_eq_totalRatioSum_and_globalRRatioSum_eq
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique
      have hVglobal : globalVRatioSum α β lamV T V = 0 := hpatterns.1.trans hsums.1
      have hRglobal : globalRRatioSum α β lamR T V = 0 :=
        hpatterns.2.trans hsums.2.1
      have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
        hP hT hV hR hunique
      obtain ⟨⟨τV, hblock, hαV, hratioV⟩, _hRsupport⟩ :=
        exists_both_otherRatios_of_rootFree_block hcolors hne hRneT.symm hT hpart hfree
      have hlist := otherColorVList_of_ratioV_qSix hP hTmin hVmin hRmin
        hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
        hunique hαV hratioV
      have hτglobal : τV ∈ globalVWords T V := mem_globalVWords_iff.mpr hlist
      have hpartτ : partSum α T τV ≠ 0 := by
        rw [← partSum_congr α hblock]
        exact hpart
      have hfreeτ : ∀ τ, SameBlock T τV τ → α τ ≠ 0 → β τ ≠ lamT * α τ := by
        intro τ hτ hατ
        exact hfree τ (sameBlock_trans hblock hτ) hατ
      have hex := threeBlocks_or_exactTwoBlockColorCancellation_of_zeroGlobal_qSix
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique hτglobal hpartτ hfreeτ hdefect
        hglobal hVglobal hRglobal
      have hblocks : staircaseBlock T τV = staircaseBlock T σ :=
        staircaseBlock_eq_iff.mpr (sameBlock_symm hblock)
      rw [hblocks] at hex
      exact ⟨hsums, hex⟩
    · exact Or.inl hglobal

end Zpd.PaperM2.Q6GlobalCrossBlock
