import Research.Zpd.PaperNullstellensatzM2Q6TransportedAsymmetry

/-!
# A two-orbit obstruction to supported-pair symmetry

The q=6 transported-asymmetry theorem permits a one-sided supported word.
This module shows that the stronger conclusion requiring two supported mates
is false even with a nonzero root-free block, the exact root scalar, both
non-root support colors, and zero residual block sum.  Two supported words
lie in different involution orbits and both transported mates have coefficient
zero.  This is a scoped block model, not a global `PartitionProp` model.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6TransportedOrphanObstruction

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.Q6TripartiteColorGeometry
open Zpd.PaperM2.Q6OtherColorBlockGeometry
open Zpd.PaperM2.Q6TransportedInvolution
open Zpd.PaperM2.Q6TransportedAsymmetry

universe u
variable {F : Type u} [Field F]

/-- The second table pattern has two color-one positions in one root gap. -/
def orphanPattern : List (Fin 3) := [0, 1, 2, 0, 1, 2, 0, 1, 2, 2, 1, 0]

/-- Its root and color-one label sets. -/
def orphanT : Finset (Fin 12) := {0, 3, 6, 11}
def orphanV : Finset (Fin 12) := {1, 4, 7, 10}

/-- Its canonical transported position involution. -/
def orphanXi : Equiv.Perm (Fin 12) := otherColorPositionInvolution orphanPattern

/-- Membership in the exact sixteen-type table. -/
theorem orphanPattern_mem :
    (([0, 2, 2, 4, 0] : List ℕ), orphanPattern) ∈ otherColorVTable := by
  exact of_decide_eq_true rfl

/-- The canonical involution preserves the root block. -/
theorem orphanXi_sameBlock : SameBlock orphanT 1 orphanXi := by
  have h := otherColorPositionInvolution_sameBlock _ orphanPattern_mem
  unfold SameBlock before at h ⊢
  exact of_decide_eq_true rfl

/-- The canonical involution is nontrivial. -/
theorem orphanXi_ne_one : orphanXi ≠ 1 := by
  exact of_decide_eq_false rfl

/-- Swap two color-one positions inside the same root gap. -/
def orphanPi : Equiv.Perm (Fin 12) := Equiv.swap 7 10

/-- A color-two word in a second orbit of the transported involution. -/
def orphanR : Equiv.Perm (Fin 12) := orphanXi * orphanPi

/-- The second orbit is distinct from the identity. -/
theorem orphanR_ne_one : orphanR ≠ 1 := by
  exact of_decide_eq_false rfl

/-- The auxiliary position swap is nontrivial. -/
theorem orphanPi_ne_one : orphanPi ≠ 1 := by
  exact of_decide_eq_false rfl

/-- The first mate is not the second supported word. -/
theorem orphanXi_ne_orphanR : orphanXi ≠ orphanR := by
  exact of_decide_eq_false rfl

/-- The second mate is not the identity or the second supported word. -/
theorem orphanPi_ne_orphanR : orphanPi ≠ orphanR := by
  exact of_decide_eq_false rfl

/-- The position swap preserves the canonical root staircase block. -/
theorem orphanPi_sameBlock : SameBlock orphanT 1 orphanPi := by
  unfold SameBlock before orphanPi orphanT
  exact of_decide_eq_true rfl

/-- The second supported word lies in the canonical root staircase block. -/
theorem orphanR_sameBlock : SameBlock orphanT 1 orphanR := by
  have hξmem : orphanXi ∈ blockSubgroup orphanT 1 :=
    (mem_blockSubgroup_iff orphanT 1 orphanXi).mpr orphanXi_sameBlock
  have hπmem : orphanPi ∈ blockSubgroup orphanT 1 :=
    (mem_blockSubgroup_iff orphanT 1 orphanPi).mpr orphanPi_sameBlock
  have hprod := mul_mem hξmem hπmem
  have hblock := (mem_blockSubgroup_iff orphanT 1 orphanR).mp hprod
  simpa only [one_mul] using hblock

/-- The auxiliary position swap preserves the canonical color-one word. -/
theorem orphanPi_colorWord :
    List.ofFn (fun i => tripartiteColor orphanT orphanV (orphanPi i)) =
      orphanPattern := by
  exact of_decide_eq_true rfl

/-- The second supported word has the canonical color-two word. -/
theorem orphanR_colorWord :
    List.ofFn (fun i => tripartiteColor orphanT orphanV (orphanR i)) =
      orphanPattern.map swapVR := by
  exact of_decide_eq_true rfl

/-- Left action by the position involution is the transported action at the
identity anchor. -/
theorem transported_one_eq_mul (τ : Equiv.Perm (Fin 12)) :
    transportedBlockInvolution 1 orphanXi τ = orphanXi * τ := by
  unfold transportedBlockInvolution
  group

/-- The two supported words have zero-coefficient mates in the model below. -/
theorem transported_orphanR :
    transportedBlockInvolution 1 orphanXi orphanR = orphanPi := by
  rw [transported_one_eq_mul]
  unfold orphanR
  have hξ : orphanXi * orphanXi = 1 :=
    otherColorPositionInvolution_involutive orphanPattern_mem
  calc
    orphanXi * (orphanXi * orphanPi) =
        (orphanXi * orphanXi) * orphanPi := by group
    _ = orphanPi := by rw [hξ, one_mul]

/-- The identity has the chosen color-one table pattern. -/
theorem orphanOne_colorWord :
    List.ofFn (fun i => tripartiteColor orphanT orphanV
      ((1 : Equiv.Perm (Fin 12)) i)) = orphanPattern := by
  exact of_decide_eq_true rfl

/-- Source coefficients supported on one word in each of two distinct orbits. -/
noncomputable def orphanAlpha (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12)) : F :=
  if τ = 1 then lamR - lamT else if τ = orphanR then -(lamV - lamT) else 0

/-- Target coefficients using the two non-root ratios on those words. -/
noncomputable def orphanBeta (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12)) : F :=
  if τ = 1 then lamV * (lamR - lamT)
    else if τ = orphanR then lamR * (-(lamV - lamT)) else 0

/-- Support bound for the source model. -/
theorem orphanAlpha_support (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12)) (hτ : orphanAlpha lamT lamV lamR τ ≠ 0) :
    τ = 1 ∨ τ = orphanR := by
  by_cases hone : τ = 1
  · exact Or.inl hone
  · by_cases hR : τ = orphanR
    · exact Or.inr hR
    · unfold orphanAlpha at hτ
      rw [ite_eq_right hone, ite_eq_right hR] at hτ
      exact (hτ rfl).elim

/-- Support bound for the target model. -/
theorem orphanBeta_support (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12)) (hτ : orphanBeta lamT lamV lamR τ ≠ 0) :
    τ = 1 ∨ τ = orphanR := by
  by_cases hone : τ = 1
  · exact Or.inl hone
  · by_cases hR : τ = orphanR
    · exact Or.inr hR
    · unfold orphanBeta at hτ
      rw [ite_eq_right hone, ite_eq_right hR] at hτ
      exact (hτ rfl).elim

/-- Source block sum of the two-orbit model. -/
theorem partSum_orphanAlpha (lamT lamV lamR : F) :
    partSum (orphanAlpha lamT lamV lamR) orphanT 1 = lamR - lamV := by
  have hne : (1 : Equiv.Perm (Fin 12)) ≠ orphanR := orphanR_ne_one.symm
  rw [partSum_eq_pair_of_support hne (sameBlock_refl _ _) orphanR_sameBlock
    (orphanAlpha_support lamT lamV lamR)]
  unfold orphanAlpha
  rw [ite_eq_left rfl, ite_eq_right orphanR_ne_one, ite_eq_left rfl]
  ring

/-- Target block sum of the two-orbit model. -/
theorem partSum_orphanBeta (lamT lamV lamR : F) :
    partSum (orphanBeta lamT lamV lamR) orphanT 1 =
      lamV * (lamR - lamT) - lamR * (lamV - lamT) := by
  have hne : (1 : Equiv.Perm (Fin 12)) ≠ orphanR := orphanR_ne_one.symm
  rw [partSum_eq_pair_of_support hne (sameBlock_refl _ _) orphanR_sameBlock
    (orphanBeta_support lamT lamV lamR)]
  unfold orphanBeta
  rw [ite_eq_left rfl, ite_eq_right orphanR_ne_one, ite_eq_left rfl]
  ring

/-- The residual at the first supported word is nonzero whenever the three
scalars are distinct. -/
theorem residual_orphanOne (lamT lamV lamR : F) :
    residual (orphanAlpha lamT lamV lamR) (orphanBeta lamT lamV lamR)
      lamT 1 = (lamV - lamT) * (lamR - lamT) := by
  unfold Zpd.PaperM2.PartitionKernel.residual
  change orphanBeta lamT lamV lamR 1 - lamT * orphanAlpha lamT lamV lamR 1 = _
  unfold orphanAlpha orphanBeta
  rw [ite_eq_left rfl, ite_eq_left rfl]
  ring

/-- The residual at the second supported word has the opposite sign. -/
theorem residual_orphanR (lamT lamV lamR : F) :
    residual (orphanAlpha lamT lamV lamR) (orphanBeta lamT lamV lamR)
      lamT orphanR = -(lamV - lamT) * (lamR - lamT) := by
  unfold Zpd.PaperM2.PartitionKernel.residual
  change orphanBeta lamT lamV lamR orphanR -
    lamT * orphanAlpha lamT lamV lamR orphanR = _
  unfold orphanAlpha orphanBeta
  rw [ite_eq_right orphanR_ne_one, ite_eq_left rfl,
    ite_eq_right orphanR_ne_one, ite_eq_left rfl]
  ring

/-- The mate of the first supported word is the unused canonical involution. -/
theorem transported_orphanOne :
    transportedBlockInvolution 1 orphanXi 1 = orphanXi := by
  rw [transported_one_eq_mul, mul_one]

/-- The first supported word has a zero-source mate. -/
theorem orphanAlpha_mate_one (lamT lamV lamR : F) :
    orphanAlpha lamT lamV lamR (transportedBlockInvolution 1 orphanXi 1) = 0 := by
  rw [transported_orphanOne]
  unfold orphanAlpha
  rw [ite_eq_right orphanXi_ne_one, ite_eq_right orphanXi_ne_orphanR]

/-- The second supported word also has a zero-source mate. -/
theorem orphanAlpha_mate_R (lamT lamV lamR : F) :
    orphanAlpha lamT lamV lamR (transportedBlockInvolution 1 orphanXi orphanR) = 0 := by
  rw [transported_orphanR]
  unfold orphanAlpha
  rw [ite_eq_right orphanPi_ne_one, ite_eq_right orphanPi_ne_orphanR]

/-- Every source-supported word is an orphan: its transported mate has source
coefficient zero.  No supported two-sided pair occurs in this model. -/
theorem orphanAlpha_all_support_orphan (lamT lamV lamR : F)
    (τ : Equiv.Perm (Fin 12)) (hτ : orphanAlpha lamT lamV lamR τ ≠ 0) :
    orphanAlpha lamT lamV lamR (transportedBlockInvolution 1 orphanXi τ) = 0 := by
  rcases orphanAlpha_support lamT lamV lamR τ hτ with rfl | rfl
  · exact orphanAlpha_mate_one lamT lamV lamR
  · exact orphanAlpha_mate_R lamT lamV lamR

/-- The model is root-free and has only the two displayed non-root ratios. -/
theorem orphanBeta_ne_root_of_orphanAlpha {lamT lamV lamR : F}
    (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT)
    (τ : Equiv.Perm (Fin 12)) (_hblock : SameBlock orphanT 1 τ)
    (hα : orphanAlpha lamT lamV lamR τ ≠ 0) :
    orphanBeta lamT lamV lamR τ ≠ lamT * orphanAlpha lamT lamV lamR τ := by
  rcases orphanAlpha_support lamT lamV lamR τ hα with rfl | rfl
  · unfold orphanAlpha orphanBeta
    rw [ite_eq_left rfl, ite_eq_left rfl]
    intro heq
    have hgap : lamR - lamT ≠ 0 := sub_ne_zero.mpr hRneT
    have hscalar : lamV = lamT := mul_right_cancel₀ hgap heq
    exact hne hscalar.symm
  · unfold orphanAlpha orphanBeta
    rw [ite_eq_right orphanR_ne_one, ite_eq_left rfl,
      ite_eq_right orphanR_ne_one, ite_eq_left rfl]
    intro heq
    have hgap : -(lamV - lamT) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hne.symm)
    have hscalar : lamR = lamT := mul_right_cancel₀ hgap heq
    exact hRneT hscalar

/-- Every word has one of the three ratio colors, with zero source outside
the two displayed support words. -/
theorem orphan_colors (lamT lamV lamR : F) (τ : Equiv.Perm (Fin 12)) :
    orphanBeta lamT lamV lamR τ = lamT * orphanAlpha lamT lamV lamR τ ∨
      orphanBeta lamT lamV lamR τ = lamV * orphanAlpha lamT lamV lamR τ ∨
      orphanBeta lamT lamV lamR τ = lamR * orphanAlpha lamT lamV lamR τ := by
  by_cases hone : τ = 1
  · subst τ
    exact Or.inr (Or.inl rfl)
  · by_cases hR : τ = orphanR
    · subst τ
      exact Or.inr (Or.inr rfl)
    · left
      unfold orphanAlpha orphanBeta
      rw [ite_eq_right hone, ite_eq_right hR, ite_eq_right hone,
        ite_eq_right hR, mul_zero]

/-- **Sharp two-orbit obstruction.**  The root block is nonzero and
root-free, both non-root support colors occur, the root scalar and zero
residual hold, yet every supported word has zero source coefficient at its
mate.  A nonzero scalar defect also forces nonzero transported asymmetry. -/
theorem twoOrbit_qSix_orphan_obstruction
    {lamT lamV lamR : F} (hne : lamT ≠ lamV) (hRneT : lamR ≠ lamT)
    (hRneV : lamR ≠ lamV) (hdefect : lamV + lamR ≠ 2 * lamT) :
    OtherColorVList (List.ofFn (fun i => tripartiteColor orphanT orphanV
        ((1 : Equiv.Perm (Fin 12)) i))) ∧
      OtherColorRList (List.ofFn (fun i => tripartiteColor orphanT orphanV
        (orphanR i))) ∧
      partSum (orphanAlpha lamT lamV lamR) orphanT 1 ≠ 0 ∧
      partSum (orphanBeta lamT lamV lamR) orphanT 1 =
        lamT * partSum (orphanAlpha lamT lamV lamR) orphanT 1 ∧
      partSum (residual (orphanAlpha lamT lamV lamR)
        (orphanBeta lamT lamV lamR) lamT) orphanT 1 = 0 ∧
      (∀ τ, SameBlock orphanT 1 τ → orphanAlpha lamT lamV lamR τ ≠ 0 →
        orphanBeta lamT lamV lamR τ ≠ lamT * orphanAlpha lamT lamV lamR τ) ∧
      (∀ τ, orphanAlpha lamT lamV lamR τ ≠ 0 →
        orphanAlpha lamT lamV lamR (transportedBlockInvolution 1 orphanXi τ) = 0) ∧
      orphanAlpha lamT lamV lamR 1 ≠ 0 ∧
      orphanAlpha lamT lamV lamR orphanR ≠ 0 ∧
      residual (orphanAlpha lamT lamV lamR) (orphanBeta lamT lamV lamR)
        lamT 1 ≠ 0 ∧
      residual (orphanAlpha lamT lamV lamR) (orphanBeta lamT lamV lamR)
        lamT orphanR ≠ 0 ∧
      blockTransportedAsymmetry (orphanAlpha lamT lamV lamR)
        (orphanBeta lamT lamV lamR) lamV lamR orphanT 1 orphanXi ≠ 0 := by
  have hpart : partSum (orphanAlpha lamT lamV lamR) orphanT 1 ≠ 0 := by
    rw [partSum_orphanAlpha]
    exact sub_ne_zero.mpr hRneV
  have hroot : partSum (orphanBeta lamT lamV lamR) orphanT 1 =
      lamT * partSum (orphanAlpha lamT lamV lamR) orphanT 1 := by
    rw [partSum_orphanAlpha, partSum_orphanBeta]
    ring
  have hfree := orphanBeta_ne_root_of_orphanAlpha hne hRneT
  have hξtwo : orphanXi * orphanXi = 1 :=
    otherColorPositionInvolution_involutive orphanPattern_mem
  have hid := scalarDefect_mul_blockTransportedAsymmetry_of_rootFree
    orphanXi_sameBlock hξtwo (orphan_colors lamT lamV lamR) hroot hRneV hfree
  have hD : blockTransportedAsymmetry (orphanAlpha lamT lamV lamR)
      (orphanBeta lamT lamV lamR) lamV lamR orphanT 1 orphanXi ≠ 0 := by
    intro hzero
    have hprod : (lamV - lamR) * blockTransportedAsymmetry
        (orphanAlpha lamT lamV lamR) (orphanBeta lamT lamV lamR)
        lamV lamR orphanT 1 orphanXi ≠ 0 := by
      rw [hid]
      exact mul_ne_zero (sub_ne_zero.mpr hdefect) hpart
    apply hprod
    rw [hzero, mul_zero]
  refine ⟨?_, ?_, hpart, hroot, ?_, hfree,
    orphanAlpha_all_support_orphan lamT lamV lamR, ?_, ?_, ?_, ?_, hD⟩
  · rw [orphanOne_colorWord]
    exact of_decide_eq_true rfl
  · rw [orphanR_colorWord]
    exact of_decide_eq_true rfl
  · rw [partSum_residual, partSum_orphanAlpha, partSum_orphanBeta]
    ring
  · unfold orphanAlpha
    rw [ite_eq_left rfl]
    exact sub_ne_zero.mpr hRneT
  · unfold orphanAlpha
    rw [ite_eq_right orphanR_ne_one, ite_eq_left rfl]
    exact neg_ne_zero.mpr (sub_ne_zero.mpr hne.symm)
  · rw [residual_orphanOne]
    exact mul_ne_zero (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr hRneT)
  · rw [residual_orphanR]
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hne.symm))
      (sub_ne_zero.mpr hRneT)

end Zpd.PaperM2.Q6TransportedOrphanObstruction
