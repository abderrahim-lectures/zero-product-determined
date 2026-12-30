import Research.Zpd.PaperNullstellensatzM2Q6SourceZeroCrossColor

/-!
# Source-zero-safe evaluation on the second non-root color at `q = 6`

P152 proves the internal color dichotomy for a nonzero allowed block
containing `V`.  This module transports that theorem through the exact
complement identity which exchanges `V` and `(T ∪ V)ᶜ`.  The resulting
`R`-block theorem covers source-zero evaluations as well.  It is summandwise
coefficient information; it does not assert aggregate noncancellation.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6OtherColorEvaluation

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.Q6TwinResidualIsolation
open Zpd.PaperM2.Q6RootFreeColorSubsums
open Zpd.PaperM2.Q6SourceZeroCrossColor

universe u
variable {F : Type u} [Field F]

/-- Exchanging the two non-root classes turns the complementary third class
back into `V`.  The cardinality and disjointness hypotheses are exactly those
of the canonical tripartite `q = 6` interface. -/
theorem compl_union_swap_colors_qSix {T V : Finset (Fin 12)}
    (hTcard : T.card = 4) (hVcard : V.card = 4)
    (hRcard : (T ∪ V)ᶜ.card = 4)
    (hdisj : Disjoint T V) (hTR : Disjoint T (T ∪ V)ᶜ)
    (hVR : Disjoint V (T ∪ V)ᶜ) :
    (T ∪ (T ∪ V)ᶜ)ᶜ = V := by
  have hcomp := compl_union_left_eq_of_three_disjoint_four
    hTcard hVcard hRcard hdisj hTR hVR
  simpa only [Finset.union_comm] using hcomp

/-- **Source-zero-safe color dichotomy on a block containing `R`.**  A
supported `lamR` word makes the whole supported block `lamR`-pure.  Otherwise
both `lamT` and `lamV` occur with nonzero aggregate subsums, the `lamR`
subsum vanishes, and the `lamT`-residual is carried only by `lamV`. -/
theorem rBlock_colorDichotomy_qSix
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
    {W : Finset (Fin 12)} (hWcard : W.card < 8)
    (hRW : (T ∪ V)ᶜ ⊆ W)
    {w : Equiv.Perm (Fin 12)} (hpart : partSum α W w ≠ 0) :
    ((∃ ρ, SameBlock W w ρ ∧ α ρ ≠ 0 ∧ β ρ = lamR * α ρ) ∧
      (∀ τ, SameBlock W w τ → α τ ≠ 0 → β τ = lamR * α τ) ∧
      blockColorSubsum α β W w lamT = 0 ∧
      blockColorSubsum α β W w lamV = 0 ∧
      blockColorSubsum α β W w lamR ≠ 0 ∧
      partSum α W w = blockColorSubsum α β W w lamR) ∨
    (blockColorSubsum α β W w lamR = 0 ∧
      (∃ τ, SameBlock W w τ ∧ α τ ≠ 0 ∧ β τ = lamT * α τ) ∧
      (∃ τ, SameBlock W w τ ∧ α τ ≠ 0 ∧ β τ = lamV * α τ) ∧
      blockColorSubsum α β W w lamT ≠ 0 ∧
      blockColorSubsum α β W w lamV ≠ 0 ∧
      partSum α W w = blockColorSubsum α β W w lamT +
        blockColorSubsum α β W w lamV ∧
      partSum (residual α β lamT) W w =
        (lamV - lamT) * blockColorSubsum α β W w lamV) := by
  have hcomp : (T ∪ (T ∪ V)ᶜ)ᶜ = V :=
    compl_union_swap_colors_qSix hTcard hVcard hRcard hdisj hTR hVR
  have hVmin' : MinimalDetected α (T ∪ (T ∪ V)ᶜ)ᶜ := by
    rw [hcomp]
    exact hVmin
  have hVcard' : (T ∪ (T ∪ V)ᶜ)ᶜ.card = 4 := by
    rw [hcomp]
    exact hVcard
  have hTR' : Disjoint T (T ∪ (T ∪ V)ᶜ)ᶜ := by
    rw [hcomp]
    exact hdisj
  have hRR' : Disjoint (T ∪ V)ᶜ (T ∪ (T ∪ V)ᶜ)ᶜ := by
    rw [hcomp]
    exact hVR.symm
  have hVscalar' : ∀ σ, partSum β (T ∪ (T ∪ V)ᶜ)ᶜ σ =
      lamV * partSum α (T ∪ (T ∪ V)ᶜ)ᶜ σ := by
    intro σ
    rw [hcomp]
    exact hV σ
  have hunique' : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = T ∨ E = (T ∪ V)ᶜ ∨ E = (T ∪ (T ∪ V)ᶜ)ᶜ := by
    intro E hE
    rcases hunique E hE with hET | hEV | hER
    · exact Or.inl hET
    · right
      right
      rw [hcomp]
      exact hEV
    · exact Or.inr (Or.inl hER)
  have hdichotomy := vBlock_colorDichotomy_qSix
    (α := α) (β := β) (T := T) (V := (T ∪ V)ᶜ)
    (lamT := lamT) (lamV := lamR) (lamR := lamV)
    hP hTmin hRmin hVmin' hTcard hRcard hVcard'
    hTR hTR' hRR' hT hR hVscalar'
    hRneT.symm hne.symm hRneV.symm hunique' hWcard hRW hpart
  simpa only [hcomp] using hdichotomy

/-- A supported `lamT` or `lamV` evaluation on a nonzero block containing `R`
selects its mixed branch.  No nonvanishing or ratio assumption is made on any
other evaluation word in the block. -/
theorem rBlock_mixed_of_otherEvaluation_qSix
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
    {W : Finset (Fin 12)} (hWcard : W.card < 8)
    (hRW : (T ∪ V)ᶜ ⊆ W)
    {w : Equiv.Perm (Fin 12)} (hpart : partSum α W w ≠ 0)
    (hw : α w ≠ 0) (hratio : β w = lamT * α w ∨ β w = lamV * α w) :
    blockColorSubsum α β W w lamR = 0 ∧
      (∃ τ, SameBlock W w τ ∧ α τ ≠ 0 ∧ β τ = lamT * α τ) ∧
      (∃ τ, SameBlock W w τ ∧ α τ ≠ 0 ∧ β τ = lamV * α τ) ∧
      blockColorSubsum α β W w lamT ≠ 0 ∧
      blockColorSubsum α β W w lamV ≠ 0 ∧
      partSum α W w = blockColorSubsum α β W w lamT +
        blockColorSubsum α β W w lamV ∧
      partSum (residual α β lamT) W w =
        (lamV - lamT) * blockColorSubsum α β W w lamV := by
  rcases rBlock_colorDichotomy_qSix hP hTmin hVmin hRmin
    hTcard hVcard hRcard hdisj hTR hVR hT hV hR hne hRneT hRneV
    hunique hWcard hRW hpart with hpure | hmixed
  · obtain ⟨_hRsupport, hallR, _hCTzero, _hCVzero, _hCRne, _hsum⟩ := hpure
    have hratioR := hallR w (sameBlock_refl W w) hw
    rcases hratio with hratioT | hratioV
    · have hscalar : lamT = lamR :=
        mul_right_cancel₀ hw (hratioT.symm.trans hratioR)
      exact (hRneT hscalar.symm).elim
    · have hscalar : lamV = lamR :=
        mul_right_cancel₀ hw (hratioV.symm.trans hratioR)
      exact (hRneV hscalar.symm).elim
  · exact hmixed

end Zpd.PaperM2.Q6OtherColorEvaluation
