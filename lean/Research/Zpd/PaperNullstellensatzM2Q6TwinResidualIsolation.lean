import Research.Zpd.PaperNullstellensatzM2Q6TripartiteRunIsolation
import Research.Zpd.PaperNullstellensatzM2Q6TransportedCertificate

/-!
# Twin-residual scalar blocks in the tripartite `q = 6` configuration

P145 obtains one isolating eight-label pair union at each source-support word.
This module strengthens that information by subtracting both scalars different
from the word's pointwise ratio.  At a word of ratio `lamT`, either the
complementary union of the other two blocks is isolated, or both pair unions
containing `T` are isolated.  In either case the isolated unions are exact
`lamT`-scalar blocks for the source and target coefficients.  The two other
tripartite sets also have zero odd-gap defect at the word.

A separate general transported-certificate lemma records the sharp consequence
of isolation: at a source-supported word, an isolated transported block cannot
satisfy the nonreturning source-zero alternative.  This is an interface and an
obstruction, not a proof of the q=6 tripartite exclusion or of the source
theorem.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6TwinResidualIsolation

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.CubeFiltrationKernel
open Zpd.PaperM2.GroupAlgebra
open Zpd.PaperM2.Q6TransportedCertificate

universe u
variable {F : Type u} [Field F]

/-- An isolated staircase block carrying the displayed pointwise scalar.  The
source equation is retained explicitly so that this package can be consumed
without re-expanding the canonical `partSum` definition. -/
def IsolatedScalarBlock {m : ℕ} (α β : Equiv.Perm (Fin m) → F)
    (S : Finset (Fin m)) (lam : F) (σ : Equiv.Perm (Fin m)) : Prop :=
  Isolates S σ ∧ partSum α S σ = α σ ∧
    partSum β S σ = lam * partSum α S σ

/-- Isolation turns a pointwise ratio into an exact scalar relation on the
whole (singleton) staircase block. -/
lemma isolatedScalarBlock_of_isolates_of_apply_eq_mul {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {S : Finset (Fin m)}
    {σ : Equiv.Perm (Fin m)} {lam : F}
    (hiso : Isolates S σ) (hratio : β σ = lam * α σ) :
    IsolatedScalarBlock α β S lam σ := by
  refine ⟨hiso, partSum_of_singleton α hiso, ?_⟩
  rw [partSum_of_singleton β hiso, partSum_of_singleton α hiso]
  exact hratio

/-- A transported block symmetrizer evaluated at a word isolated by its
transported label set is just the coefficient at that word. -/
theorem coeff_mul_blockSymmetrizer_at_eq_apply_of_isolates_image {m : ℕ}
    (γ : Equiv.Perm (Fin m) → F) (U : Finset (Fin m))
    (σ w : Equiv.Perm (Fin m))
    (hiso : Isolates (U.image (w * σ⁻¹)) w) :
    ((toPermAlgebra γ) * blockSymmetrizer F U σ).coeff w = γ w := by
  rw [coeff_mul_blockSymmetrizer_at_eq_partSum_image]
  exact partSum_of_singleton γ hiso

/-- Sharp isolation obstruction for the pointwise source certificate.  If the
transported label set isolates a source-supported word, the source-zero
alternative is impossible, so the return alternative must hold. -/
theorem sameBlock_of_return_or_sourcePartSum_zero_of_isolates_image {m : ℕ}
    {α : Equiv.Perm (Fin m) → F} {U : Finset (Fin m)} {σ w : Equiv.Perm (Fin m)}
    (hcert : SameBlock U σ w ∨ partSum α (U.image (w * σ⁻¹)) w = 0)
    (hiso : Isolates (U.image (w * σ⁻¹)) w) (hα : α w ≠ 0) :
    SameBlock U σ w := by
  rcases hcert with hsame | hzero
  · exact hsame
  · have hsum : partSum α (U.image (w * σ⁻¹)) w = α w :=
      partSum_of_singleton α hiso
    rw [hsum] at hzero
    exact (hα hzero).elim

/-- Three pairwise-disjoint four-subsets of twelve labels cover the ambient
set.  Consequently the complement of the union of the third and first sets is
exactly the second set. -/
lemma compl_union_left_eq_of_three_disjoint_four
    {T V R : Finset (Fin 12)}
    (hTcard : T.card = 4) (hVcard : V.card = 4) (hRcard : R.card = 4)
    (hTV : Disjoint T V) (hTR : Disjoint T R) (hVR : Disjoint V R) :
    (R ∪ T)ᶜ = V := by
  have hsub : V ⊆ (R ∪ T)ᶜ := by
    intro x hxV
    apply Finset.mem_compl.mpr
    intro hx
    rcases Finset.mem_union.mp hx with hxR | hxT
    · exact (Finset.disjoint_left.mp hVR) hxV hxR
    · exact (Finset.disjoint_left.mp hTV) hxT hxV
  have hcardUnion : (R ∪ T).card = 8 := by
    rw [Finset.card_union_of_disjoint hTR.symm, hRcard, hTcard]
  have hcardCompl : ((R ∪ T)ᶜ).card = 4 := by
    rw [Finset.card_compl, Fintype.card_fin, hcardUnion]
  have heq : V = (R ∪ T)ᶜ := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hVcard, hcardCompl]
  exact heq.symm

/-- **Twin-residual scalar-block normal form.**  At a source-supported word of
ratio `lamT`, subtracting `lamV` and `lamR` gives two independent residual
isolation certificates.  Their union alternatives overlap only in the
complementary union `V ∪ R`.  Hence either that union is an isolated
`lamT`-scalar block, or both unions containing `T` are.  Moreover both `V` and
`R = (T ∪ V)ᶜ` have zero odd-gap defect at the word. -/
theorem complementary_or_two_isolatedScalarBlocks_of_ratio_qSix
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
    {σ : Equiv.Perm (Fin 12)} (hα : α σ ≠ 0)
    (hratio : β σ = lamT * α σ) :
    (IsolatedScalarBlock α β (V ∪ (T ∪ V)ᶜ) lamT σ ∨
      (IsolatedScalarBlock α β (T ∪ V) lamT σ ∧
        IsolatedScalarBlock α β (T ∪ (T ∪ V)ᶜ) lamT σ)) ∧
      oddGapCount V σ = 0 ∧ oddGapCount (T ∪ V)ᶜ σ = 0 := by
  have hresV : residual α β lamV σ ≠ 0 :=
    Q6TripartiteRunIsolation.residual_apply_ne_zero_of_eq_mul_of_ne
      hα hratio hne
  have hresR : residual α β lamR σ ≠ 0 :=
    Q6TripartiteRunIsolation.residual_apply_ne_zero_of_eq_mul_of_ne
      hα hratio hRneT.symm
  -- First subtract `lamV`, with `V` as the root block.
  have hRminVT : MinimalDetected α (V ∪ T)ᶜ := by
    simpa only [Finset.union_comm] using hRmin
  have hRcardVT : (V ∪ T)ᶜ.card = 4 := by
    simpa only [Finset.union_comm] using hRcard
  have hRVT : ∀ τ, partSum β (V ∪ T)ᶜ τ = lamR * partSum α (V ∪ T)ᶜ τ := by
    simpa only [Finset.union_comm] using hR
  have hVRroot : Disjoint V (V ∪ T)ᶜ := by
    simpa only [Finset.union_comm V T] using hVR
  have huniqueV : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = V ∨ E = T ∨ E = (V ∪ T)ᶜ := by
    intro E hE
    rcases hunique E hE with hET | hEV | hER
    · exact Or.inr (Or.inl hET)
    · exact Or.inl hEV
    · exact Or.inr (Or.inr (by simpa only [Finset.union_comm] using hER))
  obtain ⟨hViso, hVodd⟩ :=
    Q6TripartiteRunIsolation.exists_isolating_union_and_even_gaps_of_residual_tripartite_qSix
      hP hVmin hTmin hRminVT hVcard hTcard hRcardVT hdisj.symm hVRroot
      hV hT hRVT hne.symm hRneV huniqueV hresV
  have hViso' : Isolates (T ∪ V) σ ∨ Isolates (V ∪ (T ∪ V)ᶜ) σ := by
    rcases hViso with hVT | hVRiso
    · exact Or.inl (by simpa only [Finset.union_comm] using hVT)
    · exact Or.inr (by simpa only [Finset.union_comm V T] using hVRiso)
  -- Next subtract `lamR`, with `(T ∪ V)ᶜ` as the root block.
  have hcomp : (((T ∪ V)ᶜ ∪ T)ᶜ) = V :=
    compl_union_left_eq_of_three_disjoint_four
      hTcard hVcard hRcard hdisj hTR hVR
  have hVminComp : MinimalDetected α (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    rw [hcomp]
    exact hVmin
  have hVcardComp : (((T ∪ V)ᶜ ∪ T)ᶜ).card = 4 := by
    rw [hcomp]
    exact hVcard
  have hRcomp : Disjoint (T ∪ V)ᶜ (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    rw [Finset.disjoint_left]
    intro x hxR hxC
    have hxNot : x ∉ (T ∪ V)ᶜ ∪ T := Finset.mem_compl.mp hxC
    exact hxNot (Finset.mem_union.mpr (Or.inl hxR))
  have hVcompScalar : ∀ τ, partSum β (((T ∪ V)ᶜ ∪ T)ᶜ) τ =
      lamV * partSum α (((T ∪ V)ᶜ ∪ T)ᶜ) τ := by
    intro τ
    rw [hcomp]
    exact hV τ
  have huniqueR : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = (T ∪ V)ᶜ ∨ E = T ∨ E = (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    intro E hE
    rcases hunique E hE with hET | hEV | hER
    · exact Or.inr (Or.inl hET)
    · exact Or.inr (Or.inr (by rw [hcomp]; exact hEV))
    · exact Or.inl hER
  obtain ⟨hRiso, hRodd⟩ :=
    Q6TripartiteRunIsolation.exists_isolating_union_and_even_gaps_of_residual_tripartite_qSix
      hP hRmin hTmin hVminComp hRcard hTcard hVcardComp hTR.symm hRcomp
      hR hT hVcompScalar hRneT hRneV.symm huniqueR hresR
  have hRiso' : Isolates (T ∪ (T ∪ V)ᶜ) σ ∨
      Isolates (V ∪ (T ∪ V)ᶜ) σ := by
    rcases hRiso with hRT | hRC
    · exact Or.inl (by simpa only [Finset.union_comm] using hRT)
    · right
      have hset : (T ∪ V)ᶜ ∪ (((T ∪ V)ᶜ ∪ T)ᶜ) = V ∪ (T ∪ V)ᶜ := by
        rw [hcomp, Finset.union_comm]
      rw [hset] at hRC
      exact hRC
  refine ⟨?_, hVodd, hRodd⟩
  rcases hViso' with hTViso | hVRiso
  · rcases hRiso' with hTRiso | hVRiso
    · exact Or.inr ⟨isolatedScalarBlock_of_isolates_of_apply_eq_mul hTViso hratio,
        isolatedScalarBlock_of_isolates_of_apply_eq_mul hTRiso hratio⟩
    · exact Or.inl (isolatedScalarBlock_of_isolates_of_apply_eq_mul hVRiso hratio)
  · exact Or.inl (isolatedScalarBlock_of_isolates_of_apply_eq_mul hVRiso hratio)

/-- The same twin-residual normal form at a word of ratio `lamV`.  The
complementary alternative is `T ∪ R`; otherwise both unions containing `V`
are isolated `lamV`-scalar blocks. -/
theorem complementary_or_two_isolatedScalarBlocks_of_ratioV_qSix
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
    {σ : Equiv.Perm (Fin 12)} (hα : α σ ≠ 0)
    (hratio : β σ = lamV * α σ) :
    (IsolatedScalarBlock α β (T ∪ (T ∪ V)ᶜ) lamV σ ∨
      (IsolatedScalarBlock α β (T ∪ V) lamV σ ∧
        IsolatedScalarBlock α β (V ∪ (T ∪ V)ᶜ) lamV σ)) ∧
      oddGapCount T σ = 0 ∧ oddGapCount (T ∪ V)ᶜ σ = 0 := by
  have hRminVT : MinimalDetected α (V ∪ T)ᶜ := by
    simpa only [Finset.union_comm] using hRmin
  have hRcardVT : (V ∪ T)ᶜ.card = 4 := by
    simpa only [Finset.union_comm] using hRcard
  have hRVT : ∀ τ, partSum β (V ∪ T)ᶜ τ = lamR * partSum α (V ∪ T)ᶜ τ := by
    simpa only [Finset.union_comm] using hR
  have hVRroot : Disjoint V (V ∪ T)ᶜ := by
    simpa only [Finset.union_comm V T] using hVR
  have hTRother : Disjoint T (V ∪ T)ᶜ := by
    simpa only [Finset.union_comm V T] using hTR
  have huniqueV : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = V ∨ E = T ∨ E = (V ∪ T)ᶜ := by
    intro E hE
    rcases hunique E hE with hET | hEV | hER
    · exact Or.inr (Or.inl hET)
    · exact Or.inl hEV
    · exact Or.inr (Or.inr (by simpa only [Finset.union_comm] using hER))
  have h := complementary_or_two_isolatedScalarBlocks_of_ratio_qSix
    hP hVmin hTmin hRminVT hVcard hTcard hRcardVT hdisj.symm hVRroot
    hTRother hV hT hRVT hne.symm hRneV hRneT huniqueV hα hratio
  have hVT : V ∪ T = T ∪ V := Finset.union_comm V T
  rw [hVT] at h
  exact h

/-- The same twin-residual normal form at a word of ratio `lamR`, where
`R = (T ∪ V)ᶜ`.  The complementary alternative is `T ∪ V`; otherwise both
unions containing `R` are isolated `lamR`-scalar blocks. -/
theorem complementary_or_two_isolatedScalarBlocks_of_ratioR_qSix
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
    {σ : Equiv.Perm (Fin 12)} (hα : α σ ≠ 0)
    (hratio : β σ = lamR * α σ) :
    (IsolatedScalarBlock α β (T ∪ V) lamR σ ∨
      (IsolatedScalarBlock α β (T ∪ (T ∪ V)ᶜ) lamR σ ∧
        IsolatedScalarBlock α β (V ∪ (T ∪ V)ᶜ) lamR σ)) ∧
      oddGapCount T σ = 0 ∧ oddGapCount V σ = 0 := by
  have hcomp : (((T ∪ V)ᶜ ∪ T)ᶜ) = V :=
    compl_union_left_eq_of_three_disjoint_four
      hTcard hVcard hRcard hdisj hTR hVR
  have hVminComp : MinimalDetected α (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    rw [hcomp]
    exact hVmin
  have hVcardComp : (((T ∪ V)ᶜ ∪ T)ᶜ).card = 4 := by
    rw [hcomp]
    exact hVcard
  have hRcomp : Disjoint (T ∪ V)ᶜ (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    rw [Finset.disjoint_left]
    intro x hxR hxC
    have hxNot : x ∉ (T ∪ V)ᶜ ∪ T := Finset.mem_compl.mp hxC
    exact hxNot (Finset.mem_union.mpr (Or.inl hxR))
  have hTcomp : Disjoint T (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    rw [hcomp]
    exact hdisj
  have hVcompScalar : ∀ τ, partSum β (((T ∪ V)ᶜ ∪ T)ᶜ) τ =
      lamV * partSum α (((T ∪ V)ᶜ ∪ T)ᶜ) τ := by
    intro τ
    rw [hcomp]
    exact hV τ
  have huniqueR : ∀ E : Finset (Fin 12), MinimalDetected α E →
      E = (T ∪ V)ᶜ ∨ E = T ∨ E = (((T ∪ V)ᶜ ∪ T)ᶜ) := by
    intro E hE
    rcases hunique E hE with hET | hEV | hER
    · exact Or.inr (Or.inl hET)
    · exact Or.inr (Or.inr (by rw [hcomp]; exact hEV))
    · exact Or.inl hER
  have h := complementary_or_two_isolatedScalarBlocks_of_ratio_qSix
    hP hRmin hTmin hVminComp hRcard hTcard hVcardComp hTR.symm hRcomp
    hTcomp hR hT hVcompScalar hRneT hRneV.symm hne.symm huniqueR hα hratio
  rw [hcomp] at h
  have hRT : (T ∪ V)ᶜ ∪ T = T ∪ (T ∪ V)ᶜ := Finset.union_comm _ _
  have hRV : (T ∪ V)ᶜ ∪ V = V ∪ (T ∪ V)ᶜ := Finset.union_comm _ _
  rw [hRT, hRV] at h
  exact h

/-- **Global q=6 dichotomy with twin-residual scalar blocks.**  In the
non-proportional uniform-minimal-four alternative, every source-support word
has one of the three pointwise ratios and satisfies the corresponding
complementary-or-two-block normal form.  The zero-odd-gap identities for the
two non-root tripartite sets are retained in each ratio case. -/
theorem exists_smul_or_twinResidualIsolation_qSix
    {α β : Equiv.Perm (Fin 12) → F} (hP : PartitionProp α β 8)
    (honly : ∀ E : Finset (Fin 12), MinimalDetected α E → E.card = 4) :
    (∃ lam : F, β = lam • α) ∨
      ∃ (T V : Finset (Fin 12)) (lamT lamV lamR : F),
        MinimalDetected α T ∧ MinimalDetected α V ∧
        MinimalDetected α (T ∪ V)ᶜ ∧
        T.card = 4 ∧ V.card = 4 ∧ (T ∪ V)ᶜ.card = 4 ∧
        Disjoint T V ∧ Disjoint T (T ∪ V)ᶜ ∧ Disjoint V (T ∪ V)ᶜ ∧
        (∀ σ, partSum β T σ = lamT * partSum α T σ) ∧
        (∀ σ, partSum β V σ = lamV * partSum α V σ) ∧
        (∀ σ, partSum β (T ∪ V)ᶜ σ = lamR * partSum α (T ∪ V)ᶜ σ) ∧
        lamT ≠ lamV ∧ lamR ≠ lamT ∧ lamR ≠ lamV ∧
        (∀ E : Finset (Fin 12), MinimalDetected α E →
          E = T ∨ E = V ∨ E = (T ∪ V)ᶜ) ∧
        ∀ σ, σ ∈ wordSupport α →
          (β σ = lamT * α σ ∧
            ((IsolatedScalarBlock α β (V ∪ (T ∪ V)ᶜ) lamT σ ∨
              (IsolatedScalarBlock α β (T ∪ V) lamT σ ∧
                IsolatedScalarBlock α β (T ∪ (T ∪ V)ᶜ) lamT σ)) ∧
              oddGapCount V σ = 0 ∧ oddGapCount (T ∪ V)ᶜ σ = 0)) ∨
          (β σ = lamV * α σ ∧
            ((IsolatedScalarBlock α β (T ∪ (T ∪ V)ᶜ) lamV σ ∨
              (IsolatedScalarBlock α β (T ∪ V) lamV σ ∧
                IsolatedScalarBlock α β (V ∪ (T ∪ V)ᶜ) lamV σ)) ∧
              oddGapCount T σ = 0 ∧ oddGapCount (T ∪ V)ᶜ σ = 0)) ∨
          (β σ = lamR * α σ ∧
            ((IsolatedScalarBlock α β (T ∪ V) lamR σ ∨
              (IsolatedScalarBlock α β (T ∪ (T ∪ V)ᶜ) lamR σ ∧
                IsolatedScalarBlock α β (V ∪ (T ∪ V)ᶜ) lamR σ)) ∧
              oddGapCount T σ = 0 ∧ oddGapCount V σ = 0)) := by
  rcases Q6TripartiteRunIsolation.exists_smul_or_pairUnionIsolation_qSix
    hP honly with hsmul | htri
  · exact Or.inl hsmul
  · obtain ⟨T, V, lamT, lamV, lamR, hTmin, hVmin, hRmin,
      hTcard, hVcard, hRcard, hdisj, hTR, hVR,
      hT, hV, hR, hne, hRneT, hRneV, hunique, _hpair⟩ := htri
    refine Or.inr ⟨T, V, lamT, lamV, lamR, hTmin, hVmin, hRmin,
      hTcard, hVcard, hRcard, hdisj, hTR, hVR, hT, hV, hR,
      hne, hRneT, hRneV, hunique, ?_⟩
    intro σ hσ
    have hα : α σ ≠ 0 := mem_wordSupport.mp hσ
    rcases Q6TripartiteRunIsolation.ratio_eq_tripartite_scalar_of_mem_wordSupport
      hP hT hV hR hunique hσ with hratioT | hratioV | hratioR
    · left
      exact ⟨hratioT, complementary_or_two_isolatedScalarBlocks_of_ratio_qSix
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique hα hratioT⟩
    · right; left
      exact ⟨hratioV, complementary_or_two_isolatedScalarBlocks_of_ratioV_qSix
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique hα hratioV⟩
    · right; right
      exact ⟨hratioR, complementary_or_two_isolatedScalarBlocks_of_ratioR_qSix
        hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
        hT hV hR hne hRneT hRneV hunique hα hratioR⟩

end Zpd.PaperM2.Q6TwinResidualIsolation
