import Research.Zpd.PaperNullstellensatzM2Q6ExactPairGeometry

/-!
# Exact residual cancellation in the two-block `q = 6` branch

On a root-free block, subtraction of an arbitrary scalar gives the same
scalar-gap combination of the two supported-ratio sums as subtraction of the
root scalar. Consequently cancellation of two root-free blocks at every
scalar is exactly the pair of color-sum cancellation equations.

In P155's exact two-block branch, both block residuals are nevertheless
nonzero at either non-root scalar. Their sum is zero at every scalar, and
both vanish at the root scalar. This is a block-level cancellation theorem;
it does not assert survival of any aggregate residual coefficient.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.Q6ExactPairResidual

open Zpd.PaperM2.PartitionKernel
open Zpd.PaperM2.Q6TripartiteColorGeometry
open Zpd.PaperM2.Q6OtherColorBlockGeometry
open Zpd.PaperM2.Q6TransportedInvolution
open Zpd.PaperM2.Q6TransportedAsymmetry
open Zpd.PaperM2.Q6GlobalTripartiteAsymmetry
open Zpd.PaperM2.Q6GlobalCrossBlock
open Zpd.PaperM2.Q6ExactPairGeometry

universe u
variable {F : Type u} [Field F]

/-- The residual of a root-free block at an arbitrary scalar is the scalar-gap
combination of its two supported-ratio sums. -/
theorem partSum_residual_eq_two_blockRatioSums_of_rootFree {m : ℕ}
    {α β : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    {lamT lamV lamR : F} (lam : F) (σ : Equiv.Perm (Fin m))
    (hcolors : ∀ τ, β τ = lamT * α τ ∨ β τ = lamV * α τ ∨
      β τ = lamR * α τ)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ)
    (hRneV : lamR ≠ lamV) :
    partSum (residual α β lam) T σ =
      (lamV - lam) * blockRatioSum α β lamV T σ +
        (lamR - lam) * blockRatioSum α β lamR T σ := by
  have hdecomp := partSum_eq_two_blockRatioSums_of_rootFree
    σ hcolors hfree hRneV
  rw [partSum_residual, hdecomp.1, hdecomp.2]
  ring

/-- For two root-free blocks, residual cancellation at every scalar is exactly
simultaneous cancellation of the `V`- and `R`-color sums. The forward
implication evaluates at the two non-root scalars; the reverse implication is
the arbitrary-scalar formula. -/
theorem forall_residual_pairSum_eq_zero_iff_colorPairs_eq_zero_of_rootFree
    {m : ℕ} {α β : Equiv.Perm (Fin m) → F} {T : Finset (Fin m)}
    {lamT lamV lamR : F} (σ τ : Equiv.Perm (Fin m))
    (hcolors : ∀ ξ, β ξ = lamT * α ξ ∨ β ξ = lamV * α ξ ∨
      β ξ = lamR * α ξ)
    (hfreeσ : ∀ ξ, SameBlock T σ ξ → α ξ ≠ 0 → β ξ ≠ lamT * α ξ)
    (hfreeτ : ∀ ξ, SameBlock T τ ξ → α ξ ≠ 0 → β ξ ≠ lamT * α ξ)
    (hRneV : lamR ≠ lamV) :
    (∀ lam : F, partSum (residual α β lam) T σ +
      partSum (residual α β lam) T τ = 0) ↔
    (blockRatioSum α β lamV T σ + blockRatioSum α β lamV T τ = 0 ∧
      blockRatioSum α β lamR T σ + blockRatioSum α β lamR T τ = 0) := by
  have hσ (lam : F) := partSum_residual_eq_two_blockRatioSums_of_rootFree
    lam σ hcolors hfreeσ hRneV
  have hτ (lam : F) := partSum_residual_eq_two_blockRatioSums_of_rootFree
    lam τ hcolors hfreeτ hRneV
  constructor
  · intro hcancel
    have hV := hcancel lamV
    rw [hσ lamV, hτ lamV] at hV
    simp only [sub_self, zero_mul, zero_add] at hV
    have hRpair : blockRatioSum α β lamR T σ +
        blockRatioSum α β lamR T τ = 0 := by
      have hfactor : (lamR - lamV) *
          (blockRatioSum α β lamR T σ + blockRatioSum α β lamR T τ) = 0 := by
        calc
          (lamR - lamV) *
              (blockRatioSum α β lamR T σ + blockRatioSum α β lamR T τ) =
            (lamR - lamV) * blockRatioSum α β lamR T σ +
              (lamR - lamV) * blockRatioSum α β lamR T τ := by ring
          _ = 0 := hV
      exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hRneV)
    have hR := hcancel lamR
    rw [hσ lamR, hτ lamR] at hR
    simp only [sub_self, zero_mul, add_zero] at hR
    have hVpair : blockRatioSum α β lamV T σ +
        blockRatioSum α β lamV T τ = 0 := by
      have hfactor : (lamV - lamR) *
          (blockRatioSum α β lamV T σ + blockRatioSum α β lamV T τ) = 0 := by
        calc
          (lamV - lamR) *
              (blockRatioSum α β lamV T σ + blockRatioSum α β lamV T τ) =
            (lamV - lamR) * blockRatioSum α β lamV T σ +
              (lamV - lamR) * blockRatioSum α β lamV T τ := by ring
          _ = 0 := hR
      exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hRneV.symm)
    exact ⟨hVpair, hRpair⟩
  · rintro ⟨hVpair, hRpair⟩ lam
    rw [hσ lam, hτ lam]
    calc
      (lamV - lam) * blockRatioSum α β lamV T σ +
          (lamR - lam) * blockRatioSum α β lamR T σ +
        ((lamV - lam) * blockRatioSum α β lamV T τ +
          (lamR - lam) * blockRatioSum α β lamR T τ) =
        (lamV - lam) *
            (blockRatioSum α β lamV T σ + blockRatioSum α β lamV T τ) +
          (lamR - lam) *
            (blockRatioSum α β lamR T σ + blockRatioSum α β lamR T τ) := by ring
      _ = (lamV - lam) * 0 + (lamR - lam) * 0 := by rw [hVpair, hRpair]
      _ = 0 := by ring

set_option maxHeartbeats 800000 in
/-- **Exact residual cancellation and non-root detection in P155's two-block
branch.** A representative of the second block has root-free residual sums
opposite to those of the first block at every scalar. Both vanish at `lamT`,
but both are nonzero at `lamV` and at `lamR`. Thus the two color equations
describe exact cancellation of nonzero residual block sums, rather than
noncancellation inferred from individual terms. -/
theorem exists_exact_residual_pair_of_exactTwoBlock_qSix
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
    (hpart : partSum α T σ ≠ 0)
    (hfree : ∀ τ, SameBlock T σ τ → α τ ≠ 0 → β τ ≠ lamT * α τ)
    {B₁ : Finset (Equiv.Perm (Fin 12))}
    (hB₁ : B₁ ∈ (globalVWords T V).image (staircaseBlock T))
    (hDpair : ((∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamR τ) -
          ∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamV τ) +
        ((∑ τ ∈ B₁, ratioTerm α β lamR τ) -
          ∑ τ ∈ B₁, ratioTerm α β lamV τ) = 0)
    (hVpair : (∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamV τ) +
        (∑ τ ∈ B₁, ratioTerm α β lamV τ) = 0)
    (hRpair : (∑ τ ∈ staircaseBlock T σ, ratioTerm α β lamR τ) +
        (∑ τ ∈ B₁, ratioTerm α β lamR τ) = 0) :
    ∃ τ, staircaseBlock T τ = B₁ ∧
      (∀ lam : F, partSum (residual α β lam) T σ +
        partSum (residual α β lam) T τ = 0) ∧
      partSum (residual α β lamT) T σ = 0 ∧
      partSum (residual α β lamT) T τ = 0 ∧
      partSum (residual α β lamV) T σ ≠ 0 ∧
      partSum (residual α β lamV) T τ ≠ 0 ∧
      partSum (residual α β lamR) T σ ≠ 0 ∧
      partSum (residual α β lamR) T τ ≠ 0 := by
  have hcolors := Q6QuadraticColor.ratio_eq_tripartite_scalar_of_tripartite_qSix
    hP hT hV hR hunique
  obtain ⟨τ, hτB, _hpartτ, hfreeτ, hCVτ, hCRτ, _hopposite⟩ :=
    exists_detected_opposite_rootFree_representative_of_exactTwoBlock_qSix
      hP hTmin hVmin hRmin hTcard hVcard hRcard hdisj hTR hVR
      hT hV hR hne hRneT hRneV hunique hdefect hpart hfree hB₁
      hDpair hVpair hRpair
  rw [← hτB] at hVpair hRpair
  change blockRatioSum α β lamV T σ + blockRatioSum α β lamV T τ = 0 at hVpair
  change blockRatioSum α β lamR T σ + blockRatioSum α β lamR T τ = 0 at hRpair
  have hcancel : ∀ lam : F, partSum (residual α β lam) T σ +
      partSum (residual α β lam) T τ = 0 :=
    (forall_residual_pairSum_eq_zero_iff_colorPairs_eq_zero_of_rootFree
      σ τ hcolors hfree hfreeτ hRneV).mpr ⟨hVpair, hRpair⟩
  have hresTσ : partSum (residual α β lamT) T σ = 0 := by
    rw [partSum_residual, hT σ]
    ring
  have hresTτ : partSum (residual α β lamT) T τ = 0 := by
    rw [partSum_residual, hT τ]
    ring
  have hformulaVτ := partSum_residual_eq_two_blockRatioSums_of_rootFree
    lamV τ hcolors hfreeτ hRneV
  rw [sub_self, zero_mul, zero_add] at hformulaVτ
  have hresVτ : partSum (residual α β lamV) T τ ≠ 0 := by
    rw [hformulaVτ]
    exact mul_ne_zero (sub_ne_zero.mpr hRneV) hCRτ
  have hresVσ : partSum (residual α β lamV) T σ ≠ 0 := by
    intro hzero
    have hsum := hcancel lamV
    rw [hzero, zero_add] at hsum
    exact hresVτ hsum
  have hformulaRτ := partSum_residual_eq_two_blockRatioSums_of_rootFree
    lamR τ hcolors hfreeτ hRneV
  rw [sub_self, zero_mul, add_zero] at hformulaRτ
  have hresRτ : partSum (residual α β lamR) T τ ≠ 0 := by
    rw [hformulaRτ]
    exact mul_ne_zero (sub_ne_zero.mpr hRneV.symm) hCVτ
  have hresRσ : partSum (residual α β lamR) T σ ≠ 0 := by
    intro hzero
    have hsum := hcancel lamR
    rw [hzero, zero_add] at hsum
    exact hresRτ hsum
  exact ⟨τ, hτB, hcancel, hresTσ, hresTτ, hresVσ, hresVτ, hresRσ, hresRτ⟩

end Zpd.PaperM2.Q6ExactPairResidual
