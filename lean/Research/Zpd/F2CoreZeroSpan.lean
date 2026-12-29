import Research.Zpd.F2CoreQuotientBasis
import Research.Zpd.F2NegCert

/-!
# The semantic core makes all coded zero rows span

Suppose the coded zero coordinate rows did not span the 81-dimensional
coordinate space.  Dual separation gives a nonzero functional vanishing on
all of them.  The quotient-basis construction turns that functional into a
nonzero multilinear form vanishing on all zeros, contradicting `CoreLemma4`.
-/

open scoped BigOperators
open Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000

namespace Zpd.FzpdM2.F2CoreTransport

open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.CoreNotEnough
open Zpd.FzpdM2.F2UniversalCore

local notation "F2" => ZMod 2

/-- All coordinate rows coming from coded zero quadruples of `α`. -/
def codedZeroRows (α : P4c F2) : Set TensorCoords :=
  {v | ∃ Z : Fin 4 → Nat, eval4 α (codedMat Z) = 0 ∧ v = codedRow Z}

/-- Every binary matrix tuple is the decode of its canonical four-bit codes. -/
lemma codedMat_codeOfMat (a : Fin 4 → M2 F2) :
    codedMat (fun s => (Zpd.FZPDM2.F2NegCert.codeOfMatF2
      (Zpd.FZPDM2.F2NegCert.bitsOfM2F2 (a s))).val) = a := by
  funext s
  change matBits (F := F2) (matOfCode _) = a s
  rw [Zpd.FZPDM2.F2NegCert.matOfCode_codeOfMatF2]
  exact Zpd.FZPDM2.F2NegCert.matBits_bitsOfM2F2 (a s)

/-- A linear functional mapped to zero on a submodule vanishes on its members. -/
lemma apply_eq_zero_of_map_eq_bot {ℓ : TensorCoords →ₗ[F2] F2}
    {p : Submodule F2 TensorCoords} (hmap : p.map ℓ = ⊥)
    {v : TensorCoords} (hv : v ∈ p) : ℓ v = 0 := by
  have hmem : ℓ v ∈ p.map ℓ := Submodule.mem_map_of_mem hv
  rw [hmap] at hmem
  exact (Submodule.mem_bot F2).mp hmem

/-- Evaluate a linear functional in the standard coordinate basis. -/
lemma linear_apply_eq_sum (ℓ : TensorCoords →ₗ[F2] F2) (v : TensorCoords) :
    ℓ v = ∑ σ, v σ * ℓ (Pi.single σ 1) := by
  have hb : (∑ σ, v σ • Pi.single σ (1 : F2)) = v := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
      (Pi.basisFun F2 TensorIdx).sum_repr v
  conv_lhs => rw [← hb]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro σ _hσ
  rw [LinearMap.map_smul]
  rfl

/-- A quotient-coordinate product on a coded tuple is its displayed coded row. -/
lemma prod_qcoord_codedMat (Z : Fin 4 → Nat) (σ : TensorIdx) :
    (∏ s : Fin 4, qcoord F2 (σ s) (codedMat Z s)) = codedRow Z σ := by
  rw [Fin.prod_univ_four]
  simpa only [codedMat, qcoord_apply_matOfCode, codedRow, coordVBit, bitF_mul]

/-- The semantic core condition implies that all coded zero rows span the
whole 81-dimensional coordinate space. -/
theorem span_codedZeroRows (α : P4c F2) (hcore : CoreLemma4 α) :
    Submodule.span F2 (codedZeroRows α) = ⊤ := by
  classical
  by_contra htop
  have hp : Submodule.span F2 (codedZeroRows α) < ⊤ :=
    lt_top_iff_ne_top.mpr htop
  obtain ⟨ℓ, hℓne, hmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top hp inferInstance
  let c : TensorCoords := fun σ => ℓ (Pi.single σ 1)
  obtain ⟨ψ, hψbar⟩ := exists_multilinear_eq_on_qbar c
  have hψzero : ∀ a : Fin 4 → M2 F2, eval4 α a = 0 →
      ψ (fun s => qmap F2 (a s)) = 0 := by
    intro a ha
    let Z : Fin 4 → Nat := fun s =>
      (Zpd.FZPDM2.F2NegCert.codeOfMatF2
        (Zpd.FZPDM2.F2NegCert.bitsOfM2F2 (a s))).val
    have hdecode : codedMat Z = a := codedMat_codeOfMat a
    have hz : eval4 α (codedMat Z) = 0 := by
      rw [hdecode]
      exact ha
    have hmem : codedRow Z ∈ Submodule.span F2 (codedZeroRows α) := by
      apply Submodule.subset_span
      exact ⟨Z, hz, rfl⟩
    have hrowzero : ℓ (codedRow Z) = 0 := apply_eq_zero_of_map_eq_bot hmap hmem
    have hcalc : ψ (fun s => qmap F2 (a s)) = ℓ (codedRow Z) := by
      calc
        ψ (fun s => qmap F2 (a s)) = ψ (fun s => qmap F2 (codedMat Z s)) := by
          rw [hdecode]
        _ = ∑ σ : TensorIdx, (∏ s, qcoord F2 (σ s) (codedMat Z s)) *
            ψ (fun s => qbar F2 (σ s)) := core_expand ψ (codedMat Z)
        _ = ∑ σ : TensorIdx, codedRow Z σ * c σ := by
          apply Finset.sum_congr rfl
          intro σ _hσ
          rw [prod_qcoord_codedMat, hψbar]
        _ = ∑ σ : TensorIdx, codedRow Z σ * ℓ (Pi.single σ 1) := rfl
        _ = ℓ (codedRow Z) := (linear_apply_eq_sum ℓ (codedRow Z)).symm
    rw [hcalc, hrowzero]
  have hψzero' : ψ = 0 := hcore ψ hψzero
  have hc : c = 0 := by
    funext τ
    have hτ := hψbar τ
    rw [hψzero'] at hτ
    change c τ = 0
    simpa only [zero_apply] using hτ.symm
  apply hℓne
  apply Module.Basis.ext (Pi.basisFun F2 TensorIdx)
  intro σ
  simp only [Pi.basisFun_apply, LinearMap.zero_apply]
  exact congrFun hc σ

end Zpd.FzpdM2.F2CoreTransport
