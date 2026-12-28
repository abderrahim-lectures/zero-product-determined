import Research.Zpd.F2UniversalCoreSemantic

open scoped BigOperators
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 50000
set_option maxRecDepth 40000
namespace Zpd.FzpdM2.F2UniversalCore
open Zpd Zpd.FzpdM2 Zpd.FZPDM2
open Zpd.FZPDM2.Bits4 Zpd.FZPDM2.PaperBits
open Zpd.FzpdM2.CoreNotEnough
local notation "F2" => ZMod 2

/-! ## Exact 34-row completion interface -/

/-- An 81-row core certificate: every coded row is a zero and the square
coordinate matrix has a left inverse. -/
structure CoreCompletion (α : P4c F2) where
  Z : Fin 81 → Fin 4 → Nat
  minor : Matrix (Fin 81) (Fin 81) F2
  left : Matrix (Fin 81) (Fin 81) F2
  zero : ∀ i, eval4 α (codedMat (Z i)) = 0
  minor_def : ∀ i q, minor i q = codedRow (Z i) (triTuple q)
  leftInverse : left * minor = 1

/-- A full left-inverse zero certificate proves the core lemma. -/
theorem coreLemma4_of_completion (α : P4c F2) (C : CoreCompletion α) :
    CoreLemma4 α := by
  intro ψ hψ
  let c : (Fin 4 → Fin 3) → F2 := fun σ => ψ (fun s => qbar F2 (σ s))
  let cp : Fin 81 → F2 := fun q => c (triTuple q)
  have hrow : ∀ i : Fin 81,
      ∑ σ : Fin 4 → Fin 3, codedRow (C.Z i) σ * c σ = 0 := by
    intro i
    exact codedRow_eq_zero α (C.Z i) (C.zero i) ψ hψ
  have hminor : C.minor *ᵥ cp = 0 := by
    ext i
    have hcomp := Equiv.sum_comp triEquiv
      (fun σ : Fin 4 → Fin 3 => codedRow (C.Z i) σ * c σ)
    have hq : ∑ q : Fin 81, codedRow (C.Z i) (triTuple q) * c (triTuple q) = 0 := by
      rw [← hrow i]
      simpa only [triEquiv, Equiv.coe_ofBijective] using hcomp
    calc
      (C.minor *ᵥ cp) i = ∑ q, C.minor i q * cp q :=
        Matrix.mulVec_apply_eq_sum C.minor cp i
      _ = ∑ q : Fin 81, codedRow (C.Z i) (triTuple q) * c (triTuple q) := by
        apply Finset.sum_congr rfl
        intro q _hq
        rw [C.minor_def]
      _ = 0 := hq
  have hleft := congrArg (fun v : Fin 81 → F2 => C.left *ᵥ v) hminor
  rw [Matrix.mulVec_zero] at hleft
  have hcp : cp = 0 := by
    have hzero : (C.left * C.minor) *ᵥ cp = 0 :=
      (Matrix.mulVec_mulVec cp C.left C.minor).symm.trans hleft
    rw [C.leftInverse, Matrix.one_mulVec] at hzero
    exact hzero
  have hc : ∀ σ : Fin 4 → Fin 3, c σ = 0 := by
    intro σ
    obtain ⟨q, hq⟩ := triTuple_bijective.2 σ
    have hcpq := congrFun hcp q
    change c (triTuple q) = 0 at hcpq
    rw [← hq]
    exact hcpq
  apply MultilinearMap.ext
  intro v
  have hex : ∀ s : Fin 4, ∃ X : M2 F2, qmap F2 X = v s := fun s =>
    Submodule.mkQ_surjective (p := Submodule.span F2 {(1 : M2 F2)}) (v s)
  choose a ha using hex
  have hv : v = fun s => qmap F2 (a s) := by
    funext s
    exact (ha s).symm
  rw [hv, core_expand (F := F2) ψ a]
  apply Finset.sum_eq_zero
  intro σ _hσ
  change (∏ s : Fin 4, qcoord F2 (σ s) (a s)) * c σ = 0
  rw [hc σ, mul_zero]

/-- The embedding of the universal 47 positions into an 81-row certificate. -/
theorem universalPrefixLe : 47 ≤ 81 := of_decide_eq_true rfl

/-- Prefix indices of a full core certificate. -/
def universalPrefix (i : Fin 47) : Fin 81 := Fin.castLE universalPrefixLe i

/-- A completion carrying the universal certificate as its first 47 rows.
Only the remaining `81 - 47 = 34` coded zero rows and the full left inverse
are still needed. -/
structure UniversalCoreCompletion (α : P4c F2) extends CoreCompletion α where
  prefixRows : ∀ i, Z (universalPrefix i) = universalZ i

/-- Any completion with the universal prefix proves `CoreLemma4`. -/
theorem coreLemma4_of_universalCompletion (α : P4c F2)
    (C : UniversalCoreCompletion α) : CoreLemma4 α := by
  exact coreLemma4_of_completion α C.toCoreCompletion

end Zpd.FzpdM2.F2UniversalCore
