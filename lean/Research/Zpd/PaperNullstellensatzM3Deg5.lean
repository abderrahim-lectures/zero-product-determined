import Research.Zpd.MultilinearNullstellensatzDeg5

/-!
# Paper wrapper: `zpd-nullstellensatz-m3-d5.tex`

Every numbered environment of the paper "Degree-Five Multilinear Polynomials
on `M_3(F)`: Identities and Support Inclusion" is represented here by a Lean
declaration whose statement matches the paper.  The mathematical content lives
in `Research.Zpd.MultilinearNullstellensatzDeg5`; this module records the
paper-facing names and the splits of multi-part statements.
-/

open scoped BigOperators
open Matrix

namespace Zpd
namespace PaperM3D5

/-- Lemma `lem:unit-product`: matrix-unit multiplication and nonvanishing of `E_02`. -/
theorem paper_lem_unit_product {F : Type*} [Field F] (i j k l : Fin 3) :
    (MU (F := F) i j * MU k l = if j = k then MU i l else 0) ∧
      (MU (F := F) 0 2 ≠ 0) ∧
      (∀ a : F, a • MU (F := F) i j = 0 → a = 0) := by
  refine ⟨MU_mul i j k l, ?_, ?_⟩
  · intro h
    have h1 : (1 : F) • (MU (F := F) 0 2) = 0 := by simpa using h
    have h2 : (1 : F) = 0 := MU_smul_eq_zero h1
    exact one_ne_zero h2
  · intro a ha
    exact MU_smul_eq_zero ha

/-- Lemma `lem:chain`: the chain condition at `T` holds exactly at the identity. -/
theorem paper_lem_chain {F : Type*} [Field F] (σ : Equiv.Perm (Fin 5)) :
    (wordEval5 (F := F) σ (T5 F) ≠ 0 ↔
      T5b (σ 0) = T5a (σ 1) ∧ T5b (σ 1) = T5a (σ 2) ∧
        T5b (σ 2) = T5a (σ 3) ∧ T5b (σ 3) = T5a (σ 4)) ∧
    ((T5b (σ 0) = T5a (σ 1) ∧ T5b (σ 1) = T5a (σ 2) ∧
        T5b (σ 2) = T5a (σ 3) ∧ T5b (σ 3) = T5a (σ 4)) ↔ σ = 1) := by
  refine ⟨?_, T5_chain_iff σ⟩
  constructor
  · intro h
    by_contra hc
    rw [wordEval5_T5] at h
    simp [hc] at h
  · intro hc
    have hσ : σ = 1 := (T5_chain_iff σ).mp hc
    subst hσ
    rw [wordEval5_T5]
    simp only [Equiv.Perm.coe_one, id, T5a, T5b]
    intro h
    have h1 : (1 : F) • (MU (F := F) 0 2) = 0 := by simpa using h
    exact one_ne_zero (MU_smul_eq_zero h1)

/-- Proposition `prop:isolating`: evaluation at `T_π` isolates coefficient `π`. -/
theorem paper_prop_isolating {F : Type*} [Field F] (f : P5 F) (π : Equiv.Perm (Fin 5)) :
    evalP5 f (relabel5 π (T5 F)) = f π • MU (F := F) 0 2 :=
  evalP5_relabel_T5 F f π

/-- Theorem `thm:support-inclusion`. -/
theorem paper_thm_support_inclusion {F : Type*} [Field F] (f g : P5 F)
    (hZ : ZP5 f ⊆ ZP5 g) {σ : Equiv.Perm (Fin 5)} (hf : f σ = 0) : g σ = 0 :=
  support_inclusion_ZP5 F f g hZ hf

/-- Corollary `cor:pi35`: `PI_{3,5} = 0`. -/
theorem paper_cor_pi35 (F : Type*) [Field F] : PI35 F = ⊥ := PI35_eq_bot F

/-- Theorem `thm:support-zero`. -/
theorem paper_thm_support_zero {F : Type*} [Field F] (g : P5 F)
    (hZ : ZP5 (0 : P5 F) ⊆ ZP5 g) : g = 0 :=
  support_zero_rigidity F g hZ

/-- Theorem `thm:support-one`. -/
theorem paper_thm_support_one {F : Type*} [Field F] (f g : P5 F)
    (hZ : ZP5 f ⊆ ZP5 g) (σ0 : Equiv.Perm (Fin 5))
    (hsupp : ∀ σ : Equiv.Perm (Fin 5), σ ≠ σ0 → f σ = 0) :
    ∃ lam : F, g = lam • f :=
  support_one_rigidity F f g hZ σ0 hsupp

end PaperM3D5
end Zpd
