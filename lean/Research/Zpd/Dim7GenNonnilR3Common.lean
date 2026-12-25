import Research.Zpd.Dim7GenNonnilDimensions
import Research.Zpd.Dim7GenNonnilTools


/-!
# Shared basis and structure tools for the `r = 3` non-nilpotent cases

This module contains basis constructors used by the `(2,1,1)`, `(1,1,2)`,
and `(1,2,1)` Peirce dimension cases.  It also supplies the symmetric
`(1,2,1)` Peirce reduction.
-/

open LinearMap
open FiniteDimensional
open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

section PeirceBasisTools

variable {A : Type*} [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The basis obtained from bases of `S`, `X`, `Y`, and `C`. -/
noncomputable def peirceBasisGen {a b c r : ℕ} (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin a) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin b) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin c) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin r) K (ZpdPeirce.C (K := K) e)) :
    Module.Basis (Fin a ⊕ (Fin b ⊕ (Fin c ⊕ Fin r))) K A :=
  (bS.prod (bX.prod (bY.prod bC))).map (ZpdPeirce.peirceEquiv (K := K) e he).symm

@[simp] lemma peirceEquiv_symm_apply (e : A) (he : e * e = e)
    (t : ZpdPeirce.S (K := K) e × ZpdPeirce.X (K := K) e ×
      ZpdPeirce.Y (K := K) e × ZpdPeirce.C (K := K) e) :
    (ZpdPeirce.peirceEquiv (K := K) e he).symm t =
      (t.1 : A) + (t.2.1 : A) + (t.2.2.1 : A) + (t.2.2.2 : A) := by
  change ZpdPeirce.peirceSum (K := K) e t = _
  rfl

@[simp] lemma peirceBasisGen_apply_S {a b c r : ℕ} (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin a) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin b) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin c) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin r) K (ZpdPeirce.C (K := K) e)) (i : Fin a) :
    peirceBasisGen e he bS bX bY bC (Sum.inl i) = (bS i : A) := by
  simp only [peirceBasisGen, Module.Basis.map_apply, Module.Basis.prod_apply,
    Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, peirceEquiv_symm_apply,
    Submodule.coe_zero, add_zero, zero_add]
  change (bS i : A) + 0 + 0 + 0 = (bS i : A)
  rw [add_zero, add_zero, add_zero]

@[simp] lemma peirceBasisGen_apply_X {a b c r : ℕ} (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin a) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin b) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin c) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin r) K (ZpdPeirce.C (K := K) e)) (i : Fin b) :
    peirceBasisGen e he bS bX bY bC (Sum.inr (Sum.inl i)) = (bX i : A) := by
  simp only [peirceBasisGen, Module.Basis.map_apply, Module.Basis.prod_apply,
    Sum.elim_inr, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
    LinearMap.inr_apply, peirceEquiv_symm_apply, Submodule.coe_zero, add_zero, zero_add]
  change (bX i : A) + 0 + 0 = (bX i : A)
  rw [add_zero, add_zero]

@[simp] lemma peirceBasisGen_apply_Y {a b c r : ℕ} (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin a) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin b) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin c) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin r) K (ZpdPeirce.C (K := K) e)) (i : Fin c) :
    peirceBasisGen e he bS bX bY bC (Sum.inr (Sum.inr (Sum.inl i))) = (bY i : A) := by
  simp only [peirceBasisGen, Module.Basis.map_apply, Module.Basis.prod_apply,
    Sum.elim_inr, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
    LinearMap.inr_apply, peirceEquiv_symm_apply, Submodule.coe_zero, add_zero, zero_add]

@[simp] lemma peirceBasisGen_apply_C {a b c r : ℕ} (e : A) (he : e * e = e)
    (bS : Module.Basis (Fin a) K (ZpdPeirce.S (K := K) e))
    (bX : Module.Basis (Fin b) K (ZpdPeirce.X (K := K) e))
    (bY : Module.Basis (Fin c) K (ZpdPeirce.Y (K := K) e))
    (bC : Module.Basis (Fin r) K (ZpdPeirce.C (K := K) e)) (i : Fin r) :
    peirceBasisGen e he bS bX bY bC (Sum.inr (Sum.inr (Sum.inr i))) = (bC i : A) := by
  simp only [peirceBasisGen, Module.Basis.map_apply, Module.Basis.prod_apply,
    Sum.elim_inr, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    peirceEquiv_symm_apply, Submodule.coe_zero, add_zero, zero_add]

end PeirceBasisTools

section BasisTools

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- In a two-dimensional space, any nonzero vector is the first vector of a basis. -/
noncomputable def basisFin2WithFirst (hV : Module.finrank K V = 2)
    (v0 : V) (hv0 : v0 ≠ 0) : Module.Basis (Fin 2) K V := by
  classical
  let P : Submodule K V := Submodule.span K {v0}
  have hPdim : Module.finrank K P = 1 := by
    simpa [P] using finrank_span_singleton (K := K) (v := v0) hv0
  let Q : Submodule K V := Classical.choose P.exists_isCompl
  have hQ : IsCompl P Q := Classical.choose_spec P.exists_isCompl
  have hQdim : Module.finrank K Q = 1 := by
    have h := Submodule.finrank_add_eq_of_isCompl hQ
    rw [hPdim, hV] at h
    linarith
  let vP : P := ⟨v0, Submodule.subset_span (Set.mem_singleton v0)⟩
  have hvP : vP ≠ 0 := by
    intro h
    exact hv0 (congrArg Subtype.val h)
  let bP : Module.Basis (Fin 1) K P :=
    basisSingleton (Fin 1) (K := K) hPdim vP hvP
  let bQ : Module.Basis (Fin 1) K Q := Module.finBasisOfFinrankEq K Q hQdim
  let ePQ : (P × Q) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl P Q hQ
  let bPQ : Module.Basis (Fin 1 ⊕ Fin 1) K V := (bP.prod bQ).map ePQ
  exact bPQ.reindex (finSumFinEquiv : (Fin 1 ⊕ Fin 1) ≃ Fin 2)

@[simp] lemma basisFin2WithFirst_zero (hV : Module.finrank K V = 2)
    (v0 : V) (hv0 : v0 ≠ 0) :
    basisFin2WithFirst (K := K) hV v0 hv0 0 = v0 := by
  classical
  have h0 : (finSumFinEquiv : (Fin 1 ⊕ Fin 1) ≃ Fin 2).symm 0 = Sum.inl 0 := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    simp only [finSumFinEquiv_apply_left]
    apply Fin.ext
    rfl
  simp only [basisFin2WithFirst, Module.Basis.reindex_apply, h0,
    Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
    Function.comp_apply, LinearMap.inl_apply, basisSingleton_apply,
    Submodule.coe_prodEquivOfIsCompl', Submodule.coe_mk, Submodule.coe_zero,
    add_zero]

/-- In a three-dimensional space, any nonzero vector is the first vector of a basis. -/
noncomputable def basisFin3WithFirst (hV : Module.finrank K V = 3)
    (v0 : V) (hv0 : v0 ≠ 0) : Module.Basis (Fin 3) K V := by
  classical
  let P : Submodule K V := Submodule.span K {v0}
  have hPdim : Module.finrank K P = 1 := by
    simpa [P] using finrank_span_singleton (K := K) (v := v0) hv0
  let Q : Submodule K V := Classical.choose P.exists_isCompl
  have hQ : IsCompl P Q := Classical.choose_spec P.exists_isCompl
  have hQdim : Module.finrank K Q = 2 := by
    have h := Submodule.finrank_add_eq_of_isCompl hQ
    rw [hPdim, hV] at h
    linarith
  let vP : P := ⟨v0, Submodule.subset_span (Set.mem_singleton v0)⟩
  have hvP : vP ≠ 0 := by
    intro h
    exact hv0 (congrArg Subtype.val h)
  let bP : Module.Basis (Fin 1) K P :=
    basisSingleton (Fin 1) (K := K) hPdim vP hvP
  let bQ : Module.Basis (Fin 2) K Q := Module.finBasisOfFinrankEq K Q hQdim
  let ePQ : (P × Q) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl P Q hQ
  let bPQ : Module.Basis (Fin 1 ⊕ Fin 2) K V := (bP.prod bQ).map ePQ
  exact bPQ.reindex (finSumFinEquiv : (Fin 1 ⊕ Fin 2) ≃ Fin 3)

@[simp] lemma basisFin3WithFirst_zero (hV : Module.finrank K V = 3)
    (v0 : V) (hv0 : v0 ≠ 0) :
    basisFin3WithFirst (K := K) hV v0 hv0 0 = v0 := by
  classical
  have h0 : (finSumFinEquiv : (Fin 1 ⊕ Fin 2) ≃ Fin 3).symm 0 = Sum.inl 0 := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    simp only [finSumFinEquiv_apply_left]
    apply Fin.ext
    rfl
  simp only [basisFin3WithFirst, Module.Basis.reindex_apply, h0,
    Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
    Function.comp_apply, LinearMap.inl_apply, basisSingleton_apply,
    Submodule.coe_prodEquivOfIsCompl', Submodule.coe_mk, Submodule.coe_zero,
    add_zero]

/-- In a one-dimensional space, every vector is a scalar multiple of the basis vector. -/
lemma exists_smul_of_basis_fin1 (b : Module.Basis (Fin 1) K V) (v : V) :
    ∃ c : K, v = c • b 0 := by
  refine ⟨b.repr v 0, ?_⟩
  have h := b.sum_repr v
  rw [Fin.sum_univ_one] at h
  exact h.symm

/-- Shearing the second vector of a two-element basis by the first preserves a basis. -/
lemma linearIndependent_fin2_shear (b : Module.Basis (Fin 2) K V) (c : K) :
    LinearIndependent K ![b 0, b 1 - c • b 0] := by
  have hb := linearIndependent_fin2.mp b.linearIndependent
  rw [linearIndependent_fin2]
  constructor
  · intro hzero
    have hzero' : b 1 - c • b 0 = 0 := by simpa using hzero
    have hb1 : b 1 = c • b 0 := by
      rwa [sub_eq_zero] at hzero'
    by_cases hc : c = 0
    · rw [hc, zero_smul] at hb1
      exact hb.1 hb1
    · have h1 : c⁻¹ • b 1 = b 0 := by
        rw [hb1, smul_smul, inv_mul_cancel₀ hc, one_smul]
      exact hb.2 c⁻¹ h1
  · intro a ha
    have hrel : a • b 1 = (a * c + 1) • b 0 := by
      have h' : a • (b 1 - c • b 0) = b 0 := by simpa using ha
      rw [smul_sub, smul_smul, sub_eq_iff_eq_add'] at h'
      calc
        a • b 1 = (a * c) • b 0 + b 0 := h'
        _ = (a * c + 1) • b 0 := by
            rw [add_smul, one_smul]
    have hb0ne : b 0 ≠ 0 := Module.Basis.ne_zero b 0
    by_cases ha0 : a = 0
    · rw [ha0, zero_smul, zero_mul, zero_add, one_smul] at hrel
      exact hb0ne hrel.symm
    · have hcoef : b 1 = (a⁻¹ * (a * c + 1)) • b 0 := by
        have := congrArg (fun z => a⁻¹ • z) hrel
        simpa only [smul_smul, inv_mul_cancel₀ ha0, one_smul] using this
      by_cases hd : a⁻¹ * (a * c + 1) = 0
      · rw [hd, zero_smul] at hcoef
        exact hb.1 hcoef
      · have h1 : (a⁻¹ * (a * c + 1))⁻¹ • b 1 = b 0 := by
          rw [hcoef, smul_smul, inv_mul_cancel₀ hd, one_smul]
        exact hb.2 _ h1

noncomputable def basisFin2Shear (hV : Module.finrank K V = 2)
    (b : Module.Basis (Fin 2) K V) (c : K) :
    Module.Basis (Fin 2) K V :=
  basisOfLinearIndependentOfCardEqFinrank
    (K := K) (V := V) (b := ![b 0, b 1 - c • b 0])
    (linearIndependent_fin2_shear b c) (by rw [Fintype.card_fin, hV])

@[simp] lemma basisFin2Shear_zero (hV : Module.finrank K V = 2)
    (b : Module.Basis (Fin 2) K V) (c : K) :
    basisFin2Shear (K := K) hV b c 0 = b 0 := by
  change basisOfLinearIndependentOfCardEqFinrank (K := K)
    (b := ![b 0, b 1 - c • b 0]) _ _ 0 = b 0
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero]

@[simp] lemma basisFin2Shear_one (hV : Module.finrank K V = 2)
    (b : Module.Basis (Fin 2) K V) (c : K) :
    basisFin2Shear (K := K) hV b c 1 = b 1 - c • b 0 := by
  change basisOfLinearIndependentOfCardEqFinrank (K := K)
    (b := ![b 0, b 1 - c • b 0]) _ _ 1 = b 1 - c • b 0
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_one,
    Matrix.cons_val_zero]

/-- Build a two-element basis from two nonzero vectors whose second vector lies
in the kernel of a functional that does not vanish on the first. -/
lemma linearIndependent_fin2_of_not_smul (v0 v1 : V) (hv1 : v1 ≠ 0)
    (hnot : ∀ c : K, c • v1 ≠ v0) :
    LinearIndependent K ![v0, v1] := by
  rw [linearIndependent_fin2]
  exact ⟨by simpa using hv1, by simpa using hnot⟩

end BasisTools

end ZpdGenNonnil
