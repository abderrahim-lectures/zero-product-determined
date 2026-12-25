import Research.Zpd.ZadSimple

open Research.Zpd

/-!
# Hu--Xiao Theorem 3.3: zero action determined irreducible modules

This file formalizes `thm:recall-irreducible` of
`papers/zpd-zad-modules.tex` (Hu--Xiao, arXiv:1707.09290v1, Theorem 3.3,
pp. 5--6).

Let `K` be a field, `A` a unital associative `K`-algebra and `V` a
finite-dimensional irreducible (`IsSimpleModule A V`) unital `A`-module.
The theorem states that `V` is zero action determined if and only if
`dim_K V > dim_K (Module.End A V)` or `dim_K (Module.End A V) = 1`.

The proof uses Schur's lemma (the endomorphism ring `D = Module.End A V`
is a division ring), the Jacobson density theorem
(`Module.Finite.toModuleEnd_moduleEnd_surjective`), the identification
`End_D(V) ≅ M_n(Dᵐᵒᵖ)` for `n = dim_D V`, and the already formalized
division-algebra and matrix-algebra results of `ZadSimple.lean`.
-/

open scoped TensorProduct
open LinearMap
open Module

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Zpd
namespace Zad

section Transfer

variable {K B C V W : Type*} [Field K] [Ring B] [Algebra K B] [Ring C] [Algebra K C]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- One direction of transport of the ZAD property across a `K`-algebra
equivalence `eA : B ≃ₐ[K] C` and a `K`-linear equivalence `eM : V ≃ₗ[K] W`
which intertwine the two linear actions. -/
private theorem isZAD_of_algEquiv_linearEquiv
    (actB : B →ₗ[K] V →ₗ[K] V) (actC : C →ₗ[K] W →ₗ[K] W)
    (eA : B ≃ₐ[K] C) (eM : V ≃ₗ[K] W)
    (h : ∀ b v, eM (actB b v) = actC (eA b) (eM v))
    (hB : IsZAD actB) : IsZAD actC := by
  intro f hf
  -- Pull back the bilinear form `f` along `eA` and `eM`.
  let fB : B →ₗ[K] V →ₗ[K] K :=
    { toFun := fun b =>
        { toFun := fun v => f (eA b) (eM v)
          map_add' := by
            intro v₁ v₂
            simp only [map_add]
          map_smul' := by
            intro c v
            simp only [map_smul, RingHom.id_apply] }
      map_add' := by
        intro b₁ b₂
        ext v
        change f (eA (b₁ + b₂)) (eM v) =
          f (eA b₁) (eM v) + f (eA b₂) (eM v)
        rw [map_add, map_add]
        rfl
      map_smul' := by
        intro c b
        ext v
        change f (eA (c • b)) (eM v) = c • f (eA b) (eM v)
        rw [map_smul, map_smul]
        rfl }
  -- Vanishing of `fB` on zero-action pairs follows from the intertwining.
  have hfB : ∀ b v, actB b v = 0 → fB b v = 0 := by
    intro b v hbv
    change f (eA b) (eM v) = 0
    refine hf (eA b) (eM v) ?_
    have hh := h b v
    rw [hbv, map_zero] at hh
    exact hh.symm
  obtain ⟨Φ, hΦ⟩ := hB fB hfB
  -- Transport the factor `Φ` back through `eM`.
  refine ⟨Φ.comp eM.symm.toLinearMap, ?_⟩
  intro c w
  let b : B := eA.symm c
  let v : V := eM.symm w
  have hb : eA b = c := eA.apply_symm_apply c
  have hv : eM v = w := eM.apply_symm_apply w
  have hfval : fB b v = f c w := by
    change f (eA b) (eM v) = f c w
    rw [hb, hv]
  have hact : eM (actB b v) = actC c w := by
    rw [h b v, hb, hv]
  have hsymm : eM.symm (actC c w) = actB b v := by
    rw [← hact, eM.symm_apply_apply]
  calc
    f c w = fB b v := hfval.symm
    _ = Φ (actB b v) := hΦ b v
    _ = Φ (eM.symm (actC c w)) := by rw [hsymm]
    _ = (Φ.comp eM.symm.toLinearMap) (actC c w) := rfl

/-- Transport of `IsZAD` across a `K`-algebra equivalence and an
intertwining `K`-linear equivalence of the acted-on spaces. -/
theorem isZAD_algEquiv_linearEquiv
    (actB : B →ₗ[K] V →ₗ[K] V) (actC : C →ₗ[K] W →ₗ[K] W)
    (eA : B ≃ₐ[K] C) (eM : V ≃ₗ[K] W)
    (h : ∀ b v, eM (actB b v) = actC (eA b) (eM v)) :
    IsZAD actB ↔ IsZAD actC := by
  constructor
  · exact isZAD_of_algEquiv_linearEquiv actB actC eA eM h
  · intro hC
    have h' : ∀ c w, eM.symm (actC c w) = actB (eA.symm c) (eM.symm w) := by
      intro c w
      apply eM.injective
      rw [eM.apply_symm_apply, h, eA.apply_symm_apply, eM.apply_symm_apply]
    exact isZAD_of_algEquiv_linearEquiv actC actB eA.symm eM.symm h' hC

/-- `IsZPDAlgebra` is invariant under `K`-algebra equivalences: identify the
regular modules and apply `isZAD_algEquiv_linearEquiv`. -/
theorem isZPDAlgebra_congr {K B C : Type*} [Field K] [Ring B] [Algebra K B]
    [Ring C] [Algebra K C] (e : B ≃ₐ[K] C) :
    Research.Zpd.IsZPDAlgebra (K := K) (A := B) ↔
      Research.Zpd.IsZPDAlgebra (K := K) (A := C) := by
  rw [isZPDAlgebra_iff_regular_isZADModule, isZPDAlgebra_iff_regular_isZADModule]
  exact isZAD_algEquiv_linearEquiv (moduleAct K B B) (moduleAct K C C)
    e e.toLinearEquiv (by
      intro b x
      change e (b * x) = e b * e x
      exact e.map_mul b x)

end Transfer

section Irreducible

variable {K A V : Type*} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]

local notation "D" => Module.End A V
local notation "E" => Module.End D V

/-- The Jacobson-density algebra homomorphism
`A →ₐ[K] End_D(V)`, where `D = End_A(V)` acts on `V` by evaluation.
It is a `K`-algebra homomorphism because the `A`-action is `K`-linear. -/
noncomputable def densityAlgHom [IsSimpleModule A V] : A →ₐ[K] E :=
  AlgHom.ofLinearMap
    { toFun := fun a => Module.toModuleEnd D (S := A) V a
      map_add' := by
        intro a b
        exact map_add (Module.toModuleEnd D (S := A) V) a b
      map_smul' := by
        intro c a
        apply LinearMap.ext
        intro v
        -- Both sides evaluate to `c • (a • v)`.
        change (c • a) • v = (c • Module.toModuleEnd D (S := A) V a) v
        rw [smul_assoc c a v]
        rfl }
    (by
      apply LinearMap.ext
      intro v
      change (1 : A) • v = v
      exact one_smul A v)
    (by
      intro a b
      apply LinearMap.ext
      intro v
      change (a * b) • v = a • (b • v)
      exact mul_smul a b v)

/-- Evaluation of the density map on a vector is the original `A`-action. -/
@[simp]
lemma densityAlgHom_apply [IsSimpleModule A V] (a : A) (v : V) :
    densityAlgHom (K := K) (A := A) (V := V) a v = a • v := rfl

/-- The algebra equivalence `End_D(V) ≃ₐ[K] M_n(Dᵐᵒᵖ)` obtained from a
`D`-basis of `V`, where `n` is the number of basis vectors. -/
noncomputable def endEquivMatrixOfBasis [IsSimpleModule A V] {n : ℕ}
    (b : Module.Basis (Fin n) D V) :
    E ≃ₐ[K] Matrix (Fin n) (Fin n) (Dᵐᵒᵖ) := by
  let e : V ≃ₗ[D] (Fin n → D) := b.equivFun
  let hEnd : E ≃ₐ[K] Module.End D (Fin n → D) := e.conjAlgEquiv K
  let hMat : Matrix (Fin n) (Fin n) D ≃ₐ[K]
      (Module.End D (Fin n → D))ᵐᵒᵖ :=
    matrixAlgEquivEndVecMulOpposite (ι := Fin n) (R := K) (A := D)
  let hEnd2 : E ≃ₐ[K] (Matrix (Fin n) (Fin n) D)ᵐᵒᵖ :=
    hEnd.trans ((AlgEquiv.opOp K (Module.End D (Fin n → D))).trans
      (AlgEquiv.op hMat.symm))
  exact hEnd2.trans
    (AlgEquiv.mopMatrix (R := K) (m := Fin n) (α := D)).symm

/-- Hu--Xiao Theorem 3.3, in the form used by the paper.

Let `K` be a field, `A` a unital associative `K`-algebra and `V` a
finite-dimensional irreducible unital `A`-module. Then `V` is zero action
determined if and only if
`dim_K V > dim_K End_A(V)` or `dim_K End_A(V) = 1`. -/
theorem isZADModule_iff_finrank_gt_or_finrank_end_eq_one
    [FiniteDimensional K V] [IsSimpleModule A V] :
    IsZADModule K A V ↔
      Module.finrank K V > Module.finrank K D ∨
        Module.finrank K D = 1 := by
  classical
  haveI : Nontrivial V := IsSimpleModule.nontrivial A V
  -- `D = End_A(V)` is a division ring (Schur's lemma) and `V` is finite
  -- over `D`, so Jacobson density applies.
  have hfinDV : Module.Finite D V :=
    Module.Finite.of_restrictScalars_finite K D V
  letI : Module.Finite D V := hfinDV
  -- The Jacobson-density algebra map `A → End_D(V)` is surjective.
  let φ : A →ₐ[K] E := densityAlgHom (K := K) (A := A) (V := V)
  have hsurj : Function.Surjective φ := by
    intro f
    have hf : Function.Surjective (Module.toModuleEnd D (S := A) V) :=
      Module.Finite.toModuleEnd_moduleEnd_surjective
    obtain ⟨a, ha⟩ := hf f
    refine ⟨a, ?_⟩
    change (Module.toModuleEnd D (S := A) V a) = f
    exact ha
  let J : Ideal A := RingHom.ker (φ : A →+* E)
  -- `J` annihilates `V`.
  have hJ : ∀ j ∈ J, ∀ v : V, j • v = 0 := by
    intro j hj v
    have hφj : φ j = 0 := by
      have hj' : (φ : A →+* E) j = 0 := RingHom.mem_ker.mp hj
      exact hj'
    have heval : (φ j) v = j • v := by
      change (Module.toModuleEnd D (S := A) V j) v = j • v
      rfl
    rw [hφj] at heval
    simpa only [LinearMap.zero_apply] using heval.symm
  have hquot : ∀ j ∈ J, moduleAct K A V j = 0 := by
    intro j hj
    ext v
    simpa only [moduleAct_apply, LinearMap.zero_apply] using hJ j hj v
  -- Quotient invariance reduces the problem to `A/J ≅ End_D(V)`.
  have hqIff : IsZADModule K A V ↔
      IsZAD (quotientAct J (moduleAct K A V) hquot) :=
    isZADModule_iff_quotient_of_annihilates J hJ
  -- First isomorphism theorem for the density map.
  let eAB : (A ⧸ J) ≃ₐ[K] E :=
    Ideal.quotientKerAlgEquivOfSurjective (f := φ) hsurj
  -- Basic dimension facts.
  have hDpos : 0 < Module.finrank K D := Module.finrank_pos
  have hnpos : 0 < Module.finrank D V := Module.finrank_pos
  have hdim : Module.finrank K V =
      Module.finrank K D * Module.finrank D V :=
    (Module.finrank_mul_finrank K D V).symm
  by_cases hn2 : 2 ≤ Module.finrank D V
  · -- Case `n = dim_D V ≥ 2`: `A/J ≅ M_n(Dᵐᵒᵖ)` is a matrix algebra
    -- with `n ≥ 2`, hence zero product determined, and every module over it
    -- is zero action determined.
    let b : Module.Basis (Fin (Module.finrank D V)) D V := Module.finBasis D V
    let eED : E ≃ₐ[K]
        Matrix (Fin (Module.finrank D V)) (Fin (Module.finrank D V)) Dᵐᵒᵖ :=
      endEquivMatrixOfBasis (K := K) (A := A) (V := V) b
    have hMat : Research.Zpd.IsZPDAlgebra (K := K)
        (A := Matrix (Fin (Module.finrank D V))
          (Fin (Module.finrank D V)) Dᵐᵒᵖ) :=
      matrix_isZPDAlgebra_division (K := K) (n := Module.finrank D V) hn2
    have hE : Research.Zpd.IsZPDAlgebra (K := K) (A := E) :=
      (isZPDAlgebra_congr eED).mpr hMat
    have hEV : IsZADModule K E V := isZADModule_of_isZPDAlgebra hE V
    -- Transport from `End_D(V)` to `A/J` along the density isomorphism.
    have htransfer : ∀ (q : A ⧸ J) (v : V),
        (LinearEquiv.refl K V) (quotientAct J (moduleAct K A V) hquot q v) =
          moduleAct K E V (eAB q) ((LinearEquiv.refl K V) v) := by
      intro q v
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (J : Submodule A A) q
      rw [Submodule.mkQ_apply]
      simp only [LinearEquiv.refl_apply, quotientAct_mk]
      have hmk : eAB (Submodule.Quotient.mk a) = φ a :=
        Ideal.quotientKerAlgEquivOfSurjective_mk (f := φ) hsurj a
      rw [hmk]
      change moduleAct K A V a v = moduleAct K E V (φ a) v
      rw [moduleAct_apply, moduleAct_apply]
      exact (densityAlgHom_apply (K := K) (A := A) (V := V) a v).symm
    have hQ : IsZAD (quotientAct J (moduleAct K A V) hquot) :=
      (isZAD_algEquiv_linearEquiv
        (quotientAct J (moduleAct K A V) hquot)
        (moduleAct K E V) eAB (LinearEquiv.refl K V) htransfer).mpr hEV
    have hleft : IsZADModule K A V := hqIff.mpr hQ
    have hlt : Module.finrank K V > Module.finrank K D := by
      have h1n : 1 < Module.finrank D V :=
        Nat.lt_of_lt_of_le (by norm_num) hn2
      have hlt' : Module.finrank K D * 1 <
          Module.finrank K D * Module.finrank D V :=
        Nat.mul_lt_mul_of_pos_left h1n hDpos
      rw [mul_one] at hlt'
      rwa [hdim]
    exact ⟨fun _ => Or.inl hlt, fun _ => hleft⟩
  · -- Case `n = dim_D V = 1`: then `A/J ≅ Dᵐᵒᵖ` and `V` is the
    -- regular module of this division algebra, so the division-algebra
    -- criterion reduces to `dim_K D = 1`.
    have hnlt : Module.finrank D V < 2 := Nat.lt_of_not_ge hn2
    have hle : Module.finrank D V ≤ 1 := Nat.lt_succ_iff.mp hnlt
    have hge : 1 ≤ Module.finrank D V := Nat.succ_le_iff.mpr hnpos
    have hn1 : Module.finrank D V = 1 := Nat.le_antisymm hle hge
    let b1 : Module.Basis (Fin 1) D V := Module.finBasisOfFinrankEq D V hn1
    -- `End_D(V) ≅ M_1(Dᵐᵒᵖ) ≅ Dᵐᵒᵖ`.
    let eED1 : E ≃ₐ[K] Dᵐᵒᵖ :=
      (endEquivMatrixOfBasis (K := K) (A := A) (V := V) b1).trans
        (Matrix.uniqueAlgEquiv (R := K) (m := Fin 1) (A := Dᵐᵒᵖ))
    let eQ : (A ⧸ J) ≃ₐ[K] Dᵐᵒᵖ := eAB.trans eED1
    -- `E = End_D(V)` acts on `V`; evaluation at the basis vector `v0`
    -- identifies `V` with the regular `E`-module.
    let v0 : V := b1 0
    let evAt : E →ₗ[K] V :=
      { toFun := fun f => f v0
        map_add' := by
          intro f g
          exact LinearMap.add_apply f g v0
        map_smul' := by
          intro c f
          rfl }
    have hinj : Function.Injective evAt := by
      intro f g hfg
      apply LinearMap.ext
      intro v
      have hv : v = b1.repr v 0 • v0 := by
        have hsum := b1.sum_repr v
        simpa [v0] using hsum.symm
      rw [hv, map_smul, map_smul]
      have hfg' : f v0 = g v0 := hfg
      rw [hfg']
    have hsurjEv : Function.Surjective evAt := by
      intro w
      let f : E :=
        (b1.constr ℕ (fun _ : Fin 1 => w) : V →ₗ[D] V)
      refine ⟨f, ?_⟩
      change (b1.constr ℕ (fun _ : Fin 1 => w)) (b1 0) = w
      exact b1.constr_basis ℕ (fun _ : Fin 1 => w) 0
    let e1 : E ≃ₗ[K] V := LinearEquiv.ofBijective evAt ⟨hinj, hsurjEv⟩
    let eM : V ≃ₗ[K] Dᵐᵒᵖ := e1.symm.trans eED1.toLinearEquiv
    -- `e1.symm` converts evaluation into left multiplication in `E`.
    have he1_symm_eval : ∀ (f : E) (w : V),
        e1.symm (f w) = f * e1.symm w := by
      intro f w
      apply e1.injective
      rw [e1.apply_symm_apply]
      have hw : evAt (e1.symm w) = w := by
        change e1 (e1.symm w) = w
        exact e1.apply_symm_apply w
      change f w = evAt (f * e1.symm w)
      change f w = (f * e1.symm w) v0
      rw [Module.End.mul_eq_comp]
      change f w = f ((e1.symm w) v0)
      rw [show (e1.symm w) v0 = w from hw]
    -- Intertwining with the regular action on `Dᵐᵒᵖ`.
    have htransfer : ∀ (q : A ⧸ J) (v : V),
        eM (quotientAct J (moduleAct K A V) hquot q v) =
          moduleAct K Dᵐᵒᵖ Dᵐᵒᵖ (eQ q) (eM v) := by
      intro q v
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (J : Submodule A A) q
      rw [Submodule.mkQ_apply]
      simp only [quotientAct_mk, moduleAct_apply]
      rw [show a • v = (φ a) v by
        exact (densityAlgHom_apply (K := K) (A := A) (V := V) a v).symm]
      change eED1 (e1.symm ((φ a) v)) =
        (eQ (Submodule.Quotient.mk a)) • eED1 (e1.symm v)
      rw [he1_symm_eval]
      have hmk : eAB (Submodule.Quotient.mk a) = φ a :=
        Ideal.quotientKerAlgEquivOfSurjective_mk (f := φ) hsurj a
      have heQ : eQ (Submodule.Quotient.mk a) = eED1 (φ a) := by
        change eED1 (eAB (Submodule.Quotient.mk a)) = eED1 (φ a)
        rw [hmk]
      rw [heQ]
      change eED1 (φ a * e1.symm v) = eED1 (φ a) * eED1 (e1.symm v)
      exact eED1.map_mul (φ a) (e1.symm v)
    have hDadj : IsZAD (quotientAct J (moduleAct K A V) hquot) ↔
        IsZAD (moduleAct K Dᵐᵒᵖ Dᵐᵒᵖ) :=
      isZAD_algEquiv_linearEquiv
        (quotientAct J (moduleAct K A V) hquot)
        (moduleAct K Dᵐᵒᵖ Dᵐᵒᵖ) eQ eM htransfer
    have hfinrank_op : Module.finrank K Dᵐᵒᵖ = Module.finrank K D := by
      have h := LinearEquiv.finrank_eq
        (MulOpposite.opLinearEquiv K (M := D))
      exact h.symm
    have hL1 : IsZADModule K A V ↔ Module.finrank K D = 1 := by
      rw [hqIff]
      constructor
      · intro hQ
        have hD : IsZADModule K Dᵐᵒᵖ Dᵐᵒᵖ := hDadj.mp hQ
        have hfr : Module.finrank K Dᵐᵒᵖ = 1 :=
          (isZADModule_division_self_iff (K := K)).mp hD
        rwa [hfinrank_op] at hfr
      · intro hd
        have hD : IsZADModule K Dᵐᵒᵖ Dᵐᵒᵖ :=
          (isZADModule_division_self_iff (K := K)).mpr (by
            rw [hfinrank_op]
            exact hd)
        exact hDadj.mpr hD
    have hR : (Module.finrank K V > Module.finrank K D ∨
        Module.finrank K D = 1) ↔ Module.finrank K D = 1 := by
      have hdim1 : Module.finrank K V = Module.finrank K D := by
        rw [hdim, hn1, mul_one]
      constructor
      · intro h
        rcases h with hgt | h1
        · rw [hdim1] at hgt
          exact absurd hgt (Nat.lt_irrefl (Module.finrank K D))
        · exact h1
      · intro h1
        exact Or.inr h1
    exact hL1.trans hR.symm

end Irreducible

end Zad
end Zpd

namespace Zpd
namespace PaperZadModules

/-- Paper-facing wrapper for Hu--Xiao Theorem 3.3
(`thm:recall-irreducible`). -/
theorem paper_thm_recall_irreducible
    {K A V : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [FiniteDimensional K V] [IsSimpleModule A V] :
    Zpd.Zad.IsZADModule K A V ↔
      Module.finrank K V > Module.finrank K (Module.End A V) ∨
        Module.finrank K (Module.End A V) = 1 :=
  Zpd.Zad.isZADModule_iff_finrank_gt_or_finrank_end_eq_one

end PaperZadModules
end Zpd