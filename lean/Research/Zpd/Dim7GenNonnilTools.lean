import Research.Zpd.Dim7GenNonnilBase


/-!
# Basis presentations of `Alg7Gen` models

If seven vectors `w i` form a basis of `K⁷` and their products in `A`
follow the structure constants of a model `M`, then `A` is isomorphic to `M`.
-/

open LinearMap
open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

/-- The product of two standard basis vectors in `A` expanded through `A.n`. -/
lemma mul_bvec_bvec_apply (A : Alg7Gen K) (r c l : Fin 7) :
    A.mul (bvec r) (bvec c) l = (A.n r c l : K) := by
  rw [Alg7Gen.mul_apply]
  simp only [bvec, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Alg7Gen.c]
  simp only [one_mul]

lemma mul_eq_sum_bvec_right (A : Alg7Gen K) (x y : V7 K) :
    A.mul x y = ∑ j : Fin 7, y j • A.mul x (bvec j) := by
  conv_lhs => rw [eq_sum_bvec y]
  change (A.mulBilin x) (∑ j : Fin 7, y j • bvec j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  rfl

lemma mul_eq_sum_bvec_left (A : Alg7Gen K) (x y : V7 K) :
    A.mul x y = ∑ i : Fin 7, x i • A.mul (bvec i) y := by
  conv_lhs => rw [eq_sum_bvec x]
  change (A.mulBilin (∑ i : Fin 7, x i • bvec i)) y = _
  rw [map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Alg7Gen.mul]

lemma bvec_eq_piBasisFun (i : Fin 7) :
    bvec (K := K) i = (Pi.basisFun K (Fin 7)) i := by
  rw [Pi.basisFun_apply]
  rfl

/-- The linear map sending the `i`-th standard basis vector to `w i`. -/
noncomputable def linOfVec (w : Fin 7 → V7 K) : V7 K →ₗ[K] V7 K :=
  (Pi.basisFun K (Fin 7)).constr K w

@[simp] lemma linOfVec_bvec (w : Fin 7 → V7 K) (i : Fin 7) :
    linOfVec w (bvec i) = w i := by
  simp only [linOfVec, bvec_eq_piBasisFun]
  exact (Pi.basisFun K (Fin 7)).constr_basis K w i

lemma linOfVec_apply_sum (w : Fin 7 → V7 K) (x : V7 K) :
    linOfVec w x = ∑ i : Fin 7, x i • w i := by
  conv_lhs => rw [eq_sum_bvec x]
  simp only [map_sum, map_smul, linOfVec_bvec]

/-- A linearly independent family of seven vectors gives a linear equivalence
sending the standard basis vectors to it. -/
noncomputable def linearEquivOfVec (w : Fin 7 → V7 K)
    (hw : LinearIndependent K w) : V7 K ≃ₗ[K] V7 K := by
  let b := basisOfLinearIndependentOfCardEqFinrank hw (by simp [finrank_V7])
  have hb : ∀ i : Fin 7, b i = w i := by
    intro i
    simp [b]
  let L := linOfVec w
  let M : V7 K →ₗ[K] V7 K := b.constr K (fun i => bvec i)
  have hL : ∀ i, L (bvec i) = b i := by
    intro i; rw [linOfVec_bvec, ← hb i]
  have hM : ∀ i, M (b i) = bvec i := by
    intro i
    exact b.constr_basis K (fun i => bvec i) i
  have hML : ∀ x, M (L x) = x := by
    intro x
    conv_lhs => rw [eq_sum_bvec x]
    simp only [map_sum, map_smul]
    have : ∀ i, M (L (bvec i)) = bvec i := by
      intro i; rw [hL, hM]
    simp only [this]
    exact (eq_sum_bvec x).symm
  have hLM : ∀ y, L (M y) = y := by
    intro y
    have hy := b.sum_repr y
    have hsum : M y = ∑ i, (b.repr y i) • M (b i) := by
      conv_lhs => rw [← hy]
      simp only [map_sum, map_smul]
    rw [hsum]
    simp only [map_sum, map_smul, hM, hL]
    exact hy
  exact
    { toFun := L
      invFun := M
      map_add' := L.map_add
      map_smul' := L.map_smul
      left_inv := hML
      right_inv := hLM }

@[simp] lemma linearEquivOfVec_bvec (w : Fin 7 → V7 K)
    (hw : LinearIndependent K w) (i : Fin 7) :
    linearEquivOfVec w hw (bvec i) = w i := by
  change linOfVec w (bvec i) = w i
  exact linOfVec_bvec w i

lemma linearEquivOfVec_apply_sum (w : Fin 7 → V7 K)
    (hw : LinearIndependent K w) (x : V7 K) :
    linearEquivOfVec w hw x = ∑ i : Fin 7, x i • w i := by
  change linOfVec w x = _
  exact linOfVec_apply_sum w x

/-- Expansion of a product in the standard basis. -/
lemma mul_eq_sum_bvec_bvec (A : Alg7Gen K) (x y : V7 K) :
    A.mul x y = ∑ i : Fin 7, ∑ j : Fin 7,
      (x i * y j) • A.mul (bvec i) (bvec j) := by
  rw [mul_eq_sum_bvec_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_eq_sum_bvec_right, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]

lemma mul_sum_smul_left (A : Alg7Gen K) {ι : Type*} [Fintype ι]
    (w : ι → V7 K) (x : ι → K) (z : V7 K) :
    A.mul (∑ i, x i • w i) z = ∑ i, x i • A.mul (w i) z := by
  change A.mulBilin (∑ i, x i • w i) z = _
  rw [map_sum]
  simp only [map_smul, LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Alg7Gen.mul]

lemma mul_sum_smul_right (A : Alg7Gen K) {ι : Type*} [Fintype ι]
    (z : V7 K) (w : ι → V7 K) (y : ι → K) :
    A.mul z (∑ j, y j • w j) = ∑ j, y j • A.mul z (w j) := by
  change A.mulBilin z (∑ j, y j • w j) = _
  rw [map_sum]
  simp only [map_smul, Alg7Gen.mul]

/-- Product of two linear combinations of a family of vectors. -/
lemma mul_sum_smul (A : Alg7Gen K) {ι : Type*} [Fintype ι]
    (w : ι → V7 K) (x y : ι → K) :
    A.mul (∑ i, x i • w i) (∑ j, y j • w j) =
      ∑ i, ∑ j, (x i * y j) • A.mul (w i) (w j) := by
  rw [mul_sum_smul_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_sum_smul_right, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]

/-- The product of two standard basis vectors in `A` expanded through `A.n`. -/
lemma mul_bvec_bvec_eq_sum (A : Alg7Gen K) (i j : Fin 7) :
    A.mul (bvec i) (bvec j) = ∑ l : Fin 7, (A.n i j l : K) • bvec l := by
  ext l
  rw [mul_bvec_bvec_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ l' : Fin 7, (A.n i j l' : K) * bvec (K := K) l' l =
      if l' = l then (A.n i j l : K) else 0 := by
    intro l'
    by_cases h : l' = l
    · subst h; simp [bvec]
    · simp [bvec, Pi.single_apply, h]
  simp only [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Basis presentation lemma: if `w` is a basis of `K⁷` whose products in `A`
have structure constants equal to `M.n`, then `A` and `M` are isomorphic. -/
theorem isIso_of_basis_table (A M : Alg7Gen K) (w : Fin 7 → V7 K)
    (hw : LinearIndependent K w)
    (hprod : ∀ i j : Fin 7,
      A.mul (w i) (w j) = ∑ l : Fin 7, (M.n i j l : K) • w l) :
    IsIso A M := by
  let e := linearEquivOfVec w hw
  have he_bvec : ∀ i, e (bvec i) = w i := linearEquivOfVec_bvec w hw
  have hinter : ∀ x y : V7 K, e (M.mul x y) = A.mul (e x) (e y) := by
    intro x y
    have hx : e x = ∑ i : Fin 7, x i • w i := linearEquivOfVec_apply_sum w hw x
    have hy : e y = ∑ j : Fin 7, y j • w j := linearEquivOfVec_apply_sum w hw y
    have hleft : e (M.mul x y) =
        ∑ i : Fin 7, ∑ j : Fin 7, (x i * y j) •
          ∑ l : Fin 7, (M.n i j l : K) • w l := by
      rw [mul_eq_sum_bvec_bvec M x y]
      simp only [map_sum, map_smul, mul_bvec_bvec_eq_sum M, map_sum, map_smul, he_bvec]
    have hright : A.mul (e x) (e y) =
        ∑ i : Fin 7, ∑ j : Fin 7, (x i * y j) • A.mul (w i) (w j) := by
      rw [hx, hy]
      exact mul_sum_smul A w x y
    calc e (M.mul x y)
        = ∑ i : Fin 7, ∑ j : Fin 7, (x i * y j) •
            ∑ l : Fin 7, (M.n i j l : K) • w l := hleft
      _ = ∑ i : Fin 7, ∑ j : Fin 7, (x i * y j) • A.mul (w i) (w j) := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [hprod i j]
      _ = A.mul (e x) (e y) := hright.symm
  exact isIso_symm ⟨e, hinter⟩

end ZpdGenNonnil
