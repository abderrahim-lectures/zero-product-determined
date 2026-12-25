import Research.Zpd.Dim7Nilpotent
import Research.Zpd.Dim7Table

/-!
# Bridge from nilpotent dim-7 algebras to trilinear models

This module transports a nilpotent algebra in `Alg7 K` to the model space
`N7 K`: `n7Equiv` identifies the underlying vector space, `IsNilModel` records
the multiplication compatibility with a trilinear form `T`, and the contraction
lemmas compute the left and right annihilators of the model.
-/


set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open scoped BigOperators
open Zpd.Dim7
open ZpdDim7Nil

namespace ZpdNilBridge

variable {K : Type*} [Field K]

/-- The degree-one, degree-two and top coordinates, in the same order as the
five explicit nilpotent `Alg7` tables. -/
def toV7 (x : N7 K) : V7 K :=
  ![x.1 0, x.1 1, x.2.1 (0, 0), x.2.1 (0, 1),
    x.2.1 (1, 0), x.2.1 (1, 1), x.2.2]

/-- Inverse of `toV7`. -/
def ofV7 (x : V7 K) : N7 K :=
  (![x 0, x 1], ((fun p => ![![x 2, x 3], ![x 4, x 5]] p.1 p.2), x 6))

/-- Coordinate equivalence between the trilinear model and `K^7`. -/
def n7Equiv : N7 K ≃ₗ[K] V7 K where
  toFun := toV7
  invFun := ofV7
  left_inv x := by
    rcases x with ⟨u, B, s⟩
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · apply Prod.ext
      · funext p
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> rfl
      · rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl
  map_add' x y := by
    funext i
    fin_cases i <;> rfl
  map_smul' c x := by
    funext i
    fin_cases i <;> rfl

@[simp] lemma n7Equiv_apply (x : N7 K) : n7Equiv x = toV7 x := rfl
@[simp] lemma n7Equiv_symm_apply (x : V7 K) : n7Equiv.symm x = ofV7 x := rfl

/-- `A` is presented by the associative multiplication attached to `T` in some
linear coordinate system. -/
def IsNilModel (A : Alg7 K)
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) : Prop :=
  ∃ e : V7 K ≃ₗ[K] N7 K,
    ∀ x y : V7 K, e (A.mul x y) = nilMul T (e x) (e y)

/-- A trilinear presentation together with coordinate compatibility gives an
isomorphism of `Alg7` algebras. -/
lemma isIso_of_isNilModel {A B : Alg7 K}
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (hA : IsNilModel A T)
    (hB : ∀ x y : N7 K,
      n7Equiv (nilMul T x y) = B.mul (n7Equiv x) (n7Equiv y)) :
    IsIso A B := by
  obtain ⟨e, he⟩ := hA
  refine ⟨e.trans n7Equiv, ?_⟩
  intro x y
  change n7Equiv (e (A.mul x y)) = B.mul (n7Equiv (e x)) (n7Equiv (e y))
  rw [he]
  exact hB (e x) (e y)


/-- The standard basis transported to the trilinear coordinates. -/
noncomputable def n7Basis : Module.Basis (Fin 7) K (N7 K) :=
  (Pi.basisFun K (Fin 7)).map n7Equiv.symm

lemma n7Basis_apply (i : Fin 7) :
    n7Basis (K := K) i = n7Equiv.symm (bvec i) := by
  simp only [n7Basis, Module.Basis.map_apply, Pi.basisFun_apply, bvec]

lemma n7Equiv_n7Basis (i : Fin 7) :
    n7Equiv (n7Basis (K := K) i) = bvec i := by
  rw [n7Basis_apply]
  exact n7Equiv.apply_symm_apply (bvec i)


lemma contractLeft_smul_left
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (c : K) (u : V2 K) (B : B2 K) :
    ZpdDim7Nil.contractLeft T (c • u) B = c • ZpdDim7Nil.contractLeft T u B := by
  simp only [ZpdDim7Nil.contractLeft, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

lemma contractLeft_smul_right
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (c : K) (u : V2 K) (B : B2 K) :
    ZpdDim7Nil.contractLeft T u (c • B) = c • ZpdDim7Nil.contractLeft T u B := by
  simp only [ZpdDim7Nil.contractLeft, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

lemma contractRight_smul_left
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (c : K) (B : B2 K) (v : V2 K) :
    ZpdDim7Nil.contractRight T (c • B) v = c • ZpdDim7Nil.contractRight T B v := by
  simp only [ZpdDim7Nil.contractRight, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

lemma contractRight_smul_right
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (c : K) (B : B2 K) (v : V2 K) :
    ZpdDim7Nil.contractRight T B (c • v) = c • ZpdDim7Nil.contractRight T B v := by
  simp only [ZpdDim7Nil.contractRight, map_smul, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

/-- Multiplication in the trilinear model, bundled as a bilinear map. -/
noncomputable def nilMulBilin (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) :
    N7 K →ₗ[K] N7 K →ₗ[K] N7 K :=
  LinearMap.mk₂ K (nilMul T)
    (by
      intro x x' y
      ext p <;>
        simp only [nilMul, outer, ZpdDim7Nil.contractLeft,
          ZpdDim7Nil.contractRight, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          Prod.add_def, zero_add, map_add, LinearMap.add_apply, add_mul, mul_add,
          Finset.sum_add_distrib]
        <;> ring)
    (by
      intro c x y
      ext p <;>
        simp only [nilMul, outer, contractLeft_smul_left, contractRight_smul_left,
          Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Prod.smul_def, smul_eq_mul, Pi.zero_apply, mul_zero,
          mul_add]
        <;> try ring)
    (by
      intro x y y'
      ext p <;>
        simp only [nilMul, outer, ZpdDim7Nil.contractLeft,
          ZpdDim7Nil.contractRight, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          Prod.add_def, zero_add, map_add, LinearMap.add_apply, add_mul, mul_add,
          Finset.sum_add_distrib]
        <;> ring)
    (by
      intro c x y
      ext p <;>
        simp only [nilMul, outer, contractLeft_smul_right, contractRight_smul_right,
          Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Prod.smul_def, smul_eq_mul, Pi.zero_apply, mul_zero,
          mul_add]
        <;> try ring)

@[simp] lemma nilMulBilin_apply
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (x y : N7 K) :
    nilMulBilin T x y = nilMul T x y := rfl

/-- To prove compatibility with a table algebra it suffices to check standard
basis pairs, since both sides are bilinear. -/
lemma n7Equiv_nilMul_of_basis {B : Alg7 K}
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (h : ∀ r c : Fin 7,
      n7Equiv (nilMul T (n7Basis r) (n7Basis c)) = B.mul (bvec r) (bvec c))
    (x y : N7 K) :
    n7Equiv (nilMul T x y) = B.mul (n7Equiv x) (n7Equiv y) := by
  let L := (nilMulBilin T).compr₂ n7Equiv.toLinearMap
  let R := B.mulBilin.compl₁₂ n7Equiv.toLinearMap n7Equiv.toLinearMap
  have hLR : L = R := by
    apply n7Basis.ext
    intro r
    apply n7Basis.ext
    intro c
    change n7Equiv (nilMul T (n7Basis r) (n7Basis c)) =
      B.mul (n7Equiv (n7Basis r)) (n7Equiv (n7Basis c))
    rw [n7Equiv_n7Basis, n7Equiv_n7Basis]
    exact h r c
  change L x y = R x y
  rw [hLR]

/-- Coordinate calculation for the all-equal pure tensor. -/
lemma n7Equiv_nilMul_formAll (x y : N7 K) :
    n7Equiv (nilMul (formAll (K := K)) x y) =
      (Nall (K := K)).mul (n7Equiv x) (n7Equiv y) := by
  apply n7Equiv_nilMul_of_basis
  intro r c
  funext l
  rw [mul_bvec_bvec_apply]
  fin_cases r <;> fin_cases c <;> fin_cases l <;>
    simp only [n7Equiv_apply, toV7, nilMul, outer, ZpdDim7Nil.contractLeft,
      ZpdDim7Nil.contractRight, formAll, pure3_apply, e0c, e1c, LinearMap.proj_apply, LinearMap.add_apply,
      stdV, v0, v1, Fintype.sum_prod_type, Fin.sum_univ_succ, n7Basis_apply,
      n7Equiv_symm_apply, ofV7, bvec, Nall, Alg7.ofTable, nNall,
      Nat.cast_zero, Nat.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Pi.single_apply, mul_zero, mul_one, zero_mul, one_mul,
      add_zero, zero_add, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceMod, Fin.reduceDiv,
      Fin.reduceEq, Fin.reduceLT, Fin.reduceLE, Fin.reduceSucc, Pi.zero_apply,
      ite_true, ite_false]
    <;> ring

/-- Coordinate calculation for the `MN` pure tensor. -/
lemma n7Equiv_nilMul_formMN (x y : N7 K) :
    n7Equiv (nilMul (formMN (K := K)) x y) =
      (Nmn (K := K)).mul (n7Equiv x) (n7Equiv y) := by
  apply n7Equiv_nilMul_of_basis
  intro r c
  funext l
  rw [mul_bvec_bvec_apply]
  fin_cases r <;> fin_cases c <;> fin_cases l <;>
    simp only [n7Equiv_apply, toV7, nilMul, outer, ZpdDim7Nil.contractLeft,
      ZpdDim7Nil.contractRight, formMN, pure3_apply, e0c, e1c, LinearMap.proj_apply, LinearMap.add_apply,
      stdV, v0, v1, Fintype.sum_prod_type, Fin.sum_univ_succ, n7Basis_apply,
      n7Equiv_symm_apply, ofV7, bvec, Nmn, Alg7.ofTable, nNmn,
      Nat.cast_zero, Nat.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Pi.single_apply, mul_zero, mul_one, zero_mul, one_mul,
      add_zero, zero_add, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceMod, Fin.reduceDiv,
      Fin.reduceEq, Fin.reduceLT, Fin.reduceLE, Fin.reduceSucc, Pi.zero_apply,
      ite_true, ite_false]
    <;> ring

/-- Coordinate calculation for the `ML` pure tensor. -/
lemma n7Equiv_nilMul_formML (x y : N7 K) :
    n7Equiv (nilMul (formML (K := K)) x y) =
      (Nml (K := K)).mul (n7Equiv x) (n7Equiv y) := by
  apply n7Equiv_nilMul_of_basis
  intro r c
  funext l
  rw [mul_bvec_bvec_apply]
  fin_cases r <;> fin_cases c <;> fin_cases l <;>
    simp only [n7Equiv_apply, toV7, nilMul, outer, ZpdDim7Nil.contractLeft,
      ZpdDim7Nil.contractRight, formML, pure3_apply, e0c, e1c, LinearMap.proj_apply, LinearMap.add_apply,
      stdV, v0, v1, Fintype.sum_prod_type, Fin.sum_univ_succ, n7Basis_apply,
      n7Equiv_symm_apply, ofV7, bvec, Nml, Alg7.ofTable, nNml,
      Nat.cast_zero, Nat.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Pi.single_apply, mul_zero, mul_one, zero_mul, one_mul,
      add_zero, zero_add, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceMod, Fin.reduceDiv,
      Fin.reduceEq, Fin.reduceLT, Fin.reduceLE, Fin.reduceSucc, Pi.zero_apply,
      ite_true, ite_false]
    <;> ring

/-- Coordinate calculation for the `NL` pure tensor. -/
lemma n7Equiv_nilMul_formNL (x y : N7 K) :
    n7Equiv (nilMul (formNL (K := K)) x y) =
      (Nnl (K := K)).mul (n7Equiv x) (n7Equiv y) := by
  apply n7Equiv_nilMul_of_basis
  intro r c
  funext l
  rw [mul_bvec_bvec_apply]
  fin_cases r <;> fin_cases c <;> fin_cases l <;>
    simp only [n7Equiv_apply, toV7, nilMul, outer, ZpdDim7Nil.contractLeft,
      ZpdDim7Nil.contractRight, formNL, pure3_apply, e0c, e1c, LinearMap.proj_apply, LinearMap.add_apply,
      stdV, v0, v1, Fintype.sum_prod_type, Fin.sum_univ_succ, n7Basis_apply,
      n7Equiv_symm_apply, ofV7, bvec, Nnl, Alg7.ofTable, nNnl,
      Nat.cast_zero, Nat.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Pi.single_apply, mul_zero, mul_one, zero_mul, one_mul,
      add_zero, zero_add, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceMod, Fin.reduceDiv,
      Fin.reduceEq, Fin.reduceLT, Fin.reduceLE, Fin.reduceSucc, Pi.zero_apply,
      ite_true, ite_false]
    <;> ring

/-- Coordinate calculation for the all-distinct pure tensor. -/
lemma n7Equiv_nilMul_formDist (x y : N7 K) :
    n7Equiv (nilMul (formDist (K := K)) x y) =
      (Ndist (K := K)).mul (n7Equiv x) (n7Equiv y) := by
  apply n7Equiv_nilMul_of_basis
  intro r c
  funext l
  rw [mul_bvec_bvec_apply]
  fin_cases r <;> fin_cases c <;> fin_cases l <;>
    simp only [n7Equiv_apply, toV7, nilMul, outer, ZpdDim7Nil.contractLeft,
      ZpdDim7Nil.contractRight, formDist, pure3_apply, e0c, e1c, LinearMap.proj_apply, LinearMap.add_apply,
      stdV, v0, v1, Fintype.sum_prod_type, Fin.sum_univ_succ, n7Basis_apply,
      n7Equiv_symm_apply, ofV7, bvec, Ndist, Alg7.ofTable, nNdist,
      Nat.cast_zero, Nat.cast_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Pi.single_apply, mul_zero, mul_one, zero_mul, one_mul,
      add_zero, zero_add, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceMod, Fin.reduceDiv,
      Fin.reduceEq, Fin.reduceLT, Fin.reduceLE, Fin.reduceSucc, Pi.zero_apply,
      ite_true, ite_false]
    <;> ring

/-- The five explicit algebras are the coordinate versions of their canonical
trilinear forms. -/
theorem isIso_of_isNilModel_formAll {A : Alg7 K}
    (h : IsNilModel A (formAll (K := K))) : IsIso A (Nall (K := K)) :=
  isIso_of_isNilModel formAll h n7Equiv_nilMul_formAll

 theorem isIso_of_isNilModel_formMN {A : Alg7 K}
    (h : IsNilModel A (formMN (K := K))) : IsIso A (Nmn (K := K)) :=
  isIso_of_isNilModel formMN h n7Equiv_nilMul_formMN

 theorem isIso_of_isNilModel_formML {A : Alg7 K}
    (h : IsNilModel A (formML (K := K))) : IsIso A (Nml (K := K)) :=
  isIso_of_isNilModel formML h n7Equiv_nilMul_formML

 theorem isIso_of_isNilModel_formNL {A : Alg7 K}
    (h : IsNilModel A (formNL (K := K))) : IsIso A (Nnl (K := K)) :=
  isIso_of_isNilModel formNL h n7Equiv_nilMul_formNL

 theorem isIso_of_isNilModel_formDist {A : Alg7 K}
    (h : IsNilModel A (formDist (K := K))) : IsIso A (Ndist (K := K)) :=
  isIso_of_isNilModel formDist h n7Equiv_nilMul_formDist

end ZpdNilBridge
