import Research.Zpd.MinimalNonunitalFiltration

/-!
# The truncated polynomial model `N_4 = tK[t]/(t^4)`

A concrete three-dimensional nonunital associative `K`-algebra with coordinate
order `t, t², t³`, used as the second counterexample in
`thm:matrix-threshold`.  Building it as a structure (rather than as
`Fin 3 → K` directly) avoids a competing pointwise multiplication instance.
-/

open scoped TensorProduct
open LinearMap BigOperators
open Research.Zpd ZpdPapers

set_option linter.unusedSectionVars false

namespace Zpd.PaperMinimalNonunital

section TruncatedPoly4

variable (K : Type*) [Field K]

/-- The vector space underlying `tK[t]/(t^4)`, with coordinates in
`t, t², t³`. -/
structure N4 where
  coeff : Fin 3 → K

namespace N4

@[ext] lemma ext {x y : N4 K} (h : x.coeff = y.coeff) : x = y := by
  cases x; cases y; congr

/-- Underlying equivalence with `K³`. -/
def equivFun : N4 K ≃ (Fin 3 → K) where
  toFun := N4.coeff
  invFun := fun f => ⟨f⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun f => rfl

instance : AddCommGroup (N4 K) := (equivFun K).addCommGroup

/-- Additive equivalence with `K³`. -/
def addEquiv : N4 K ≃+ (Fin 3 → K) where
  toFun := N4.coeff
  invFun := fun f => ⟨f⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun f => rfl
  map_add' := by intro x y; rfl

instance : Module K (N4 K) := AddEquiv.module K (addEquiv K)

@[simp] lemma coeff_zero : (0 : N4 K).coeff = 0 := rfl
@[simp] lemma coeff_add (x y : N4 K) (i : Fin 3) :
    (x + y).coeff i = x.coeff i + y.coeff i := rfl
@[simp] lemma coeff_smul (c : K) (x : N4 K) (i : Fin 3) :
    (c • x).coeff i = c * x.coeff i := rfl

/-- Multiplication `t·t = t²`, `t·t² = t²·t = t³`, all higher products zero. -/
def mul (x y : N4 K) : N4 K :=
  ⟨![0, x.coeff 0 * y.coeff 0,
      x.coeff 0 * y.coeff 1 + x.coeff 1 * y.coeff 0]⟩

instance : Mul (N4 K) := ⟨mul K⟩

@[simp] lemma coeff_mul_zero (x y : N4 K) : (x * y).coeff 0 = 0 := by
  change (mul K x y).coeff 0 = 0
  simp [mul]

@[simp] lemma coeff_mul_one (x y : N4 K) :
    (x * y).coeff 1 = x.coeff 0 * y.coeff 0 := by
  change (mul K x y).coeff 1 = x.coeff 0 * y.coeff 0
  simp [mul]

@[simp] lemma coeff_mul_two (x y : N4 K) :
    (x * y).coeff 2 = x.coeff 0 * y.coeff 1 + x.coeff 1 * y.coeff 0 := by
  change (mul K x y).coeff 2 = x.coeff 0 * y.coeff 1 + x.coeff 1 * y.coeff 0
  simp [mul]

noncomputable instance : NonUnitalRing (N4 K) where
  mul_assoc := by
    intro x y z
    ext i
    fin_cases i
    · simp [coeff_mul_zero]
    · simp [coeff_mul_one, coeff_mul_zero]
    · simp [coeff_mul_two, coeff_mul_one, coeff_mul_zero]
      ring
  left_distrib := by
    intro x y z
    ext i
    fin_cases i
    · simp [coeff_add, coeff_mul_zero, add_zero]
    · simp [coeff_add, coeff_mul_one]
      ring
    · simp [coeff_add, coeff_mul_two]
      ring
  right_distrib := by
    intro x y z
    ext i
    fin_cases i
    · simp [coeff_add, coeff_mul_zero, add_zero]
    · simp [coeff_add, coeff_mul_one]
      ring
    · simp [coeff_add, coeff_mul_two]
      ring
  zero_mul := by
    intro x
    ext i
    fin_cases i
    · simp [coeff_mul_zero]
    · simp [coeff_mul_one, coeff_zero]
    · simp [coeff_mul_two, coeff_zero]
  mul_zero := by
    intro x
    ext i
    fin_cases i
    · simp [coeff_mul_zero]
    · simp [coeff_mul_one, coeff_zero]
    · simp [coeff_mul_two, coeff_zero]

noncomputable instance : IsScalarTower K (N4 K) (N4 K) where
  smul_assoc := by
    intro c x y
    ext i
    fin_cases i
    · simp [coeff_mul_zero, mul_zero]
    · simp [coeff_mul_one, coeff_smul]
      ring
    · simp [coeff_mul_two, coeff_smul]
      ring

noncomputable instance : SMulCommClass K (N4 K) (N4 K) where
  smul_comm := by
    intro c x y
    ext i
    fin_cases i
    · simp [coeff_mul_zero, mul_zero]
    · simp [coeff_mul_one, coeff_smul]
      ring
    · simp [coeff_mul_two, coeff_smul]
      ring

/-- Linear equivalence `N4 K ≃ₗ K³`. -/
noncomputable def linearEquiv : N4 K ≃ₗ[K] (Fin 3 → K) where
  toFun := N4.coeff
  invFun := fun f => ⟨f⟩
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl
  left_inv := fun x => by cases x; rfl
  right_inv := fun f => rfl

/-- The standard basis of `N4 K`. -/
noncomputable def basis : Module.Basis (Fin 3) K (N4 K) :=
  Module.Basis.ofEquivFun (linearEquiv K)

lemma basis_eq_single (i : Fin 3) :
    basis K i = (equivFun K).symm (Pi.single i (1 : K)) := by
  simp only [basis, Module.Basis.coe_ofEquivFun]
  -- `ofEquivFun` basis vector is the inverse image of `Pi.single i 1`.
  rfl

lemma finrank_eq_three : Module.finrank K (N4 K) = 3 := by
  rw [LinearEquiv.finrank_eq (linearEquiv K), Module.finrank_fin_fun]

end N4

/-- Paper name for the algebra `tK[t]/(t^4)`. -/
abbrev TruncatedPoly4 := N4 K

end TruncatedPoly4

end Zpd.PaperMinimalNonunital

namespace Zpd.PaperMinimalNonunital.N4Proofs

open scoped TensorProduct
open LinearMap BigOperators
open Research.Zpd ZpdPapers

variable {K : Type*} [Field K]

/-- Standard basis vector `t^i` in `N_4`, coordinates `(t,t²,t³)`. -/
def eN (i : Fin 3) : N4 K := ⟨Pi.single i (1 : K)⟩

def coordLinear (i : Fin 3) : N4 K →ₗ[K] K where
  toFun x := x.coeff i
  map_add' x y := rfl
  map_smul' c x := rfl

lemma basis_eq_eN (i : Fin 3) : N4.basis K i = eN (K := K) i := by
  rw [N4.basis_eq_single]
  rfl

@[simp] lemma coordLinear_apply (i : Fin 3) (x : N4 K) :
    coordLinear (K := K) i x = x.coeff i := rfl

@[simp] lemma eN_coeff (i j : Fin 3) :
    (eN (K := K) i).coeff j = if i = j then (1 : K) else 0 := by
  change (Pi.single i (1 : K) : Fin 3 → K) j = if i = j then (1 : K) else 0
  rw [Pi.single_apply]
  by_cases h : i = j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

lemma basis_repr_coeff (x : N4 K) (i : Fin 3) :
    (N4.basis K).repr x i = x.coeff i := by
  rfl

lemma eN_mul_table (i j : Fin 3) :
    eN (K := K) i * eN (K := K) j =
      match i, j with
      | 0, 0 => eN (K := K) 1
      | 0, 1 => eN (K := K) 2
      | 1, 0 => eN (K := K) 2
      | _, _ => 0 := by
  apply N4.ext
  funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [eN, N4.coeff_mul_zero, N4.coeff_mul_one, N4.coeff_mul_two]

lemma eN_mul_eq_zero_of_not (i j : Fin 3)
    (h : ¬ ((i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) :
    eN (K := K) i * eN (K := K) j = 0 := by
  apply N4.ext
  funext k
  fin_cases i <;> fin_cases j
  · exfalso; exact h (by simp)
  · exfalso; exact h (by simp)
  · fin_cases k <;> simp [eN, N4.coeff_mul_zero, N4.coeff_mul_one, N4.coeff_mul_two]
  · exfalso; exact h (by simp)
  · fin_cases k <;> simp [eN, N4.coeff_mul_zero, N4.coeff_mul_one, N4.coeff_mul_two]
  · fin_cases k <;> simp [eN, N4.coeff_mul_zero, N4.coeff_mul_one, N4.coeff_mul_two]
  · fin_cases k <;> simp [eN, N4.coeff_mul_zero, N4.coeff_mul_one, N4.coeff_mul_two]
  · fin_cases k <;> simp [eN, N4.coeff_mul_zero, N4.coeff_mul_one, N4.coeff_mul_two]
  · fin_cases k <;> simp [eN, N4.coeff_mul_zero, N4.coeff_mul_one, N4.coeff_mul_two]

lemma mul_bi_zero_of_not (i j : Fin 3)
    (h : ¬ ((i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) :
    mulBilin (K := K) (A := N4 K) (eN (K := K) i) (eN (K := K) j) = 0 := by
  have hbij := eN_mul_eq_zero_of_not (K := K) i j h
  change eN (K := K) i * eN (K := K) j = 0
  exact hbij

lemma eN_tmul_mem_Z2_of_not (i j : Fin 3)
    (h : ¬ ((i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) :
    eN (K := K) i ⊗ₜ[K] eN (K := K) j ∈
      Z2Algebra (K := K) (A := N4 K) :=
  tmul_mem_Z2 (μ := mulBilin (K := K) (A := N4 K)) (mul_bi_zero_of_not i j h)

/-- Tensor-product basis of `N_4 ⊗ N_4`. -/
noncomputable def n4TensorBasis :
    Module.Basis (Fin 3 × Fin 3) K (N4 K ⊗[K] N4 K) :=
  (N4.basis K).tensorProduct (N4.basis K)

lemma n4TensorBasis_apply (i j : Fin 3) :
    n4TensorBasis (K := K) (i, j) = eN (K := K) i ⊗ₜ[K] eN (K := K) j := by
  simp only [n4TensorBasis, Module.Basis.tensorProduct_apply, basis_eq_eN]

/-- The kernel witness `t ⊗ t² - t² ⊗ t` lies in `R_2(N_4)`. -/
lemma n4_witness_mem_Rn_two :
    (eN (K := K) 0 ⊗ₜ[K] eN (K := K) 1 - eN (K := K) 1 ⊗ₜ[K] eN (K := K) 0) ∈
      Rn (K := K) (A := N4 K) 2 := by
  classical
  let a : Fin 2 → N4 K := ![eN (K := K) 0, eN (K := K) 1]
  let b : Fin 2 → N4 K := ![eN (K := K) 1, -eN (K := K) 0]
  have hmul01 : eN (K := K) 0 * eN (K := K) 1 = eN (K := K) 2 := by
    simpa only using eN_mul_table (K := K) 0 1
  have hmul10 : eN (K := K) 1 * eN (K := K) 0 = eN (K := K) 2 := by
    simpa only using eN_mul_table (K := K) 1 0
  have hprod : (∑ j : Fin 2, a j * b j) = 0 := by
    have hsum : (∑ j : Fin 2, a j * b j) =
        eN (K := K) 0 * eN (K := K) 1 + eN (K := K) 1 * (-eN (K := K) 0) := by
      simp only [Fin.sum_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsum, hmul01]
    have hneg : eN (K := K) 1 * (-eN (K := K) 0) = -eN (K := K) 2 := by
      rw [mul_neg, hmul10]
    rw [hneg]
    exact add_neg_cancel _
  have ht : eN (K := K) 0 ⊗ₜ[K] eN (K := K) 1 - eN (K := K) 1 ⊗ₜ[K] eN (K := K) 0 =
      ∑ j : Fin 2, a j ⊗ₜ[K] b j := by
    have hsum : (∑ j : Fin 2, a j ⊗ₜ[K] b j) =
        eN (K := K) 0 ⊗ₜ[K] eN (K := K) 1 + eN (K := K) 1 ⊗ₜ[K] (-eN (K := K) 0) := by
      simp only [Fin.sum_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsum, TensorProduct.tmul_neg, sub_eq_add_neg]
  rw [ht]
  exact Submodule.subset_span ⟨2, le_rfl, a, b, hprod, rfl⟩

/-- `R_2(tK[t]/(t^4)) = ker m_A`. -/
theorem n4_Rn_two_eq_ker :
    Rn (K := K) (A := N4 K) 2 =
      LinearMap.ker (mulMap (K := K) (A := N4 K)) := by
  classical
  apply le_antisymm (Rn_le_ker (K := K) (A := N4 K) 2)
  intro z hz
  let BT := n4TensorBasis (K := K)
  let c : Fin 3 × Fin 3 → K := fun p => BT.repr z p
  have hzsum : z = ∑ p : Fin 3 × Fin 3,
      c p • (eN (K := K) p.1 ⊗ₜ[K] eN (K := K) p.2) := by
    rw [← Module.Basis.sum_repr BT z]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [n4TensorBasis_apply]
  let S : Finset (Fin 3 × Fin 3) := Finset.univ
  let F : Fin 3 × Fin 3 → N4 K := fun p =>
    c p • (eN (K := K) p.1 * eN (K := K) p.2)
  have hmul' : mulMap (K := K) (A := N4 K) z =
      ∑ p ∈ S, F p := by
    rw [hzsum]
    simp only [map_sum, map_smul, mulMap_tmul, S, F]
  let R : Finset (Fin 3 × Fin 3) :=
    ((S.erase (0, 0)).erase (0, 1)).erase (1, 0)
  have h00 : (0, 0) ∈ S := Finset.mem_univ _
  have h01 : (0, 1) ∈ S.erase (0, 0) := by simp [S]
  have h10 : (1, 0) ∈ (S.erase (0, 0)).erase (0, 1) := by simp [S]
  have hnot_of_rest : ∀ p ∈ R,
      ¬ ((p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 1) ∨
        (p.1 = 1 ∧ p.2 = 0)) := by
    intro p hp
    have hp00 : p ≠ (0, 0) :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1
    have hp01 : p ≠ (0, 1) :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    have hp10 : p ≠ (1, 0) := (Finset.mem_erase.mp hp).1
    rcases p with ⟨i, j⟩
    intro h
    rcases h with h | h | h
    · apply hp00; exact Prod.ext h.1 h.2
    · apply hp01; exact Prod.ext h.1 h.2
    · apply hp10; exact Prod.ext h.1 h.2
  have hrestF : (∑ p ∈ R, F p) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro p hp
    simp only [F, eN_mul_eq_zero_of_not p.1 p.2 (hnot_of_rest p hp), smul_zero]
  have hsplitF : (∑ p ∈ S, F p) =
      F (0, 0) + (F (0, 1) + (F (1, 0) + ∑ p ∈ R, F p)) := by
    rw [← Finset.add_sum_erase S F h00]
    rw [← Finset.add_sum_erase (S.erase (0, 0)) F h01]
    rw [← Finset.add_sum_erase ((S.erase (0, 0)).erase (0, 1)) F h10]
  have hF00 : F (0, 0) = c (0, 0) • eN (K := K) 1 := by
    simp only [F]
    rw [show eN (K := K) 0 * eN (K := K) 0 = eN (K := K) 1 from by
      simpa only using eN_mul_table (K := K) 0 0]
  have hF01 : F (0, 1) = c (0, 1) • eN (K := K) 2 := by
    simp only [F]
    rw [show eN (K := K) 0 * eN (K := K) 1 = eN (K := K) 2 from by
      simpa only using eN_mul_table (K := K) 0 1]
  have hF10 : F (1, 0) = c (1, 0) • eN (K := K) 2 := by
    simp only [F]
    rw [show eN (K := K) 1 * eN (K := K) 0 = eN (K := K) 2 from by
      simpa only using eN_mul_table (K := K) 1 0]
  have hmul : mulMap (K := K) (A := N4 K) z =
      c (0, 0) • eN (K := K) 1 + (c (0, 1) + c (1, 0)) • eN (K := K) 2 := by
    rw [hmul', hsplitF, hrestF, add_zero, hF00, hF01, hF10]
    rw [← add_smul]
  have hzker : mulMap (K := K) (A := N4 K) z = 0 := hz
  have hcoord1 : c (0, 0) = 0 := by
    have h := congrArg (coordLinear (K := K) 1) (hmul.symm.trans hzker)
    simp only [coordLinear_apply, eN_coeff] at h
    simpa using h
  have hcoord2 : c (0, 1) + c (1, 0) = 0 := by
    have h := congrArg (coordLinear (K := K) 2) (hmul.symm.trans hzker)
    simp only [coordLinear_apply, eN_coeff] at h
    simpa using h
  have hc10 : c (1, 0) = - c (0, 1) :=
    eq_neg_of_add_eq_zero_right hcoord2
  let T : Fin 3 × Fin 3 → N4 K ⊗[K] N4 K := fun p =>
    c p • (eN (K := K) p.1 ⊗ₜ[K] eN (K := K) p.2)
  have hzT : z = ∑ p ∈ S, T p := by
    simpa only [S, T] using hzsum
  let Rz : Submodule K (N4 K ⊗[K] N4 K) :=
    Z2Algebra (K := K) (A := N4 K)
  have hrestT : (∑ p ∈ R, T p) ∈ Rz := by
    apply Submodule.sum_mem
    intro p hp
    exact Rz.smul_mem _ (eN_tmul_mem_Z2_of_not p.1 p.2 (hnot_of_rest p hp))
  let w := eN (K := K) 0 ⊗ₜ[K] eN (K := K) 1 - eN (K := K) 1 ⊗ₜ[K] eN (K := K) 0
  have hT00 : T (0, 0) = 0 := by
    simp only [T, hcoord1, zero_smul]
  have hTpair : T (0, 1) + T (1, 0) = c (0, 1) • w := by
    have h1 : T (0, 1) = c (0, 1) • (eN (K := K) 0 ⊗ₜ[K] eN (K := K) 1) := rfl
    have h2 : T (1, 0) = c (1, 0) • (eN (K := K) 1 ⊗ₜ[K] eN (K := K) 0) := rfl
    rw [h1, h2, hc10, neg_smul]
    change c (0, 1) • (eN (K := K) 0 ⊗ₜ[K] eN (K := K) 1) +
      -(c (0, 1) • (eN (K := K) 1 ⊗ₜ[K] eN (K := K) 0)) =
      c (0, 1) • (eN (K := K) 0 ⊗ₜ[K] eN (K := K) 1 -
        eN (K := K) 1 ⊗ₜ[K] eN (K := K) 0)
    rw [smul_sub, sub_eq_add_neg]
  have hzdecomp : z = c (0, 1) • w +
      (T (0, 0) + ∑ p ∈ R, T p) := by
    rw [hzT]
    have hsplit : (∑ p ∈ S, T p) =
        T (0, 0) + (T (0, 1) + (T (1, 0) + ∑ p ∈ R, T p)) := by
      rw [← Finset.add_sum_erase S T h00]
      rw [← Finset.add_sum_erase (S.erase (0, 0)) T h01]
      rw [← Finset.add_sum_erase ((S.erase (0, 0)).erase (0, 1)) T h10]
    rw [hsplit, hT00, zero_add]
    rw [← hTpair]
    simp only [zero_add]
    abel
  have hwmem : w ∈ Rn (K := K) (A := N4 K) 2 := n4_witness_mem_Rn_two
  have hZle : Rz ≤ Rn (K := K) (A := N4 K) 2 := by
    change Z2Algebra (K := K) (A := N4 K) ≤ _
    rw [Z2Algebra_eq_Rn_one]
    exact Rn_mono (by norm_num)
  rw [hzdecomp]
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ hwmem
  · rw [hT00, zero_add]
    exact hZle hrestT

lemma coeff_prod_zero (x y : N4 K) (hxy : x * y = 0) :
    x.coeff 0 * y.coeff 1 = 0 := by
  have h1 : x.coeff 0 * y.coeff 0 = 0 := by
    have h := congrArg N4.coeff hxy
    have h0 := congrFun h (1 : Fin 3)
    simpa using h0
  have h2 : x.coeff 0 * y.coeff 1 + x.coeff 1 * y.coeff 0 = 0 := by
    have h := congrArg N4.coeff hxy
    have h0 := congrFun h (2 : Fin 3)
    simpa using h0
  by_cases hx : x.coeff 0 = 0
  · rw [hx, zero_mul]
  · have hy0 : y.coeff 0 = 0 := (mul_eq_zero.mp h1).resolve_left hx
    rw [hy0, mul_zero, add_zero] at h2
    exact h2

/-- `R_1(N_4) ≠ ker m_A`, witnessed by `t ⊗ t² - t² ⊗ t`. -/
theorem n4_Rn_one_ne_ker :
    Rn (K := K) (A := N4 K) 1 ≠
      LinearMap.ker (mulMap (K := K) (A := N4 K)) := by
  intro h
  classical
  let BT := n4TensorBasis (K := K)
  let w := eN (K := K) 0 ⊗ₜ[K] eN (K := K) 1 - eN (K := K) 1 ⊗ₜ[K] eN (K := K) 0
  have hwker : w ∈ LinearMap.ker (mulMap (K := K) (A := N4 K)) := by
    rw [LinearMap.mem_ker]
    simp only [w, map_sub, mulMap_tmul]
    rw [show eN (K := K) 0 * eN (K := K) 1 = eN (K := K) 2 from by
      simpa only using eN_mul_table (K := K) 0 1]
    rw [show eN (K := K) 1 * eN (K := K) 0 = eN (K := K) 2 from by
      simpa only using eN_mul_table (K := K) 1 0]
    exact sub_self _
  let f : N4 K ⊗[K] N4 K →ₗ[K] K := BT.coord (0, 1)
  have hf_tmul : ∀ x y : N4 K, f (x ⊗ₜ[K] y) = x.coeff 0 * y.coeff 1 := by
    intro x y
    rw [Module.Basis.coord_apply]
    change (BT.repr (x ⊗ₜ[K] y)) (0, 1) = x.coeff 0 * y.coeff 1
    change (((N4.basis K).tensorProduct (N4.basis K)).repr (x ⊗ₜ[K] y)) (0, 1) =
      x.coeff 0 * y.coeff 1
    rw [Module.Basis.tensorProduct_repr_tmul_apply]
    simp only [basis_repr_coeff, smul_eq_mul]
    ring
  have hfZ : ∀ z ∈ Z2Algebra (K := K) (A := N4 K), f z = 0 := by
    rw [Z2Algebra_eq_span]
    have hle : Submodule.span K {t : N4 K ⊗[K] N4 K |
        ∃ x y : N4 K, x * y = 0 ∧ t = x ⊗ₜ[K] y} ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro t ⟨x, y, hxy, rfl⟩
      change f (x ⊗ₜ[K] y) = 0
      rw [hf_tmul]
      exact coeff_prod_zero x y hxy
    intro z hz
    exact LinearMap.mem_ker.mp (hle hz)
  have hwZ2 : w ∈ Z2Algebra (K := K) (A := N4 K) := by
    have hR1 : Rn (K := K) (A := N4 K) 1 =
        Z2Algebra (K := K) (A := N4 K) :=
      (Z2Algebra_eq_Rn_one (K := K) (A := N4 K)).symm
    rw [← hR1, h]
    exact hwker
  have hf0 : f w = 0 := hfZ w hwZ2
  have hf1 : f w = 1 := by
    simp only [f, w, map_sub, hf_tmul, eN_coeff]
    -- explicit-proof-exempt: numeric Fin 4 coefficient check
    norm_num
  rw [hf1] at hf0
  exact one_ne_zero hf0

/-- `n_0(tK[t]/(t^4)) = 2`. -/
theorem n4_n0_eq_two :
    n0 (K := K) (A := N4 K) = 2 := by
  classical
  have h2eq : Rn (K := K) (A := N4 K) 2 =
      LinearMap.ker (tensorMul (mulBilin (K := K) (A := N4 K))) := by
    rw [tensorMul_mulBilin_eq_mulMap]
    exact n4_Rn_two_eq_ker
  have hex : ∃ N : ℕ, 1 ≤ N ∧
      Rn (K := K) (A := N4 K) N =
        LinearMap.ker (tensorMul (mulBilin (K := K) (A := N4 K))) :=
    ⟨2, by norm_num, h2eq⟩
  have hspec := n0_spec (K := K) (A := N4 K) hex
  have hle : n0 (K := K) (A := N4 K) ≤ 2 :=
    n0_le (K := K) (A := N4 K) (by norm_num) h2eq
  apply le_antisymm hle
  by_contra hnot
  have hn0le : n0 (K := K) (A := N4 K) ≤ 1 := by
    have hlt : n0 (K := K) (A := N4 K) < 2 := Nat.lt_of_not_ge hnot
    exact Nat.lt_succ_iff.mp (by simpa only [Nat.succ_eq_add_one] using hlt)
  have hn0eq : n0 (K := K) (A := N4 K) = 1 :=
    Nat.le_antisymm hn0le hspec.1
  have hR1 : Rn (K := K) (A := N4 K) 1 =
      LinearMap.ker (mulMap (K := K) (A := N4 K)) := by
    have h := hspec.2
    rw [hn0eq] at h
    rwa [tensorMul_mulBilin_eq_mulMap] at h
  exact n4_Rn_one_ne_ker hR1

end Zpd.PaperMinimalNonunital.N4Proofs

namespace Zpd.PaperMinimalNonunital.N4Proofs

open Research.Zpd ZpdPapers

variable {K : Type*} [Field K]

/-- `N_4 = tK[t]/(t^4)` is not zero product determined. -/
theorem n4_not_isZPD :
    ¬ IsZPDAlgebra (K := K) (A := N4 K) := by
  intro hz
  have hker : LinearMap.ker (mulMap (K := K) (A := N4 K)) =
      Z2Algebra (K := K) (A := N4 K) := by
    have h := (isZPD_iff_ker_eq (mulBilin (K := K) (A := N4 K))).mp hz
    change LinearMap.ker (tensorMul (mulBilin (K := K) (A := N4 K))) =
      Z2Algebra (K := K) (A := N4 K) at h
    simpa only [tensorMul_mulBilin_eq_mulMap] using h
  exact n4_Rn_one_ne_ker (K := K)
    ((Z2Algebra_eq_Rn_one (K := K) (A := N4 K)).symm.trans hker.symm)

end Zpd.PaperMinimalNonunital.N4Proofs
