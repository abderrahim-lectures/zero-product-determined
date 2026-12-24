import Research.Zpd.Foundation
import Mathlib.RingTheory.AdjoinRoot

open Research.Zpd

open Polynomial
open scoped TensorProduct

noncomputable section

set_option linter.unusedSectionVars false

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F]

/-! ## The truncated polynomial ring `R_k = F[t]/(t^k)` -/

/-- The truncated polynomial ring `F[t]/(t^k)` as `AdjoinRoot (X^k)`. -/
abbrev Rk (F : Type*) [Field F] (k : ℕ) : Type _ := AdjoinRoot (X ^ k : F[X])

/-- The image of `t` in `R_k`. -/
def t (k : ℕ) : Rk F k := AdjoinRoot.root (X ^ k : F[X])

/-- `t^m = 0` once `m ≥ k`. -/
lemma t_pow_eq_zero (k m : ℕ) (hm : k ≤ m) : t (F := F) k ^ m = 0 := by
  have hroot : t (F := F) k = AdjoinRoot.mk (X ^ k : F[X]) X := by
    rw [t, AdjoinRoot.mk_X]
  rw [hroot, ← map_pow, AdjoinRoot.mk_eq_zero]
  exact ⟨X ^ (m - k), by rw [← pow_add, Nat.add_sub_of_le hm]⟩

/-- The power basis `1, t, ..., t^(k-1)` of `R_k`. -/
def basis (k : ℕ) : Module.Basis (Fin k) F (Rk F k) :=
  have h : (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := F) k)).dim = k :=
    Polynomial.natDegree_X_pow k
  (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := F) k)).basis.reindex (finCongr h)

lemma basis_apply (k : ℕ) (i : Fin k) : basis (F := F) k i = t (F := F) k ^ (i : ℕ) := by
  rw [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- Coefficient extraction at degree `p < k`. -/
def coeff (k : ℕ) (p : Fin k) : Rk F k →ₗ[F] F :=
  (basis (F := F) k).coord p

lemma coeff_basis (k : ℕ) (p q : Fin k) :
    coeff (F := F) k p (basis (F := F) k q) = if p = q then 1 else 0 := by
  rw [coeff, Module.Basis.coord_apply]
  rw [Module.Basis.repr_self]
  by_cases h : p = q
  · subst h
    simp only [↓reduceIte, Finsupp.single_eq_same]
  · simp only [h, ↓reduceIte]
    exact Finsupp.single_eq_of_ne h

lemma coeff_t_pow (k : ℕ) (p : Fin k) :
    coeff (F := F) k p (t (F := F) k ^ (p : ℕ)) = 1 := by
  rw [← basis_apply (F := F) k p, coeff_basis]
  simp only [↓reduceIte]

lemma coeff_t_pow_ne (k : ℕ) (p q : Fin k) (h : p ≠ q) :
    coeff (F := F) k p (t (F := F) k ^ (q : ℕ)) = 0 := by
  rw [← basis_apply (F := F) k q, coeff_basis]
  simp only [h, ↓reduceIte]

/-- Coefficients separate the elements of `R_k`. -/
lemma coeff_eq_zero_iff (k : ℕ) (z : Rk F k) :
    z = 0 ↔ ∀ p : Fin k, coeff (F := F) k p z = 0 := by
  constructor
  · intro h p
    simp only [h, map_zero]
  · intro h
    have hz : (basis (F := F) k).repr z = 0 := by
      ext p
      simpa only [Finsupp.coe_zero, Pi.zero_apply, coeff, Module.Basis.coord_apply] using h p
    exact (basis (F := F) k).repr.injective (by simpa only [map_zero] using hz)

/-- Expansion of an element of `R_k` in the power basis, written with `t^p`. -/
lemma sum_coeff_t (k : ℕ) (z : Rk F k) :
    ∑ i : Fin k, coeff (F := F) k i z • t (F := F) k ^ (i : ℕ) = z := by
  calc ∑ i : Fin k, coeff (F := F) k i z • t (F := F) k ^ (i : ℕ)
      = ∑ i : Fin k, coeff (F := F) k i z • basis (F := F) k i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [basis_apply]
    _ = z := by
        simpa only [coeff, Module.Basis.coord_apply] using
          (basis (F := F) k).sum_repr z

/-- Coefficient of `t^p` in a product of two truncated polynomials. -/
lemma coeff_mul (k : ℕ) (p : Fin k) (z w : Rk F k) :
    coeff (F := F) k p (z * w) =
      ∑ i : Fin k, ∑ j : Fin k,
        if (i : ℕ) + (j : ℕ) = (p : ℕ) then coeff k i z * coeff k j w else 0 := by
  have hsmul : ∀ (a b : Fin k → F) (x y : Fin k → Rk F k),
      (∑ i : Fin k, a i • x i) * (∑ j : Fin k, b j • y j) =
        ∑ i : Fin k, ∑ j : Fin k, (a i * b j) • (x i * y j) := by
    intro a b x y
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hmono : ∀ p i j : Fin k,
      coeff (F := F) k p (t (F := F) k ^ (i : ℕ) * t (F := F) k ^ (j : ℕ)) =
        if (i : ℕ) + (j : ℕ) = (p : ℕ) then 1 else 0 := by
    intro p i j
    rw [← pow_add]
    by_cases h : (i : ℕ) + (j : ℕ) = (p : ℕ)
    · simp only [h, ↓reduceIte]
      exact coeff_t_pow k p
    · simp only [h, ↓reduceIte]
      by_cases hk : (i : ℕ) + (j : ℕ) < k
      · let q : Fin k := ⟨(i : ℕ) + (j : ℕ), hk⟩
        have hqpow : t (F := F) k ^ ((i : ℕ) + (j : ℕ)) = t (F := F) k ^ (q : ℕ) := by
          rw [show q.val = (i:ℕ)+(j:ℕ) from rfl]
        rw [hqpow, ← basis_apply (F := F) k q, coeff_basis]
        have hpq : p ≠ q := by
          intro hpq
          apply h
          have := congrArg Fin.val hpq
          simpa [q] using this.symm
        simp only [hpq, ↓reduceIte]
      · have hk' : k ≤ (i : ℕ) + (j : ℕ) := Nat.le_of_not_lt hk
        rw [t_pow_eq_zero (F := F) k _ hk', map_zero]
  conv_lhs =>
    rw [← sum_coeff_t (F := F) k z, ← sum_coeff_t (F := F) k w]
  rw [hsmul]
  simp only [map_sum, map_smul, smul_eq_mul, hmono]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (i : ℕ) + (j : ℕ) = (p : ℕ)
  · simp only [h, ↓reduceIte]
    rw [mul_one]
  · simp only [h, ↓reduceIte]
    rw [mul_zero]

/-- Coefficient of a product when the left factor is a power of `t`, in degree `< m`. -/
lemma coeff_t_pow_mul_eq_zero (k : ℕ) {m r : ℕ} (hr : r < m) (hrk : r < k)
    (z : Rk F k) : coeff (F := F) k ⟨r, hrk⟩ (t (F := F) k ^ m * z) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hsum : (i : ℕ) + (j : ℕ) = r
  · rw [if_pos hsum]
    have htm : coeff (F := F) k i (t (F := F) k ^ m) = 0 := by
      by_cases hmk : m < k
      · let q : Fin k := ⟨m, hmk⟩
        have hqpow : t (F := F) k ^ m = t (F := F) k ^ (q : ℕ) := by
          rw [show q.val = m from rfl]
        rw [hqpow, ← basis_apply (F := F) k q, coeff_basis]
        have hneq : i ≠ q := by
          intro hiq
          have hiv : (i : ℕ) = m := by
            have := congrArg Fin.val hiq
            simpa [q] using this
          have hlt : (i : ℕ) + (j : ℕ) < m := by rw [hsum]; exact hr
          rw [hiv] at hlt
          exact Nat.lt_irrefl m (lt_of_le_of_lt (Nat.le_add_right m (j : ℕ)) hlt)
        simp only [hneq, ↓reduceIte]
      · have hge : k ≤ m := Nat.le_of_not_lt hmk
        rw [t_pow_eq_zero (F := F) k m hge, map_zero]
    rw [htm, zero_mul]
  · rw [if_neg hsum]

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

/-- The space `V = R_k^n` of row vectors. -/
abbrev V (F : Type*) [Field F] (k n : ℕ) : Type _ := Fin n → Rk F k

/-- The standard basis vector `t^p e_i` of `V`. -/
def std (i : Fin n) (p : Fin k) : V F k n :=
  Pi.single i (t (F := F) k ^ (p : ℕ))

/-- Coordinate functional `x ↦ [t^p] x_i` on `V`. -/
def coord (i : Fin n) (p : Fin k) : V F k n →ₗ[F] F :=
  (coeff (F := F) k p).comp (LinearMap.proj i)

@[simp]
lemma coord_apply (i : Fin n) (p : Fin k) (x : V F k n) :
    coord k n i p x = coeff (F := F) k p (x i) := rfl

/-- Expansion of `x ∈ V` in the standard basis `t^p e_i`. -/
lemma std_expand (x : V F k n) :
    ∑ i : Fin n, ∑ p : Fin k, coord k n i p x • std k n i p = x := by
  ext l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coord_apply]
  rw [Finset.sum_eq_single l]
  · simp only [std, Pi.single_eq_same]
    have h := sum_coeff_t (F := F) k (x l)
    simpa only [smul_eq_mul] using h
  · intro i _ hne
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [std, Pi.single_apply, if_neg (Ne.symm hne), smul_zero]
  · intro h
    exact (h (Finset.mem_univ l)).elim

/-- The elementary bilinear form `(x,y) ↦ x_{i,p} y_{j,q}`. -/
def mono (i : Fin n) (p : Fin k) (j : Fin n) (q : Fin k) :
    V F k n →ₗ[F] V F k n →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => coord k n i p x * coord k n j q y)
    (by
      intro x₁ x₂ y
      simp only [map_add, add_mul])
    (by
      intro c x y
      simp only [map_smul, smul_eq_mul]
      ring)
    (by
      intro x y₁ y₂
      simp only [map_add, mul_add])
    (by
      intro c x y
      simp only [map_smul, smul_eq_mul]
      ring)

@[simp]
lemma mono_apply (i : Fin n) (p : Fin k) (j : Fin n) (q : Fin k) (x y : V F k n) :
    mono k n i p j q x y = coord k n i p x * coord k n j q y := rfl

/-- The diagonal sandwich bilinear form `F_P(x,y) = ∑_i x_i t^{a_i} y_i`. -/
def diagForm (a : Fin n → ℕ) : V F k n →ₗ[F] V F k n →ₗ[F] Rk F k :=
  LinearMap.mk₂ F (fun x y => ∑ i : Fin n, x i * t (F := F) k ^ (a i) * y i)
    (by
      intro x₁ x₂ y
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply]
      rw [Algebra.smul_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      ring)
    (by
      intro x y₁ y₂
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply]
      rw [Algebra.smul_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      ring)

@[simp]
lemma diagForm_apply (a : Fin n → ℕ) (x y : V F k n) :
    diagForm k n a x y = ∑ i : Fin n, x i * t (F := F) k ^ (a i) * y i := rfl

/-- The linearization `V ⊗ V → R_k` of a bilinear map into `R_k`. -/
def tensorLiftR (μ : V F k n →ₗ[F] V F k n →ₗ[F] Rk F k) :
    V F k n ⊗[F] V F k n →ₗ[F] Rk F k :=
  TensorProduct.lift μ

/-- The linearization `V ⊗ V → F` of a scalar bilinear form. -/
def tensorLiftF (μ : V F k n →ₗ[F] V F k n →ₗ[F] F) :
    V F k n ⊗[F] V F k n →ₗ[F] F :=
  TensorProduct.lift μ

@[simp]
lemma tensorLiftR_tmul (μ : V F k n →ₗ[F] V F k n →ₗ[F] Rk F k) (x y : V F k n) :
    tensorLiftR k n μ (x ⊗ₜ[F] y) = μ x y := rfl

@[simp]
lemma tensorLiftF_tmul (μ : V F k n →ₗ[F] V F k n →ₗ[F] F) (x y : V F k n) :
    tensorLiftF k n μ (x ⊗ₜ[F] y) = μ x y := rfl

/-- The zero-product tensor span `Z₂(F_P) ⊆ V ⊗ V`. -/
def Z2Form (μ : V F k n →ₗ[F] V F k n →ₗ[F] Rk F k) : Submodule F (V F k n ⊗[F] V F k n) :=
  Submodule.span F {z | ∃ x y : V F k n, μ x y = 0 ∧ z = x ⊗ₜ[F] y}

lemma tmul_mem_Z2Form {μ : V F k n →ₗ[F] V F k n →ₗ[F] Rk F k} {x y : V F k n}
    (h : μ x y = 0) : x ⊗ₜ[F] y ∈ Z2Form k n μ :=
  Submodule.subset_span ⟨x, y, h, rfl⟩

/-- The space `W` of scalar bilinear forms vanishing on all zero pairs of `μ`. -/
def W (μ : V F k n →ₗ[F] V F k n →ₗ[F] Rk F k) : Submodule F (V F k n →ₗ[F] V F k n →ₗ[F] F) where
  carrier := {ψ | ∀ x y : V F k n, μ x y = 0 → ψ x y = 0}
  add_mem' := by
    intro ψ₁ ψ₂ h₁ h₂ x y hxy
    simp only [LinearMap.add_apply, h₁ x y hxy, h₂ x y hxy, add_zero]
  zero_mem' := by
    intro x y _
    simp only [LinearMap.zero_apply]
  smul_mem' := by
    intro c ψ hψ x y hxy
    simp only [LinearMap.smul_apply, smul_eq_mul, hψ x y hxy, mul_zero]

@[simp]
lemma mem_W_iff {μ : V F k n →ₗ[F] V F k n →ₗ[F] Rk F k}
    {ψ : V F k n →ₗ[F] V F k n →ₗ[F] F} :
    ψ ∈ W k n μ ↔ ∀ x y : V F k n, μ x y = 0 → ψ x y = 0 := Iff.rfl

/-- Coefficient of a bilinear form on the standard basis pair `(t^p e_i, t^q e_j)`. -/
def formCoeff (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F)
    (i : Fin n) (p : Fin k) (j : Fin n) (q : Fin k) : F :=
  ψ (std k n i p) (std k n j q)

/-- Expansion of a bilinear form in the standard basis of `V`. -/
lemma form_expansion (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F) (x y : V F k n) :
    ψ x y = ∑ i : Fin n, ∑ p : Fin k, ∑ j : Fin n, ∑ q : Fin k,
      formCoeff k n ψ i p j q * coord k n i p x * coord k n j q y := by
  have hx : ψ x y = ψ (∑ i : Fin n, ∑ p : Fin k, coord k n i p x • std k n i p) y := by
    rw [std_expand]
  rw [hx, map_sum]
  simp only [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  simp only [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hy : ψ (std k n i p) y =
      ψ (std k n i p) (∑ j : Fin n, ∑ q : Fin k, coord k n j q y • std k n j q) := by
    rw [std_expand]
  rw [hy, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, smul_eq_mul, formCoeff]
  ring

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

lemma coord_std (i : Fin n) (p : Fin k) (i' : Fin n) (p' : Fin k) :
    coord (F := F) k n i p (std (F := F) k n i' p') =
      if i = i' then (if p = p' then 1 else 0) else 0 := by
  rw [coord_apply, std]
  by_cases hii : i = i'
  · subst hii
    simp only [Pi.single_eq_same]
    by_cases hpp : p = p'
    · subst hpp
      simp only [↓reduceIte, coeff_t_pow]
    · simp only [hpp, ↓reduceIte, coeff_t_pow_ne k p p' hpp]
  · simp only [std, Pi.single_eq_of_ne hii, map_zero, hii, ↓reduceIte]

/-- Bilinearity of a scalar bilinear form on explicit sums and scalar multiples. -/
lemma form_add_left (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F) (x₁ x₂ y : V F k n) :
    ψ (x₁ + x₂) y = ψ x₁ y + ψ x₂ y := by
  simp only [map_add, LinearMap.add_apply]

lemma form_smul_left (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F) (c : F) (x y : V F k n) :
    ψ (c • x) y = c * ψ x y := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

lemma form_add_right (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F) (x y₁ y₂ : V F k n) :
    ψ x (y₁ + y₂) = ψ x y₁ + ψ x y₂ := by
  rw [map_add]

lemma form_smul_right (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F) (c : F) (x y : V F k n) :
    ψ x (c • y) = c * ψ x y := by
  rw [map_smul, smul_eq_mul]

/-- Value of the diagonal sandwich form on standard basis vectors. -/
lemma diagForm_std (a : Fin n → ℕ) (i : Fin n) (p : Fin k) (j : Fin n) (q : Fin k) :
    diagForm k n a (std k n i p) (std k n j q) =
      if i = j then t (F := F) k ^ (a i + (p : ℕ) + (q : ℕ)) else 0 := by
  rw [diagForm_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp only [std, Pi.single_eq_same, ↓reduceIte]
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    · intro l _ hli
      have hne : l ≠ i := hli
      rw [show std k n i p l = 0 from by
        simp only [std, Pi.single_eq_of_ne hne]]
      simp only [zero_mul]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hli : l = i
    · subst hli
      have hne : l ≠ j := hij
      rw [show std k n j q l = 0 from by
        simp only [std, Pi.single_eq_of_ne hne]]
      simp only [mul_zero]
    · rw [show std k n i p l = 0 from by
        simp only [std, Pi.single_eq_of_ne hli]]
      simp only [zero_mul]

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

/-- A zero index in `Fin k` when `k > 0`. -/
def zeroFin {k : ℕ} (hk : 0 < k) : Fin k := ⟨0, hk⟩

@[simp]
lemma zeroFin_val {k : ℕ} (hk : 0 < k) : (zeroFin hk : ℕ) = 0 := rfl

variable {F : Type*} [Field F] (k n : ℕ)

section DiagonalData

variable [NeZero n] (a : Fin n → ℕ)

/-- The shifted exponent `e_i = a_i - a_0`. -/
def e {n : ℕ} [NeZero n] (a : Fin n → ℕ) (i : Fin n) : ℕ := a i - a 0

/-- The number `c = k - a_0` of coefficients of `F_P` above the minimal valuation. -/
def c {n : ℕ} [NeZero n] (a : Fin n → ℕ) (k : ℕ) : ℕ := k - a 0

/-- The second smallest exponent, with `k` if it does not exist. -/
def secondVal {n : ℕ} [NeZero n] (a : Fin n → ℕ) (k : ℕ) : ℕ :=
  if h : 1 < n then a ⟨1, h⟩ else k

/-- The gap `d` of the paper. -/
def d {n : ℕ} [NeZero n] (a : Fin n → ℕ) (k : ℕ) : ℕ :=
  if secondVal a k = k then c a k else secondVal a k - a 0

lemma secondVal_le_k (hle : ∀ i, a i ≤ k) : secondVal a k ≤ k := by
  rw [secondVal]
  split_ifs with h
  · exact hle _
  · exact le_refl k

lemma c_pos (ha0 : a 0 < k) : 0 < c a k := by
  rw [c]
  exact Nat.sub_pos_of_lt ha0

lemma d_le_c (hle : ∀ i, a i ≤ k) : d a k ≤ c a k := by
  rw [d]
  by_cases hsec : secondVal a k = k
  · simp only [hsec, ↓reduceIte, le_refl]
  · simp only [hsec, ↓reduceIte]
    exact Nat.sub_le_sub_right (secondVal_le_k (k := k) (n := n) (a := a) hle) (a 0)

lemma secondVal_eq_of_one_lt (h : 1 < n) : secondVal a k = a ⟨1, h⟩ := by
  rw [secondVal]
  simp only [h, ↓reduceDIte]

lemma d_le_a_sub (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (j : Fin n) (hj : j ≠ 0) : d a k ≤ a j - a 0 := by
  by_cases h1 : 1 < n
  · let j1 : Fin n := ⟨1, h1⟩
    have hsec : secondVal a k = a j1 := secondVal_eq_of_one_lt (k := k) (n := n) (a := a) h1
    have hjpos : 0 < j.val := by
      by_contra hz
      have hz0 : j.val = 0 := Nat.eq_zero_of_not_pos hz
      apply hj
      ext
      exact hz0
    have hle_j1_j : j1 ≤ j := by
      change 1 ≤ j.val
      exact hjpos
    have hmono1 : a j1 ≤ a j := hmono j1 j hle_j1_j
    rw [d]
    by_cases hk : secondVal a k = k
    · simp only [hk, ↓reduceIte]
      have hja : a j = k := by
        apply le_antisymm (hle j)
        rw [← hk, hsec]
        exact hmono1
      rw [hja, c]
    · simp only [hk, ↓reduceIte]
      rw [hsec]
      exact Nat.sub_le_sub_right hmono1 (a 0)
  · have hpos : 0 < n := NeZero.pos n
    have hn1 : n = 1 := le_antisymm (Nat.le_of_not_lt h1) (Nat.succ_le_of_lt hpos)
    exfalso
    apply hj
    ext
    have hlt : j.val < 1 := by simpa [hn1] using j.isLt
    exact Nat.lt_one_iff.mp hlt

lemma d_le_a_sub' (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (i : Fin n) (hi : i ≠ 0) : a 0 + d a k ≤ a i := by
  have h1 := d_le_a_sub (k := k) (n := n) (a := a) hmono hle i hi
  have h0i : a 0 ≤ a i := hmono 0 i (by
    change 0 ≤ i.val
    exact Nat.zero_le _)
  simpa only [Nat.add_comm] using Nat.add_le_of_le_sub h0i h1

end DiagonalData

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section CoeffIdentities

variable [NeZero n] (a : Fin n → ℕ)

/-- Invisible left coordinates: if `a_i + p ≥ k`, then every coefficient with first
factor `x_{i,p}` vanishes on `W`. -/
lemma formCoeff_eq_zero_of_invisible_left
    (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F)
    (hψ : ψ ∈ W k n (diagForm k n a))
    (i j : Fin n) (p q : Fin k) (h : k ≤ a i + (p : ℕ)) :
    formCoeff (F := F) k n ψ i p j q = 0 := by
  have hF : diagForm (F := F) k n a (std (F := F) k n i p) (std (F := F) k n j q) = (0 : Rk F k) := by
    rw [diagForm_std]
    by_cases hij : i = j
    · rw [if_pos hij]
      exact t_pow_eq_zero (F := F) k (a i + (p : ℕ) + (q : ℕ))
        (le_trans h (Nat.le_add_right (a i + (p : ℕ)) (q : ℕ)))
    · rw [if_neg hij]
  have hzero : ψ (std k n i p) (std k n j q) = 0 := hψ _ _ hF
  simpa only [formCoeff] using hzero

/-- Invisible right coordinates: symmetric version. -/
lemma formCoeff_eq_zero_of_invisible_right
    (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F)
    (hψ : ψ ∈ W k n (diagForm k n a))
    (i j : Fin n) (p q : Fin k) (h : k ≤ a j + (q : ℕ)) :
    formCoeff (F := F) k n ψ i p j q = 0 := by
  have hF : diagForm (F := F) k n a (std (F := F) k n i p) (std (F := F) k n j q) = (0 : Rk F k) := by
    rw [diagForm_std]
    by_cases hij : i = j
    · rw [if_pos hij]
      have hai : a i = a j := by rw [hij]
      rw [hai]
      have hexp : a j + (p : ℕ) + (q : ℕ) = (a j + (q : ℕ)) + (p : ℕ) := by ring
      rw [hexp]
      exact t_pow_eq_zero (F := F) k (a j + (q : ℕ) + (p : ℕ))
        (le_trans h (Nat.le_add_right (a j + (q : ℕ)) (p : ℕ)))
    · rw [if_neg hij]
  have hzero : ψ (std k n i p) (std k n j q) = 0 := hψ _ _ hF
  simpa only [formCoeff] using hzero

/-- Off-diagonal coefficients vanish on `W`. -/
lemma formCoeff_eq_zero_of_ne
    (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F)
    (hψ : ψ ∈ W k n (diagForm k n a))
    (i j : Fin n) (hij : i ≠ j) (p q : Fin k) :
    formCoeff (F := F) k n ψ i p j q = 0 := by
  have hF : diagForm (F := F) k n a (std (F := F) k n i p) (std (F := F) k n j q) = (0 : Rk F k) := by
    rw [diagForm_std]
    rw [if_neg hij]
  have hzero : ψ (std k n i p) (std k n j q) = 0 := hψ _ _ hF
  simpa only [formCoeff] using hzero

/-- High-degree diagonal coefficients vanish on `W`. -/
lemma formCoeff_eq_zero_of_high
    (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F)
    (hψ : ψ ∈ W k n (diagForm k n a))
    (i : Fin n) (p q : Fin k) (h : k ≤ a i + (p : ℕ) + (q : ℕ)) :
    formCoeff (F := F) k n ψ i p i q = 0 := by
  have hF : diagForm (F := F) k n a (std (F := F) k n i p) (std (F := F) k n i q) = (0 : Rk F k) := by
    rw [diagForm_std]
    rw [if_pos rfl]
    exact t_pow_eq_zero (F := F) k (a i + (p : ℕ) + (q : ℕ)) h
  have hzero : ψ (std k n i p) (std k n i q) = 0 := hψ _ _ hF
  simpa only [formCoeff] using hzero

end CoeffIdentities

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section FactorRelation

variable [NeZero n] (a : Fin n → ℕ)

/-- Bilinearity of `diagForm` in its two arguments. -/
lemma diagForm_add_left (x₁ x₂ y : V F k n) :
    diagForm (F := F) k n a (x₁ + x₂) y =
      diagForm (F := F) k n a x₁ y + diagForm (F := F) k n a x₂ y := by
  simp only [map_add, LinearMap.add_apply]

lemma diagForm_smul_left (c : F) (x y : V F k n) :
    diagForm (F := F) k n a (c • x) y = c • diagForm (F := F) k n a x y := by
  rw [map_smul, LinearMap.smul_apply]

lemma diagForm_add_right (x y₁ y₂ : V F k n) :
    diagForm (F := F) k n a x (y₁ + y₂) =
      diagForm (F := F) k n a x y₁ + diagForm (F := F) k n a x y₂ := by
  rw [map_add]

lemma diagForm_smul_right (c : F) (x y : V F k n) :
    diagForm (F := F) k n a x (c • y) = c • diagForm (F := F) k n a x y := by
  rw [map_smul]

/-- Factorization relation: for `i ≠ 0` and `p + q = s` with `a_i + p + q < k`,
the diagonal coefficient at coordinate `i` equals the coefficient at coordinate `0`
with indices `(0, e_i + s)`. -/
lemma formCoeff_eq_first_of_nonzero
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j)
    (ha0 : a 0 < k)
    (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F)
    (hψ : ψ ∈ W k n (diagForm k n a))
    (i : Fin n) (hi : i ≠ 0) (p q : Fin k)
    (hlt : a i + (p : ℕ) + (q : ℕ) < k) :
    formCoeff (F := F) k n ψ i p i q =
      formCoeff (F := F) k n ψ 0
        (zeroFin (Nat.lt_of_le_of_lt (Nat.zero_le (a 0)) ha0)) 0
        ⟨a i + (p : ℕ) + (q : ℕ) - a 0,
          lt_of_le_of_lt (Nat.sub_le _ _) hlt⟩ := by
  let z0 : Fin k := zeroFin (Nat.lt_of_le_of_lt (Nat.zero_le (a 0)) ha0)
  let r : Fin k := ⟨a i + (p : ℕ) + (q : ℕ) - a 0,
    lt_of_le_of_lt (Nat.sub_le _ _) hlt⟩
  let x : V F k n := std k n i p + std k n 0 z0
  let y : V F k n := std k n i q + (-1 : F) • std k n 0 r
  have h0i : a 0 ≤ a i := hmono 0 i (by
    change 0 ≤ i.val
    exact Nat.zero_le _)
  have ha0r : a 0 + (r : ℕ) = a i + (p : ℕ) + (q : ℕ) := by
    have h := Nat.add_sub_of_le (le_trans h0i (Nat.le_add_right (a i) ((p : ℕ) + (q : ℕ))))
    -- h : a 0 + (a i + p + q - a 0) = a i + p + q
    simpa only [r, Nat.add_assoc] using h
  have hFp : diagForm (F := F) k n a x y = 0 := by
    dsimp only [x, y]
    rw [diagForm_add_left, diagForm_add_right, diagForm_add_right,
      diagForm_smul_right, diagForm_smul_right]
    rw [show diagForm (F := F) k n a (std k n i p) (std k n i q) =
        t (F := F) k ^ (a i + (p : ℕ) + (q : ℕ)) from by
      rw [diagForm_std]; rw [if_pos rfl]]
    rw [show diagForm (F := F) k n a (std k n i p) (std k n 0 r) = 0 from by
      rw [diagForm_std]; rw [if_neg hi]]
    rw [show diagForm (F := F) k n a (std k n 0 z0) (std k n i q) = 0 from by
      rw [diagForm_std]; rw [if_neg (Ne.symm hi)]]
    rw [show diagForm (F := F) k n a (std k n 0 z0) (std k n 0 r) =
        t (F := F) k ^ (a 0 + (z0 : ℕ) + (r : ℕ)) from by
      rw [diagForm_std]; rw [if_pos rfl]]
    have hz0 : (z0 : ℕ) = 0 := rfl
    rw [hz0, Nat.add_zero, ha0r]
    have hneg : ((-1 : F) • t (F := F) k ^ (a i + (p : ℕ) + (q : ℕ)) : Rk F k) =
        - (t (F := F) k ^ (a i + (p : ℕ) + (q : ℕ)) : Rk F k) := by
      rw [Algebra.smul_def]
      simp only [map_neg, map_one, neg_one_mul]
    rw [hneg]
    simp only [smul_zero, add_zero, zero_add, add_neg_cancel]
  have hzero : ψ x y = 0 := hψ x y hFp
  have hoff1 : ψ (std k n i p) (std k n 0 r) = 0 := by
    have h := formCoeff_eq_zero_of_ne (k := k) (n := n) (a := a) ψ hψ i 0 hi p r
    simpa only [formCoeff] using h
  have hoff2 : ψ (std k n 0 z0) (std k n i q) = 0 := by
    have h := formCoeff_eq_zero_of_ne (k := k) (n := n) (a := a) ψ hψ 0 i (Ne.symm hi) z0 q
    simpa only [formCoeff] using h
  have hcalc : ψ x y =
      formCoeff (F := F) k n ψ i p i q +
        (-1 : F) * formCoeff (F := F) k n ψ 0 z0 0 r := by
    dsimp only [x, y]
    rw [form_add_left, form_add_right, form_add_right,
      form_smul_right, form_smul_right]
    rw [hoff1, hoff2]
    simp only [formCoeff, mul_zero, add_zero, zero_add]
  rw [hcalc] at hzero
  have hsub : formCoeff (F := F) k n ψ i p i q -
      formCoeff (F := F) k n ψ 0 z0 0 r = 0 := by
    simpa only [sub_eq_add_neg, neg_one_mul] using hzero
  exact sub_eq_zero.mp hsub

/-- Factorization invariance: diagonal coefficients at coordinate `i ≥ 1` only depend
on `e_i + p + q`. -/
lemma formCoeff_factorization
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j)
    (ha0 : a 0 < k)
    (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F)
    (hψ : ψ ∈ W k n (diagForm k n a))
    (i : Fin n) (hi : i ≠ 0) (p q p' q' : Fin k)
    (hs : (p : ℕ) + (q : ℕ) = (p' : ℕ) + (q' : ℕ))
    (hlt : a i + (p : ℕ) + (q : ℕ) < k) :
    formCoeff (F := F) k n ψ i p i q = formCoeff (F := F) k n ψ i p' i q' := by
  have hsum : a i + (p' : ℕ) + (q' : ℕ) = a i + (p : ℕ) + (q : ℕ) := by
    calc a i + (p' : ℕ) + (q' : ℕ) = a i + ((p' : ℕ) + (q' : ℕ)) := Nat.add_assoc _ _ _
      _ = a i + ((p : ℕ) + (q : ℕ)) := by rw [← hs]
      _ = a i + (p : ℕ) + (q : ℕ) := (Nat.add_assoc _ _ _).symm
  have hlt' : a i + (p' : ℕ) + (q' : ℕ) < k := by
    rwa [hsum]
  rw [formCoeff_eq_first_of_nonzero (k := k) (n := n) (a := a) hmono ha0 ψ hψ i hi p q hlt]
  rw [formCoeff_eq_first_of_nonzero (k := k) (n := n) (a := a) hmono ha0 ψ hψ i hi p' q' hlt']
  have hr : (⟨a i + (p : ℕ) + (q : ℕ) - a 0,
        lt_of_le_of_lt (Nat.sub_le _ _) hlt⟩ : Fin k) =
      ⟨a i + (p' : ℕ) + (q' : ℕ) - a 0,
        lt_of_le_of_lt (Nat.sub_le _ _) hlt'⟩ := by
    apply Fin.ext
    exact congrArg (fun n => n - a 0) hsum.symm
  rw [hr]

end FactorRelation

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section AntiDiagonal

variable [NeZero n] (a : Fin n → ℕ)

/-- Anti-diagonal relation at coordinate `0`: when a second active coordinate exists
(`a_1 < k`), coefficients at coordinate `0` with `p + q = s ≥ d` all equal the
coefficient at indices `(0, s)`. -/
lemma formCoeff_zero_antidiag
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) (h1 : 1 < n)
    (hsec : secondVal a k < k)
    (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F)
    (hψ : ψ ∈ W k n (diagForm k n a))
    (p q : Fin k) (hpq_lt : (p : ℕ) + (q : ℕ) < c a k)
    (hge : d a k ≤ (p : ℕ) + (q : ℕ)) :
    formCoeff (F := F) k n ψ 0 p 0 q =
      formCoeff (F := F) k n ψ 0
        (zeroFin (Nat.lt_of_le_of_lt (Nat.zero_le (a 0)) ha0)) 0
        ⟨(p : ℕ) + (q : ℕ), lt_of_lt_of_le hpq_lt (Nat.sub_le k (a 0))⟩ := by
  let z0 : Fin k := zeroFin (Nat.lt_of_le_of_lt (Nat.zero_le (a 0)) ha0)
  let j1 : Fin n := ⟨1, h1⟩
  have hj1_ne : j1 ≠ (0 : Fin n) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [j1, Fin.val_zero, Fin.val_mk] at hv
    exact Nat.one_ne_zero hv
  have hj1_ne' : (0 : Fin n) ≠ j1 := Ne.symm hj1_ne
  have hsec_eq : secondVal a k = a j1 := secondVal_eq_of_one_lt (k := k) (n := n) (a := a) h1
  have haj1_lt : a j1 < k := by
    rw [← hsec_eq]; exact hsec
  have hd_eq : d a k = a j1 - a 0 := by
    rw [d]
    have hne : secondVal a k ≠ k := Nat.ne_of_lt hsec
    simp only [hne, ↓reduceIte]
    rw [hsec_eq]
  have h0j1 : a 0 ≤ a j1 := hmono 0 j1 (by
    change 0 ≤ j1.val
    change 0 ≤ (1 : ℕ)
    exact Nat.zero_le 1)
  have hdval_eq : a 0 + d a k = a j1 := by
    rw [hd_eq]
    exact Nat.add_sub_of_le h0j1
  let sval : ℕ := (p : ℕ) + (q : ℕ)
  let rval : ℕ := sval - d a k
  have hr_le_s : rval ≤ sval := Nat.sub_le _ _
  have hs_lt_k : sval < k := lt_of_lt_of_le hpq_lt (Nat.sub_le k (a 0))
  have hr_lt_k : rval < k := lt_of_le_of_lt hr_le_s hs_lt_k
  let r : Fin k := ⟨rval, hr_lt_k⟩
  let s : Fin k := ⟨sval, hs_lt_k⟩
  have hadd_r : a j1 + (r : ℕ) = a 0 + (p : ℕ) + (q : ℕ) := by
    have h1' : a j1 + rval = (a 0 + d a k) + (sval - d a k) := by rw [hdval_eq]
    have h2' : d a k + (sval - d a k) = sval := Nat.add_sub_of_le hge
    calc a j1 + (r : ℕ) = a j1 + rval := rfl
      _ = (a 0 + d a k) + (sval - d a k) := h1'
      _ = a 0 + (d a k + (sval - d a k)) := Nat.add_assoc _ _ _
      _ = a 0 + sval := by rw [h2']
      _ = a 0 + (p : ℕ) + (q : ℕ) := by rw [show sval = (p : ℕ) + (q : ℕ) from rfl, Nat.add_assoc]
  have hs_lit : (s : ℕ) = (p : ℕ) + (q : ℕ) := rfl
  let x : V F k n := std k n 0 p + std k n j1 z0
  let y : V F k n := std k n 0 q + (-1 : F) • std k n j1 r
  have hFp : diagForm (F := F) k n a x y = 0 := by
    dsimp only [x, y]
    rw [diagForm_add_left, diagForm_add_right, diagForm_add_right,
      diagForm_smul_right, diagForm_smul_right]
    rw [show diagForm (F := F) k n a (std k n 0 p) (std k n 0 q) =
        t (F := F) k ^ (a 0 + (p : ℕ) + (q : ℕ)) from by
      rw [diagForm_std]; rw [if_pos rfl]]
    rw [show diagForm (F := F) k n a (std k n 0 p) (std k n j1 r) = 0 from by
      rw [diagForm_std]; rw [if_neg hj1_ne']]
    rw [show diagForm (F := F) k n a (std k n j1 z0) (std k n 0 q) = 0 from by
      rw [diagForm_std]; rw [if_neg hj1_ne]]
    rw [show diagForm (F := F) k n a (std k n j1 z0) (std k n j1 r) =
        t (F := F) k ^ (a j1 + (z0 : ℕ) + (r : ℕ)) from by
      rw [diagForm_std]; rw [if_pos rfl]]
    have hz0 : (z0 : ℕ) = 0 := rfl
    rw [hz0, Nat.add_zero, hadd_r]
    have hneg : ((-1 : F) • t (F := F) k ^ (a 0 + (p : ℕ) + (q : ℕ)) : Rk F k) =
        - (t (F := F) k ^ (a 0 + (p : ℕ) + (q : ℕ)) : Rk F k) := by
      rw [Algebra.smul_def]
      simp only [map_neg, map_one, neg_one_mul]
    rw [hneg]
    simp only [smul_zero, add_zero, zero_add, add_neg_cancel]
  have hzero : ψ x y = 0 := hψ x y hFp
  have hoff1 : ψ (std k n 0 p) (std k n j1 r) = 0 := by
    have h := formCoeff_eq_zero_of_ne (k := k) (n := n) (a := a) ψ hψ 0 j1 hj1_ne' p r
    simpa only [formCoeff] using h
  have hoff2 : ψ (std k n j1 z0) (std k n 0 q) = 0 := by
    have h := formCoeff_eq_zero_of_ne (k := k) (n := n) (a := a) ψ hψ j1 0 hj1_ne z0 q
    simpa only [formCoeff] using h
  have hcalc : ψ x y =
      formCoeff (F := F) k n ψ 0 p 0 q +
        (-1 : F) * formCoeff (F := F) k n ψ j1 z0 j1 r := by
    dsimp only [x, y]
    rw [form_add_left, form_add_right, form_add_right,
      form_smul_right, form_smul_right]
    rw [hoff1, hoff2]
    simp only [formCoeff, mul_zero, add_zero, zero_add]
  rw [hcalc] at hzero
  have hsub : formCoeff (F := F) k n ψ 0 p 0 q -
      formCoeff (F := F) k n ψ j1 z0 j1 r = 0 := by
    simpa only [sub_eq_add_neg, neg_one_mul] using hzero
  have heq_pair : formCoeff (F := F) k n ψ 0 p 0 q =
      formCoeff (F := F) k n ψ j1 z0 j1 r := sub_eq_zero.mp hsub
  rw [heq_pair]
  -- apply the factorization relation at `j1` with indices `(z0, r)`
  have hlt_j1 : a j1 + (z0 : ℕ) + (r : ℕ) < k := by
    have hz0 : (z0 : ℕ) = 0 := rfl
    rw [hz0, Nat.add_zero, hadd_r, Nat.add_assoc]
    exact (Nat.lt_sub_iff_add_lt' (a := (p : ℕ) + (q : ℕ)) (b := a 0) (c := k)).mp
      (by simpa only [c] using hpq_lt)
  rw [formCoeff_eq_first_of_nonzero (k := k) (n := n) (a := a) hmono ha0 ψ hψ
    j1 hj1_ne z0 r hlt_j1]
  have hidx : (⟨a j1 + (z0 : ℕ) + (r : ℕ) - a 0,
        lt_of_le_of_lt (Nat.sub_le _ _) hlt_j1⟩ : Fin k) = s := by
    apply Fin.ext
    have hz0 : (z0 : ℕ) = 0 := rfl
    simp only [Fin.val_mk, hz0, Nat.add_zero, s]
    -- a j1 + r - a 0 = p + q
    have htmp : a j1 + (r : ℕ) - a 0 = sval := by
      rw [hadd_r, Nat.add_assoc, Nat.add_sub_cancel_left]
    exact htmp
  rw [hidx]

end AntiDiagonal

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section LowProduct

/-- In `R_k`, if all coefficients of `z * w` below degree `D` vanish, then
for `p + q < D` the product of the coefficients `[t^p] z · [t^q] w` vanishes. -/
lemma coeff_mul_eq_zero_of_low_coeff (D : ℕ) (hD : D ≤ k) (z w : Rk F k)
    (hzero : ∀ r : Fin k, (r : ℕ) < D → coeff (F := F) k r (z * w) = 0)
    (p q : Fin k) (hpq : (p : ℕ) + (q : ℕ) < D) :
    coeff (F := F) k p z * coeff (F := F) k q w = 0 := by
  classical
  by_contra hne
  have hpz : coeff (F := F) k p z ≠ 0 := by
    intro h
    apply hne
    rw [h, zero_mul]
  have hqw : coeff (F := F) k q w ≠ 0 := by
    intro h
    apply hne
    rw [h, mul_zero]
  let Pz : ℕ → Prop := fun i => ∃ hi : i < k, i ≤ (p : ℕ) ∧ coeff k ⟨i, hi⟩ z ≠ 0
  have hPz : ∃ i, Pz i := ⟨(p : ℕ), p.isLt, le_refl _, hpz⟩
  have hizspec := Nat.find_spec hPz
  let izn : ℕ := Nat.find hPz
  let iz : Fin k := ⟨Nat.find hPz, hizspec.1⟩
  have hizp : (iz : ℕ) ≤ (p : ℕ) := hizspec.2.1
  have hiznz : coeff (F := F) k iz z ≠ 0 := hizspec.2.2
  let Pw : ℕ → Prop := fun j => ∃ hj : j < k, j ≤ (q : ℕ) ∧ coeff k ⟨j, hj⟩ w ≠ 0
  have hPw : ∃ j, Pw j := ⟨(q : ℕ), q.isLt, le_refl _, hqw⟩
  have hjwspec := Nat.find_spec hPw
  let jz : Fin k := ⟨Nat.find hPw, hjwspec.1⟩
  have hjzq : (jz : ℕ) ≤ (q : ℕ) := hjwspec.2.1
  have hjznz : coeff (F := F) k jz w ≠ 0 := hjwspec.2.2
  have hsum_le : (iz : ℕ) + (jz : ℕ) ≤ (p : ℕ) + (q : ℕ) :=
    Nat.add_le_add hizp hjzq
  have hsum_lt_D : (iz : ℕ) + (jz : ℕ) < D := lt_of_le_of_lt hsum_le hpq
  have hsum_lt_k : (iz : ℕ) + (jz : ℕ) < k := lt_of_lt_of_le hsum_lt_D hD
  let r : Fin k := ⟨(iz : ℕ) + (jz : ℕ), hsum_lt_k⟩
  have hrzero : coeff (F := F) k r (z * w) = 0 := hzero r hsum_lt_D
  have hcoeff_eq : coeff (F := F) k r (z * w) =
      coeff (F := F) k iz z * coeff (F := F) k jz w := by
    rw [coeff_mul]
    rw [Finset.sum_eq_single iz]
    · rw [Finset.sum_eq_single jz]
      · have hcond : (iz : ℕ) + (jz : ℕ) = (r : ℕ) := rfl
        simp only [hcond, ↓reduceIte]
      · intro j _ hjne
        have hcond : ¬ ((iz : ℕ) + (j : ℕ) = (r : ℕ)) := by
          intro hEq
          apply hjne
          apply Fin.ext
          have hEq' : (iz : ℕ) + (j : ℕ) = (iz : ℕ) + (jz : ℕ) := by
            simpa only [r] using hEq
          exact Nat.add_left_cancel hEq'
        simp only [hcond, ↓reduceIte]
      · intro h
        exact (h (Finset.mem_univ jz)).elim
    · intro i _ hine
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hcond : (i : ℕ) + (j : ℕ) = (r : ℕ)
      · simp only [hcond, ↓reduceIte]
        rcases lt_or_gt_of_ne hine with hlt | hgt
        · have hi_le_p : (i : ℕ) ≤ (p : ℕ) := le_trans (le_of_lt hlt) hizp
          have hzeroz : coeff (F := F) k i z = 0 := by
            by_contra hnz
            have hPi : Pz (i : ℕ) := ⟨i.isLt, hi_le_p, hnz⟩
            exact (Nat.find_min hPz hlt) hPi
          rw [hzeroz, zero_mul]
        · have hj_lt_jz : (j : ℕ) < (jz : ℕ) := by
            have h1 : (iz : ℕ) + (j : ℕ) < (iz : ℕ) + (jz : ℕ) := by
              calc (iz : ℕ) + (j : ℕ) < (i : ℕ) + (j : ℕ) :=
                    Nat.add_lt_add_right hgt (j : ℕ)
                _ = (iz : ℕ) + (jz : ℕ) := by simpa only [r] using hcond
            exact Nat.lt_of_add_lt_add_left h1
          have hj_le_q : (j : ℕ) ≤ (q : ℕ) := le_trans (le_of_lt hj_lt_jz) hjzq
          have hzerow : coeff (F := F) k j w = 0 := by
            by_contra hnw
            have hPj : Pw (j : ℕ) := ⟨j.isLt, hj_le_q, hnw⟩
            exact (Nat.find_min hPw hj_lt_jz) hPj
          rw [hzerow, mul_zero]
      · simp only [hcond, ↓reduceIte]
    · intro h
      exact (h (Finset.mem_univ iz)).elim
  have hprod_ne : coeff (F := F) k iz z * coeff (F := F) k jz w ≠ 0 :=
    mul_ne_zero hiznz hjznz
  rw [hcoeff_eq] at hrzero
  exact hprod_ne hrzero

end LowProduct

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section TPowerCoeff

/-- Coefficient of `t^m` in degree `i < k` for `m < k`. -/
lemma coeff_t_pow_eq (m : ℕ) (hm : m < k) (i : Fin k) :
    coeff (F := F) k i (t (F := F) k ^ m) = if (i : ℕ) = m then 1 else 0 := by
  by_cases h : (i : ℕ) = m
  · simp only [h, ↓reduceIte]
    have hi : i = ⟨m, hm⟩ := Fin.ext h
    rw [hi, ← basis_apply (F := F) k ⟨m, hm⟩, coeff_basis]
    simp only [↓reduceIte]
  · simp only [h, ↓reduceIte]
    let q : Fin k := ⟨m, hm⟩
    have hiq : i ≠ q := by
      intro hq
      apply h
      exact congrArg Fin.val hq
    rw [show t (F := F) k ^ m = t (F := F) k ^ (q : ℕ) from rfl,
      ← basis_apply (F := F) k q, coeff_basis]
    simp only [hiq, ↓reduceIte]

/-- Multiplication by `t^m` in coordinates: coefficient `p` of `t^m z` is coefficient
`p - m` of `z` when `m ≤ p`. -/
lemma coeff_t_pow_mul (m : ℕ) (hm : m < k) (p : Fin k) (z : Rk F k) :
    coeff (F := F) k p (t (F := F) k ^ m * z) =
      if h : m ≤ (p : ℕ) then
        coeff (F := F) k ⟨(p : ℕ) - m, lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩ z
      else 0 := by
  rw [coeff_mul]
  let q : Fin k := ⟨m, hm⟩
  rw [Finset.sum_eq_single q]
  · by_cases hmp : m ≤ (p : ℕ)
    · simp only [hmp, ↓reduceDIte]
      let j0 : Fin k := ⟨(p : ℕ) - m, lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩
      rw [Finset.sum_eq_single j0]
      · have hsum : (q : ℕ) + (j0 : ℕ) = (p : ℕ) := by
          change m + ((p : ℕ) - m) = (p : ℕ)
          exact Nat.add_sub_of_le hmp
        simp only [hsum, ↓reduceIte]
        rw [coeff_t_pow_eq (k := k) (F := F) m hm q]
        simp only [q, ↓reduceIte, one_mul]
        rfl
      · intro j _ hjne
        have hne : ¬ ((q : ℕ) + (j : ℕ) = (p : ℕ)) := by
          intro heq
          apply hjne
          apply Fin.ext
          have heq2 : m + (j : ℕ) = m + ((p : ℕ) - m) := by
            calc m + (j : ℕ) = (q : ℕ) + (j : ℕ) := rfl
              _ = (p : ℕ) := heq
              _ = m + ((p : ℕ) - m) := (Nat.add_sub_of_le hmp).symm
          exact Nat.add_left_cancel heq2
        simp only [hne, ↓reduceIte]
      · intro h
        exact (h (Finset.mem_univ j0)).elim
    · simp only [hmp, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : ¬ ((q : ℕ) + (j : ℕ) = (p : ℕ)) := by
        intro heq
        apply hmp
        rw [← heq]
        exact Nat.le_add_right m (j : ℕ)
      simp only [hne, ↓reduceIte]
  · intro i _ hine
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hsum : (i : ℕ) + (j : ℕ) = (p : ℕ)
    · simp only [hsum, ↓reduceIte]
      rw [coeff_t_pow_eq (k := k) (F := F) m hm i]
      have hne : (i : ℕ) ≠ m := by
        intro hval
        apply hine
        apply Fin.ext
        exact hval
      simp only [hne, ↓reduceIte, zero_mul]
    · simp only [hsum, ↓reduceIte]
  · intro h
    exact (h (Finset.mem_univ q)).elim

end TPowerCoeff

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section BetaForms

variable [NeZero n] (a : Fin n → ℕ)

/-- The coefficient form `β_r(x,y) = [t^r] F_P(x,y)` for `r < k`. -/
def betaAt (r : Fin k) : V F k n →ₗ[F] V F k n →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => coeff (F := F) k r (diagForm (F := F) k n a x y))
    (by
      intro x₁ x₂ y
      rw [diagForm_add_left, map_add])
    (by
      intro c x y
      rw [diagForm_smul_left, map_smul, smul_eq_mul])
    (by
      intro x y₁ y₂
      rw [diagForm_add_right, map_add])
    (by
      intro c x y
      rw [diagForm_smul_right, map_smul, smul_eq_mul])

@[simp]
lemma betaAt_apply (r : Fin k) (x y : V F k n) :
    betaAt (F := F) k n a r x y =
      coeff (F := F) k r (diagForm (F := F) k n a x y) := rfl

/-- Every coefficient form `β_r` belongs to `W`. -/
lemma betaAt_mem_W (r : Fin k) :
    betaAt (F := F) k n a r ∈ W k n (diagForm (F := F) k n a) := by
  intro x y hxy
  rw [betaAt_apply, hxy, map_zero]

/-- Coefficients of `β_r` on standard basis pairs. -/
lemma betaAt_std (r : Fin k) (i j : Fin n) (p q : Fin k) :
    formCoeff (F := F) k n (betaAt (F := F) k n a r) i p j q =
      if i = j then
        (if a i + (p : ℕ) + (q : ℕ) = (r : ℕ) then 1 else 0)
      else 0 := by
  rw [formCoeff, betaAt_apply, diagForm_std]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij]
    by_cases he : a i + (p : ℕ) + (q : ℕ) = (r : ℕ)
    · simp only [he, ↓reduceIte]
      have hr : r = ⟨a i + (p : ℕ) + (q : ℕ), by rw [he]; exact r.isLt⟩ := Fin.ext he.symm
      rw [hr, ← basis_apply (F := F) k ⟨a i + (p : ℕ) + (q : ℕ), by rw [he]; exact r.isLt⟩,
        coeff_basis]
      simp only [↓reduceIte]
    · simp only [he, ↓reduceIte]
      by_cases hk : a i + (p : ℕ) + (q : ℕ) < k
      · let qq : Fin k := ⟨a i + (p : ℕ) + (q : ℕ), hk⟩
        have hneq : r ≠ qq := by
          intro h
          apply he
          exact (congrArg Fin.val h).symm
        rw [show t (F := F) k ^ (a i + (p : ℕ) + (q : ℕ)) = t (F := F) k ^ (qq : ℕ) from rfl,
          ← basis_apply (F := F) k qq, coeff_basis]
        simp only [hneq, ↓reduceIte]
      · have hk' : k ≤ a i + (p : ℕ) + (q : ℕ) := Nat.le_of_not_lt hk
        rw [t_pow_eq_zero (F := F) k _ hk', map_zero]
  · rw [if_neg hij, if_neg hij, map_zero]

end BetaForms

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section MonoInW

variable [NeZero n] (a : Fin n → ℕ)

/-- Below the gap `d`, the coefficient of `F_P` at degree `a_0 + r` is the
coefficient of `x_0 y_0` at degree `r`. -/
lemma coeff_diagForm_eq_zero_coord
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) (x y : V F k n) (r : Fin k) (hrd : (r : ℕ) < d a k) :
    coeff (F := F) k
        ⟨a 0 + (r : ℕ), by
          have hdc : d a k ≤ c a k := d_le_c (k := k) (n := n) (a := a) hle
          have hrk : (r : ℕ) < c a k := lt_of_lt_of_le hrd hdc
          exact (Nat.lt_sub_iff_add_lt' (a := (r : ℕ)) (b := a 0) (c := k)).mp hrk⟩
        (diagForm (F := F) k n a x y) =
      coeff (F := F) k r (x 0 * y 0) := by
  let pidx : Fin k := ⟨a 0 + (r : ℕ), by
    have hdc : d a k ≤ c a k := d_le_c (k := k) (n := n) (a := a) hle
    have hrk : (r : ℕ) < c a k := lt_of_lt_of_le hrd hdc
    exact (Nat.lt_sub_iff_add_lt' (a := (r : ℕ)) (b := a 0) (c := k)).mp hrk⟩
  change coeff (F := F) k pidx (diagForm (F := F) k n a x y) =
    coeff (F := F) k r (x 0 * y 0)
  rw [diagForm_apply, map_sum]
  rw [Finset.sum_eq_single (0 : Fin n)]
  · have hcomm : x 0 * t (F := F) k ^ (a 0) * y 0 =
        t (F := F) k ^ (a 0) * (x 0 * y 0) := by ring
    rw [hcomm]
    have ha0k : a 0 < k := ha0
    rw [coeff_t_pow_mul (F := F) (k := k) (a 0) ha0k pidx (x 0 * y 0)]
    have hle0 : a 0 ≤ (pidx : ℕ) := by
      change a 0 ≤ a 0 + (r : ℕ)
      exact Nat.le_add_right (a 0) (r : ℕ)
    simp only [hle0, ↓reduceDIte]
    have hidx : (⟨(pidx : ℕ) - a 0, lt_of_le_of_lt (Nat.sub_le _ _) pidx.isLt⟩ : Fin k) = r := by
      apply Fin.ext
      change a 0 + (r : ℕ) - a 0 = (r : ℕ)
      exact Nat.add_sub_cancel_left (a 0) (r : ℕ)
    rw [hidx]
  · intro i _ hi0
    have hcomm : x i * t (F := F) k ^ (a i) * y i =
        t (F := F) k ^ (a i) * (x i * y i) := by ring
    rw [hcomm]
    have hlt_ai : (pidx : ℕ) < a i := by
      have hdi : d a k ≤ a i - a 0 :=
        d_le_a_sub (k := k) (n := n) (a := a) hmono hle i hi0
      have hlt_sub : (r : ℕ) < a i - a 0 := lt_of_lt_of_le hrd hdi
      have hlt_add : a 0 + (r : ℕ) < a i :=
        (Nat.lt_sub_iff_add_lt' (a := (r : ℕ)) (b := a 0) (c := a i)).mp hlt_sub
      simpa only [pidx] using hlt_add
    by_cases hik : a i < k
    · rw [coeff_t_pow_mul (F := F) (k := k) (a i) hik pidx (x i * y i)]
      have hnot : ¬ (a i ≤ (pidx : ℕ)) := Nat.not_le.mpr hlt_ai
      simp only [hnot, ↓reduceDIte]
    · have hge : k ≤ a i := Nat.le_of_not_lt hik
      rw [t_pow_eq_zero (F := F) k (a i) hge, zero_mul, map_zero]
  · intro hnot
    exact (hnot (Finset.mem_univ (0 : Fin n))).elim

/-- For `p + q < d`, the monomial form `x_{0,p} y_{0,q}` lies in `W`. -/
lemma mono_zero_mem_W
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) (p q : Fin k) (hpq : (p : ℕ) + (q : ℕ) < d a k) :
    mono (F := F) k n 0 p 0 q ∈ W k n (diagForm (F := F) k n a) := by
  intro x y hxy
  have hcoeff : ∀ r : Fin k, (r : ℕ) < d a k →
      coeff (F := F) k r (x 0 * y 0) = 0 := by
    intro r hrd
    have hdiag0 : coeff (F := F) k
        ⟨a 0 + (r : ℕ), by
          have hdc : d a k ≤ c a k := d_le_c (k := k) (n := n) (a := a) hle
          have hrk : (r : ℕ) < c a k := lt_of_lt_of_le hrd hdc
          exact (Nat.lt_sub_iff_add_lt' (a := (r : ℕ)) (b := a 0) (c := k)).mp hrk⟩
        (diagForm (F := F) k n a x y) = 0 := by
      rw [hxy, map_zero]
    have heq := coeff_diagForm_eq_zero_coord (k := k) (n := n) (a := a) hmono hle ha0 x y r hrd
    rw [← heq]
    exact hdiag0
  have hd_k : d a k ≤ k :=
    le_trans (d_le_c (k := k) (n := n) (a := a) hle) (Nat.sub_le k (a 0))
  have hprod := coeff_mul_eq_zero_of_low_coeff (F := F) (k := k) (D := d a k)
    hd_k (x 0) (y 0) hcoeff p q hpq
  rw [mono_apply, coord_apply, coord_apply]
  exact hprod

end MonoInW

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section AdmissibleSpan

variable [NeZero n] (a : Fin n → ℕ)

/-- Coefficients of a monomial form at coordinate `0` on standard basis pairs. -/
lemma formCoeff_mono_zero (p₀ q₀ p q : Fin k) (i j : Fin n) :
    formCoeff (F := F) k n
        (mono (F := F) k n (0 : Fin n) p₀ (0 : Fin n) q₀) i p j q =
      (if i = 0 then (if p = p₀ then 1 else 0) else 0) *
        (if j = 0 then (if q = q₀ then 1 else 0) else 0) := by
  rw [formCoeff, mono_apply, coord_std, coord_std]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      by_cases hp : p = p₀
      · subst hp
        by_cases hq : q = q₀
        · subst hq; simp only [↓reduceIte, mul_one]
        · have hq' : q₀ ≠ q := Ne.symm hq
          simp only [hq, hq', ↓reduceIte, mul_zero, mul_one]
      · have hp' : p₀ ≠ p := Ne.symm hp
        simp only [hp, hp', ↓reduceIte, zero_mul, mul_zero, mul_one]
    · have hj' : (0 : Fin n) ≠ j := Ne.symm hj
      simp only [hj, hj', ↓reduceIte, mul_zero, zero_mul, mul_one]
  · have hi' : (0 : Fin n) ≠ i := Ne.symm hi
    by_cases hj : j = 0
    · subst hj
      simp only [hi, hi', ↓reduceIte, zero_mul, mul_zero, mul_one]
    · have hj' : (0 : Fin n) ≠ j := Ne.symm hj
      simp only [hi, hi', hj, hj', ↓reduceIte, zero_mul, mul_zero]

/-- Linearity of coefficient extraction in the bilinear form. -/
lemma formCoeff_add' (ψ₁ ψ₂ : V F k n →ₗ[F] V F k n →ₗ[F] F)
    (i : Fin n) (p : Fin k) (j : Fin n) (q : Fin k) :
    formCoeff (F := F) k n (ψ₁ + ψ₂) i p j q =
      formCoeff (F := F) k n ψ₁ i p j q + formCoeff (F := F) k n ψ₂ i p j q := by
  simp only [formCoeff, LinearMap.add_apply]

lemma formCoeff_smul' (c : F) (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F)
    (i : Fin n) (p : Fin k) (j : Fin n) (q : Fin k) :
    formCoeff (F := F) k n (c • ψ) i p j q =
      c * formCoeff (F := F) k n ψ i p j q := by
  simp only [formCoeff, LinearMap.smul_apply, smul_eq_mul]

lemma formCoeff_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → V F k n →ₗ[F] V F k n →ₗ[F] F) (i : Fin n) (p : Fin k) (j : Fin n) (q : Fin k) :
    formCoeff (F := F) k n (∑ x ∈ s, f x) i p j q =
      ∑ x ∈ s, formCoeff (F := F) k n (f x) i p j q := by
  simp only [formCoeff, LinearMap.sum_apply]

/-- The sum of the monomial part of the admissible-form expansion. -/
def monoPart (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F) :
    V F k n →ₗ[F] V F k n →ₗ[F] F :=
  ∑ p₀ : Fin k, ∑ q₀ : Fin k,
    (if (p₀ : ℕ) + (q₀ : ℕ) < d a k then formCoeff (F := F) k n ψ 0 p₀ 0 q₀ else 0) •
      mono (F := F) k n (0 : Fin n) p₀ (0 : Fin n) q₀

/-- The sum of the coefficient-form (`β`) part of the expansion. -/
def betaPart (hk : 0 < k)
    (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F) :
    V F k n →ₗ[F] V F k n →ₗ[F] F :=
  ∑ r : Fin k,
    (if a 0 + d a k ≤ (r : ℕ) then
      formCoeff (F := F) k n ψ 0 (zeroFin hk) 0
        ⟨(r : ℕ) - a 0, lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩
     else 0) •
      betaAt (F := F) k n a r

/-- Evaluation of the monomial part. -/
lemma formCoeff_monoPart (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F)
    (i : Fin n) (p : Fin k) (j : Fin n) (q : Fin k) :
    formCoeff (F := F) k n (monoPart (k := k) (n := n) (a := a) ψ) i p j q =
      if i = 0 ∧ j = 0 ∧ (p : ℕ) + (q : ℕ) < d a k then
        formCoeff (F := F) k n ψ 0 p 0 q
      else 0 := by
  rw [monoPart]
  simp only [formCoeff_finset_sum]
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst hi
      subst hj
      have hinner : ∀ p₀ : Fin k,
          (∑ q₀ : Fin k, formCoeff (F := F) k n
            ((if (p₀ : ℕ) + (q₀ : ℕ) < d a k then
                formCoeff (F := F) k n ψ 0 p₀ 0 q₀ else 0) •
              mono (F := F) k n (0 : Fin n) p₀ (0 : Fin n) q₀) 0 p 0 q) =
          ∑ q₀ : Fin k,
            (if (p₀ : ℕ) + (q₀ : ℕ) < d a k then
                formCoeff (F := F) k n ψ 0 p₀ 0 q₀ else 0) *
              ((if (0 : Fin n) = 0 then (if p = p₀ then 1 else 0) else 0) *
                (if (0 : Fin n) = 0 then (if q = q₀ then 1 else 0) else 0)) := by
        intro p₀
        refine Finset.sum_congr rfl fun q₀ _ => ?_
        rw [formCoeff_smul', formCoeff_mono_zero]
      rw [Finset.sum_congr rfl fun p₀ _ => hinner p₀]
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · by_cases hpq : (p : ℕ) + (q : ℕ) < d a k
          · simp only [hpq, eq_self_iff_true, true_and, ↓reduceIte, mul_one]
          · simp only [hpq, eq_self_iff_true, true_and, false_and, and_false, ↓reduceIte, mul_one]
        · intro q₀ _ hqne
          have hne : q ≠ q₀ := Ne.symm hqne
          simp only [hne, ↓reduceIte, mul_zero, mul_zero]
        · intro h
          exact (h (Finset.mem_univ q)).elim
      · intro p₀ _ hpne
        refine Finset.sum_eq_zero fun q₀ _ => ?_
        have hne : p ≠ p₀ := Ne.symm hpne
        simp only [hne, ↓reduceIte, zero_mul, mul_zero]
      · intro h
        exact (h (Finset.mem_univ p)).elim
    · simp only [hi, hj, ↓reduceIte, true_and, false_and, and_false]
      rw [Finset.sum_eq_zero]
      intro p₀ _
      refine Finset.sum_eq_zero fun q₀ _ => ?_
      rw [formCoeff_smul', formCoeff_mono_zero]
      simp only [hj, ↓reduceIte, mul_zero, mul_zero]
  · simp only [hi, ↓reduceIte, false_and, and_false]
    rw [Finset.sum_eq_zero]
    intro p₀ _
    refine Finset.sum_eq_zero fun q₀ _ => ?_
    rw [formCoeff_smul', formCoeff_mono_zero]
    simp only [hi, ↓reduceIte, zero_mul, mul_zero]

end AdmissibleSpan

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section BetaPartEval

variable [NeZero n] (a : Fin n → ℕ)

/-- Evaluation of the coefficient-form (`β`) part of the expansion. -/
lemma formCoeff_betaPart (hk : 0 < k) (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F)
    (i : Fin n) (p : Fin k) (j : Fin n) (q : Fin k) :
    formCoeff (F := F) k n (betaPart (k := k) (n := n) (a := a) hk ψ) i p j q =
      if h : i = j ∧ a i + (p : ℕ) + (q : ℕ) < k ∧
          a 0 + d a k ≤ a i + (p : ℕ) + (q : ℕ) then
        formCoeff (F := F) k n ψ 0 (zeroFin hk) 0
          ⟨a i + (p : ℕ) + (q : ℕ) - a 0,
            lt_of_le_of_lt (Nat.sub_le _ _) h.2.1⟩
      else 0 := by
  rw [betaPart]
  simp only [formCoeff_finset_sum, formCoeff_smul', betaAt_std]
  by_cases hij : i = j
  · subst hij
    by_cases hlt : a i + (p : ℕ) + (q : ℕ) < k
    · let r0 : Fin k := ⟨a i + (p : ℕ) + (q : ℕ), hlt⟩
      rw [Finset.sum_eq_single r0]
      · have hcond : a i + (p : ℕ) + (q : ℕ) = (r0 : ℕ) := rfl
        have hself : ((if a i + (p : ℕ) + (q : ℕ) = (r0 : ℕ) then (1 : F) else 0) : F) = 1 := by
          simp only [hcond, ↓reduceIte]
        rw [hself]
        simp only [↓reduceIte, mul_one]
        by_cases hge : a 0 + d a k ≤ a i + (p : ℕ) + (q : ℕ)
        · have hge_r0 : a 0 + d a k ≤ (r0 : ℕ) := hge
          rw [dif_pos ⟨trivial, hlt, hge⟩, if_pos hge_r0]
        · have hge_r0 : ¬ a 0 + d a k ≤ (r0 : ℕ) := hge
          rw [dif_neg (fun h => hge h.2.2), if_neg hge_r0]
      · intro r _ hrne
        have hne : a i + (p : ℕ) + (q : ℕ) ≠ (r : ℕ) := by
          intro heq
          apply hrne
          apply Fin.ext
          exact heq.symm
        simp only [hne, ↓reduceIte, mul_zero]
      · intro h
        exact (h (Finset.mem_univ r0)).elim
    · rw [dif_neg (fun h => hlt h.2.1)]
      rw [Finset.sum_eq_zero]
      intro r _
      have hne : a i + (p : ℕ) + (q : ℕ) ≠ (r : ℕ) := by
        intro heq
        have hr : (r : ℕ) < k := r.isLt
        exact hlt (by rw [heq]; exact hr)
      simp only [hne, ↓reduceIte, mul_zero]
  · rw [dif_neg (fun h => hij h.1)]
    rw [Finset.sum_eq_zero]
    intro r _
    simp only [hij, ↓reduceIte, mul_zero]

end BetaPartEval

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section AdmissibleTheorem

variable [NeZero n] (a : Fin n → ℕ)

/-- Two scalar bilinear forms are equal if all their standard-basis coefficients agree. -/
lemma bilinForm_ext_formCoeff {ψ₁ ψ₂ : V F k n →ₗ[F] V F k n →ₗ[F] F}
    (h : ∀ (i : Fin n) (p : Fin k) (j : Fin n) (q : Fin k),
      formCoeff (F := F) k n ψ₁ i p j q = formCoeff (F := F) k n ψ₂ i p j q) :
    ψ₁ = ψ₂ := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rw [form_expansion (F := F) k n ψ₁ x y, form_expansion (F := F) k n ψ₂ x y]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
  rw [h i p j q]

/-- The set of admissible forms appearing in Theorem `thm:admissible-forms`. -/
def admissibleSet : Set (V F k n →ₗ[F] V F k n →ₗ[F] F) :=
  {φ | (∃ p q : Fin k, (p : ℕ) + (q : ℕ) < d a k ∧
          φ = mono (F := F) k n (0 : Fin n) p (0 : Fin n) q) ∨
       (∃ r : Fin k, a 0 + d a k ≤ (r : ℕ) ∧
          φ = betaAt (F := F) k n a r)}

lemma admissibleSet_subset_W
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) :
    admissibleSet (F := F) k n a ⊆ (W k n (diagForm (F := F) k n a) : Set _) := by
  intro φ hφ
  rcases hφ with ⟨p, q, hpq, rfl⟩ | ⟨r, _, rfl⟩
  · exact mono_zero_mem_W (k := k) (n := n) (a := a) hmono hle ha0 p q hpq
  · exact betaAt_mem_W (k := k) (n := n) (a := a) r

lemma monoPart_mem_span (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F) :
    monoPart (k := k) (n := n) (a := a) ψ ∈
      Submodule.span F (admissibleSet (F := F) k n a) := by
  rw [monoPart]
  refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => ?_
  by_cases hpq : (p : ℕ) + (q : ℕ) < d a k
  · rw [if_pos hpq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨p, q, hpq, rfl⟩))
  · rw [if_neg hpq, zero_smul]
    exact (Submodule.span F (admissibleSet (F := F) k n a)).zero_mem

lemma betaPart_mem_span (hk : 0 < k) (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F) :
    betaPart (k := k) (n := n) (a := a) hk ψ ∈
      Submodule.span F (admissibleSet (F := F) k n a) := by
  rw [betaPart]
  refine Submodule.sum_mem _ fun r _ => ?_
  by_cases hge : a 0 + d a k ≤ (r : ℕ)
  · rw [if_pos hge]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨r, hge, rfl⟩))
  · rw [if_neg hge, zero_smul]
    exact (Submodule.span F (admissibleSet (F := F) k n a)).zero_mem

end AdmissibleTheorem

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section ExpansionProof

variable [NeZero n] (a : Fin n → ℕ)

/-- Coefficient identity behind the admissible-form expansion. -/
lemma formCoeff_expansion_eq
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) (hk : 0 < k)
    (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F)
    (hψ : ψ ∈ W k n (diagForm (F := F) k n a))
    (i : Fin n) (p : Fin k) (j : Fin n) (q : Fin k) :
    formCoeff (F := F) k n ψ i p j q =
      formCoeff (F := F) k n (monoPart (k := k) (n := n) (a := a) ψ) i p j q +
        formCoeff (F := F) k n (betaPart (k := k) (n := n) (a := a) hk ψ) i p j q := by
  rw [formCoeff_monoPart, formCoeff_betaPart]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i = (0 : Fin n)
    · subst hi0
      simp only [eq_self_iff_true, true_and]
      -- coordinate 0
      by_cases hpq : (p : ℕ) + (q : ℕ) < d a k
      · -- low degree: only the monomial part
        have hge_false : ¬ (a 0 + d a k ≤ a 0 + (p : ℕ) + (q : ℕ)) := by
          intro hle'
          have hds : d a k ≤ (p : ℕ) + (q : ℕ) :=
            (Nat.add_le_add_iff_left).mp (by simpa only [Nat.add_assoc] using hle')
          exact absurd hpq (not_lt_of_ge hds)
        rw [if_pos hpq]
        have hfalse : ¬ (a 0 + (p : ℕ) + (q : ℕ) < k ∧
            a 0 + d a k ≤ a 0 + (p : ℕ) + (q : ℕ)) := fun h => hge_false h.2
        rw [dif_neg hfalse]
        simp only [add_zero]
      · -- degree at least d
        have hds : d a k ≤ (p : ℕ) + (q : ℕ) := Nat.le_of_not_lt hpq
        rw [if_neg hpq]
        by_cases hsc : (p : ℕ) + (q : ℕ) < c a k
        · -- before c: anti-diagonal relation
          have hlt_ask : a 0 + (p : ℕ) + (q : ℕ) < k := by
            have h1 : (p : ℕ) + (q : ℕ) < k - a 0 := by simpa only [c] using hsc
            simpa only [Nat.add_assoc] using
              (Nat.lt_sub_iff_add_lt' (a := (p : ℕ) + (q : ℕ)) (b := a 0) (c := k)).mp h1
          have hge_true : a 0 + d a k ≤ a 0 + (p : ℕ) + (q : ℕ) := by
            simpa only [Nat.add_assoc] using Nat.add_le_add_left hds (a 0)
          have htrue : (a 0 + (p : ℕ) + (q : ℕ) < k ∧
              a 0 + d a k ≤ a 0 + (p : ℕ) + (q : ℕ)) := ⟨hlt_ask, hge_true⟩
          rw [dif_pos htrue]
          have hsec_lt : secondVal a k < k := by
            by_contra hge
            have hsec_eq : secondVal a k = k := le_antisymm (secondVal_le_k (k := k) (n := n) (a := a) hle) (Nat.le_of_not_lt hge)
            have hdc : d a k = c a k := by
              rw [d]
              simp only [hsec_eq, ↓reduceIte]
            have hcs : c a k ≤ (p : ℕ) + (q : ℕ) := by rwa [hdc] at hds
            exact absurd hsc (not_lt_of_ge hcs)
          have h1n : 1 < n := by
            by_contra h
            rw [secondVal] at hsec_lt
            simp only [h, ↓reduceDIte] at hsec_lt
            exact lt_irrefl k hsec_lt
          have hidx : (⟨a 0 + (p : ℕ) + (q : ℕ) - a 0,
              lt_of_le_of_lt (Nat.sub_le _ _) hlt_ask⟩ : Fin k) =
              ⟨(p : ℕ) + (q : ℕ),
                lt_of_lt_of_le hsc (Nat.sub_le k (a 0))⟩ := by
            apply Fin.ext
            simp only [Fin.val_mk]
            rw [Nat.add_assoc, Nat.add_sub_cancel_left]
          rw [hidx, zero_add]
          exact formCoeff_zero_antidiag (k := k) (n := n) (a := a)
            hmono hle ha0 h1n hsec_lt ψ hψ p q hsc hds
        · -- beyond c: high-degree vanishing and no beta term
          have hcs : c a k ≤ (p : ℕ) + (q : ℕ) := Nat.le_of_not_lt hsc
          have hk_le : k ≤ a 0 + (p : ℕ) + (q : ℕ) := by
            have hcs' : k - a 0 ≤ (p : ℕ) + (q : ℕ) := by simpa only [c] using hcs
            rw [Nat.add_assoc, Nat.add_comm (a 0) ((p : ℕ) + (q : ℕ))]
            exact (Nat.sub_le_iff_le_add).mp hcs'
          have hCzero : formCoeff (F := F) k n ψ 0 p 0 q = 0 :=
            formCoeff_eq_zero_of_high (k := k) (n := n) (a := a) ψ hψ 0 p q hk_le
          rw [hCzero]
          have hfalse : ¬ (a 0 + (p : ℕ) + (q : ℕ) < k ∧
              a 0 + d a k ≤ a 0 + (p : ℕ) + (q : ℕ)) :=
            fun h => (Nat.not_lt_of_ge hk_le) h.1
          rw [dif_neg hfalse]
          simp only [add_zero]
    · -- nonzero coordinate, diagonal
      simp only [hi0, false_and, eq_self_iff_true, true_and, ↓reduceIte]
      by_cases hlt : a i + (p : ℕ) + (q : ℕ) < k
      · have hdi : d a k ≤ a i - a 0 :=
          d_le_a_sub (k := k) (n := n) (a := a) hmono hle i hi0
        have h0i : a 0 ≤ a i := hmono 0 i (by
          change 0 ≤ i.val
          exact Nat.zero_le _)
        have hge : a 0 + d a k ≤ a i + (p : ℕ) + (q : ℕ) := by
          have hadd : a 0 + d a k ≤ a i := by
            have hcomm : d a k + a 0 ≤ a i := Nat.add_le_of_le_sub h0i hdi
            simpa only [Nat.add_comm] using hcomm
          simpa only [Nat.add_assoc] using
            le_trans hadd (Nat.le_add_right (a i) ((p : ℕ) + (q : ℕ)))
        have htrue : (a i + (p : ℕ) + (q : ℕ) < k ∧
            a 0 + d a k ≤ a i + (p : ℕ) + (q : ℕ)) := ⟨hlt, hge⟩
        rw [dif_pos htrue, zero_add]
        exact formCoeff_eq_first_of_nonzero (k := k) (n := n) (a := a)
          hmono ha0 ψ hψ i hi0 p q hlt
      · have hge_k : k ≤ a i + (p : ℕ) + (q : ℕ) := Nat.le_of_not_lt hlt
        have hCzero : formCoeff (F := F) k n ψ i p i q = 0 :=
          formCoeff_eq_zero_of_high (k := k) (n := n) (a := a) ψ hψ i p q hge_k
        rw [hCzero]
        have hfalse : ¬ (a i + (p : ℕ) + (q : ℕ) < k ∧
            a 0 + d a k ≤ a i + (p : ℕ) + (q : ℕ)) := fun h => hlt h.1
        rw [dif_neg hfalse]
        simp only [add_zero]
  · -- off-diagonal
    have hCzero : formCoeff (F := F) k n ψ i p j q = 0 :=
      formCoeff_eq_zero_of_ne (k := k) (n := n) (a := a) ψ hψ i j hij p q
    rw [hCzero]
    have hmono_false : ¬ (i = 0 ∧ j = 0 ∧ (p : ℕ) + (q : ℕ) < d a k) := by
      intro h
      exact hij (by rw [h.1, h.2.1])
    rw [if_neg hmono_false]
    have hbeta_false : ¬ (i = j ∧ a i + (p : ℕ) + (q : ℕ) < k ∧
        a 0 + d a k ≤ a i + (p : ℕ) + (q : ℕ)) := fun h => hij h.1
    rw [dif_neg hbeta_false]
    simp only [add_zero]

end ExpansionProof

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section AdmissibleMain

variable [NeZero n] (a : Fin n → ℕ)

/-- Theorem `thm:admissible-forms` (diagonal form): the space `W` of forms vanishing
on zero pairs of `F_P` is the span of the low-degree coordinate-`0` monomial forms
and the coefficient forms `β_r` with `r ≥ a_0 + d`. -/
theorem admissible_forms_eq_span
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) :
    W k n (diagForm (F := F) k n a) =
      Submodule.span F (admissibleSet (F := F) k n a) := by
  apply le_antisymm
  · intro ψ hψ
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le (a 0)) ha0
    have hmemM := monoPart_mem_span (k := k) (n := n) (a := a) ψ
    have hmemB := betaPart_mem_span (k := k) (n := n) (a := a) hk ψ
    have hsummem : monoPart (k := k) (n := n) (a := a) ψ +
        betaPart (k := k) (n := n) (a := a) hk ψ ∈
        Submodule.span F (admissibleSet (F := F) k n a) :=
      Submodule.add_mem _ hmemM hmemB
    have heq : ψ = monoPart (k := k) (n := n) (a := a) ψ +
        betaPart (k := k) (n := n) (a := a) hk ψ := by
      apply bilinForm_ext_formCoeff (k := k) (n := n)
      intro i p j q
      rw [formCoeff_add']
      exact formCoeff_expansion_eq (k := k) (n := n) (a := a)
        hmono hle ha0 hk ψ hψ i p j q
    rw [heq]
    exact hsummem
  · rw [Submodule.span_le]
    exact admissibleSet_subset_W (k := k) (n := n) (a := a) hmono hle ha0

end AdmissibleMain

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section LinearIndependence

variable [NeZero n] (a : Fin n → ℕ)

/-- The index type for the admissible generating family: low-degree monomials
plus coefficient forms `β_r` with `r ≥ a_0 + d`. -/
abbrev AdmissIndex : Type _ :=
  {p : Fin k × Fin k // (p.1 : ℕ) + (p.2 : ℕ) < d a k} ⊕
    {r : Fin k // a 0 + d a k ≤ (r : ℕ)}

/-- The admissible generating family as a function on `AdmissIndex`. -/
def admissForm : AdmissIndex (k := k) (n := n) a →
    V F k n →ₗ[F] V F k n →ₗ[F] F
  | Sum.inl p => mono (F := F) k n (0 : Fin n) p.1.1 (0 : Fin n) p.1.2
  | Sum.inr r => betaAt (F := F) k n a r.1

lemma range_admissForm :
    Set.range (admissForm (F := F) (k := k) (n := n) a) =
      admissibleSet (F := F) k n a := by
  ext φ
  constructor
  · rintro ⟨x, rfl⟩
    cases x with
    | inl p => exact Or.inl ⟨p.1.1, p.1.2, p.2, rfl⟩
    | inr r => exact Or.inr ⟨r.1, r.2, rfl⟩
  · intro hφ
    rcases hφ with ⟨p, q, hpq, rfl⟩ | ⟨r, hge, rfl⟩
    · exact ⟨Sum.inl ⟨(p, q), hpq⟩, rfl⟩
    · exact ⟨Sum.inr ⟨r, hge⟩, rfl⟩

/-- Linear independence of the admissible generating family. -/
lemma admissForm_linearIndependent (ha0 : a 0 < k) :
    LinearIndependent F (admissForm (F := F) (k := k) (n := n) a) := by
  classical
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le (a 0)) ha0
  rw [linearIndependent_iff'ₛ]
  intro t f g₀ hfg idx hidx
  let g : AdmissIndex (k := k) (n := n) a → F := fun x => f x - g₀ x
  have hsum : ∑ x ∈ t, g x • admissForm (F := F) (k := k) (n := n) a x = 0 := by
    calc ∑ x ∈ t, g x • admissForm (F := F) (k := k) (n := n) a x
        = ∑ x ∈ t, ((f x • admissForm (F := F) (k := k) (n := n) a x) -
            (g₀ x • admissForm (F := F) (k := k) (n := n) a x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp only [g]
          exact sub_smul (f x) (g₀ x) (admissForm (F := F) (k := k) (n := n) a x)
      _ = (∑ x ∈ t, f x • admissForm (F := F) (k := k) (n := n) a x) -
            (∑ x ∈ t, g₀ x • admissForm (F := F) (k := k) (n := n) a x) :=
          Finset.sum_sub_distrib
            (s := t)
            (f := fun x => f x • admissForm (F := F) (k := k) (n := n) a x)
            (g := fun x => g₀ x • admissForm (F := F) (k := k) (n := n) a x)
      _ = 0 := by
          rw [hfg]
          exact sub_self (∑ x ∈ t, g₀ x • admissForm (F := F) (k := k) (n := n) a x)
  cases idx with
  | inl pqsub =>
    rcases pqsub with ⟨⟨p0, q0⟩, hpq0⟩
    have heval : formCoeff (F := F) k n
        (∑ x ∈ t, g x • admissForm (F := F) (k := k) (n := n) a x)
        0 p0 0 q0 = 0 := by
      have h := congrArg (fun φ : V F k n →ₗ[F] V F k n →ₗ[F] F =>
        formCoeff (F := F) k n φ 0 p0 0 q0) hsum
      simpa only [formCoeff_finset_sum, formCoeff_smul', formCoeff,
        LinearMap.zero_apply] using h
    rw [formCoeff_finset_sum] at heval
    simp only [formCoeff_smul'] at heval
    have hsingle : ∀ x ∈ t, x ≠ Sum.inl ⟨(p0, q0), hpq0⟩ →
        formCoeff (F := F) k n
          (admissForm (F := F) (k := k) (n := n) a x) 0 p0 0 q0 = 0 := by
      intro x _ hxne
      cases x with
      | inl p1sub =>
        rcases p1sub with ⟨⟨p1, q1⟩, hpq1⟩
        rw [admissForm, formCoeff_mono_zero]
        simp only [↓reduceIte, mul_one]
        by_cases hp : p0 = p1
        · by_cases hq : q0 = q1
          · exfalso
            apply hxne
            have hpair : (⟨(p1, q1), hpq1⟩ : {p : Fin k × Fin k //
                (p.1 : ℕ) + (p.2 : ℕ) < d a k}) = ⟨(p0, q0), hpq0⟩ := by
              apply Subtype.ext
              apply Prod.ext
              · exact hp.symm
              · exact hq.symm
            rw [hpair]
          · simp only [hq, ↓reduceIte, mul_zero]
        · simp only [hp, ↓reduceIte, zero_mul]
      | inr r1sub =>
        rcases r1sub with ⟨r1, hr1⟩
        rw [admissForm, betaAt_std]
        simp only [↓reduceIte]
        have hne : ¬ (a 0 + (p0 : ℕ) + (q0 : ℕ) = (r1 : ℕ)) := by
          intro heq
          have hlt : a 0 + (p0 : ℕ) + (q0 : ℕ) < a 0 + d a k := by
            simpa only [Nat.add_assoc] using Nat.add_lt_add_left hpq0 (a 0)
          rw [heq] at hlt
          exact (Nat.not_lt_of_ge hr1) hlt
        simp only [hne, ↓reduceIte]
    have hown : formCoeff (F := F) k n
        (admissForm (F := F) (k := k) (n := n) a (Sum.inl ⟨(p0, q0), hpq0⟩))
        0 p0 0 q0 = 1 := by
      rw [admissForm, formCoeff_mono_zero]
      simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (s := t) (Sum.inl ⟨(p0, q0), hpq0⟩)] at heval
    · rw [hown, mul_one] at heval
      exact sub_eq_zero.mp heval
    · intro x hx hxne
      rw [hsingle x hx hxne, mul_zero]
    · intro h
      exact (h hidx).elim
  | inr rsub =>
    rcases rsub with ⟨r0, hr0⟩
    let qdeg : Fin k := ⟨(r0 : ℕ) - a 0,
      lt_of_le_of_lt (Nat.sub_le _ _) r0.isLt⟩
    have hz0 : (zeroFin hk : ℕ) = 0 := rfl
    have h0r0 : a 0 ≤ (r0 : ℕ) := le_trans (Nat.le_add_right (a 0) (d a k)) hr0
    have hd_le_deg : d a k ≤ (qdeg : ℕ) := by
      change d a k ≤ (r0 : ℕ) - a 0
      exact (Nat.le_sub_iff_add_le h0r0).mpr (by simpa only [Nat.add_comm] using hr0)
    have heval : formCoeff (F := F) k n
        (∑ x ∈ t, g x • admissForm (F := F) (k := k) (n := n) a x)
        0 (zeroFin hk) 0 qdeg = 0 := by
      have h := congrArg (fun φ : V F k n →ₗ[F] V F k n →ₗ[F] F =>
        formCoeff (F := F) k n φ 0 (zeroFin hk) 0 qdeg) hsum
      simpa only [formCoeff_finset_sum, formCoeff_smul', formCoeff,
        LinearMap.zero_apply] using h
    rw [formCoeff_finset_sum] at heval
    simp only [formCoeff_smul'] at heval
    have hsingle : ∀ x ∈ t, x ≠ Sum.inr ⟨r0, hr0⟩ →
        formCoeff (F := F) k n
          (admissForm (F := F) (k := k) (n := n) a x) 0 (zeroFin hk) 0 qdeg = 0 := by
      intro x _ hxne
      cases x with
      | inl p1sub =>
        rcases p1sub with ⟨⟨p1, q1⟩, hpq1⟩
        rw [admissForm, formCoeff_mono_zero]
        simp only [↓reduceIte, mul_one]
        by_cases hp : (zeroFin hk : Fin k) = p1
        · by_cases hq : qdeg = q1
          · exfalso
            have hpq_eq : (p1 : ℕ) + (q1 : ℕ) = (qdeg : ℕ) := by
              rw [← congrArg Fin.val hp, ← congrArg Fin.val hq]
              simp only [hz0, zero_add]
            have hge : d a k ≤ (p1 : ℕ) + (q1 : ℕ) := by
              rw [hpq_eq]; exact hd_le_deg
            exact absurd hpq1 (not_lt_of_ge hge)
          · simp only [hq, ↓reduceIte, mul_zero]
        · simp only [hp, ↓reduceIte, zero_mul]
      | inr r1sub =>
        rcases r1sub with ⟨r1, hr1⟩
        rw [admissForm, betaAt_std]
        simp only [↓reduceIte]
        have hcond : a 0 + (zeroFin hk : ℕ) + (qdeg : ℕ) = (r0 : ℕ) := by
          rw [hz0, Nat.add_zero]
          change a 0 + ((r0 : ℕ) - a 0) = (r0 : ℕ)
          exact Nat.add_sub_of_le h0r0
        have hne : ¬ (a 0 + (zeroFin hk : ℕ) + (qdeg : ℕ) = (r1 : ℕ)) := by
          intro heq
          have hrvals : (r1 : ℕ) = (r0 : ℕ) := by rw [← heq, hcond]
          have hrfin : r1 = r0 := Fin.ext hrvals
          apply hxne
          have hsub : (⟨r1, hr1⟩ : {r : Fin k // a 0 + d a k ≤ (r : ℕ)}) = ⟨r0, hr0⟩ := by
            apply Subtype.ext
            exact hrfin
          rw [hsub]
        simp only [hne, ↓reduceIte]
    have hown : formCoeff (F := F) k n
        (admissForm (F := F) (k := k) (n := n) a (Sum.inr ⟨r0, hr0⟩))
        0 (zeroFin hk) 0 qdeg = 1 := by
      rw [admissForm, betaAt_std]
      simp only [↓reduceIte]
      have hcond : a 0 + (zeroFin hk : ℕ) + (qdeg : ℕ) = (r0 : ℕ) := by
        rw [hz0, Nat.add_zero]
        change a 0 + ((r0 : ℕ) - a 0) = (r0 : ℕ)
        exact Nat.add_sub_of_le h0r0
      simp only [hcond, ↓reduceIte]
    rw [Finset.sum_eq_single (s := t) (Sum.inr ⟨r0, hr0⟩)] at heval
    · rw [hown, mul_one] at heval
      exact sub_eq_zero.mp heval
    · intro x hx hxne
      rw [hsingle x hx hxne, mul_zero]
    · intro h
      exact (h hidx).elim

end LinearIndependence

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section CardCount

variable [NeZero n] (a : Fin n → ℕ)

/-- Bijection between pairs `(p,q)` with `p+q<d` and the sigma type
`Σ_{s<d} Fin (s+1)`. -/
def monoIndexEquiv (hd : d a k ≤ k) :
    {p : Fin k × Fin k // (p.1 : ℕ) + (p.2 : ℕ) < d a k} ≃
      Sigma (fun s : Fin (d a k) => Fin ((s : ℕ) + 1)) where
  toFun p :=
    let s : Fin (d a k) := ⟨(p.1.1 : ℕ) + (p.1.2 : ℕ), p.2⟩
    ⟨s, ⟨(p.1.1 : ℕ), Nat.lt_succ_of_le (Nat.le_add_right (p.1.1 : ℕ) (p.1.2 : ℕ))⟩⟩
  invFun x :=
    let s : Fin (d a k) := x.1
    let p' : Fin ((s : ℕ) + 1) := x.2
    have hp_le_s : (p' : ℕ) ≤ (s : ℕ) := Nat.lt_succ_iff.mp p'.isLt
    have hdk : (s : ℕ) < k := lt_of_lt_of_le s.isLt hd
    have hp_lt_k : (p' : ℕ) < k := lt_of_le_of_lt hp_le_s hdk
    have hq_lt_k : (s : ℕ) - (p' : ℕ) < k := lt_of_le_of_lt (Nat.sub_le _ _) hdk
    ⟨(⟨(p' : ℕ), hp_lt_k⟩, ⟨(s : ℕ) - (p' : ℕ), hq_lt_k⟩), by
      show (p' : ℕ) + ((s : ℕ) - (p' : ℕ)) < d a k
      rw [Nat.add_sub_of_le hp_le_s]
      exact s.isLt⟩
  left_inv := by
    intro p
    rcases p with ⟨⟨p, q⟩, hpq⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      rfl
    · apply Fin.ext
      simpa only using Nat.add_sub_cancel_left (p : ℕ) (q : ℕ)
  right_inv := by
    intro x
    rcases x with ⟨s, p'⟩
    have hp_le_s : (p' : ℕ) ≤ (s : ℕ) := Nat.lt_succ_iff.mp p'.isLt
    have hs : (⟨(p' : ℕ) + ((s : ℕ) - (p' : ℕ)), by
        rw [Nat.add_sub_of_le hp_le_s]
        exact s.isLt⟩ : Fin (d a k)) = s := by
      apply Fin.ext
      exact Nat.add_sub_of_le hp_le_s
    refine Sigma.ext hs ?_
    apply (Fin.heq_ext_iff (congrArg (fun t : Fin (d a k) => (t : ℕ) + 1) hs)).mpr
    rfl

/-- Bijection between indices `r` with `a_0+d ≤ r` and `Fin (k-(a_0+d))`. -/
def betaIndexEquiv (hge : a 0 + d a k ≤ k) :
    {r : Fin k // a 0 + d a k ≤ (r : ℕ)} ≃ Fin (k - (a 0 + d a k)) where
  toFun r :=
    ⟨(r.1 : ℕ) - (a 0 + d a k), by
      have hrk : (r.1 : ℕ) < k := r.1.isLt
      have hle : a 0 + d a k ≤ (r.1 : ℕ) := r.2
      have h1 : (r.1 : ℕ) - (a 0 + d a k) + (a 0 + d a k) < k := by
        rw [Nat.sub_add_cancel hle]
        exact hrk
      rw [Nat.add_comm] at h1
      exact (Nat.lt_sub_iff_add_lt' (a := (r.1 : ℕ) - (a 0 + d a k))
        (b := a 0 + d a k) (c := k)).mpr h1⟩
  invFun x :=
    ⟨⟨a 0 + d a k + (x : ℕ), by
      have hx : (x : ℕ) < k - (a 0 + d a k) := x.isLt
      have h1 : (a 0 + d a k) + (x : ℕ) < k :=
        (Nat.lt_sub_iff_add_lt' (a := (x : ℕ)) (b := a 0 + d a k) (c := k)).mp hx
      exact h1⟩,
      Nat.le_add_right (a 0 + d a k) (x : ℕ)⟩
  left_inv := by
    intro r
    apply Subtype.ext
    apply Fin.ext
    simp only [Fin.val_mk]
    exact Nat.add_sub_of_le r.2
  right_inv := by
    intro x
    apply Fin.ext
    simp only [Fin.val_mk]
    exact Nat.add_sub_cancel_left (a 0 + d a k) (x : ℕ)

/-- Cardinality of the admissible index type: `d(d+1)/2 + (c-d) = c + binom d 2`. -/
lemma card_admissIndex (hle : ∀ i, a i ≤ k) (ha0 : a 0 < k) :
    Fintype.card (AdmissIndex (k := k) (n := n) a) =
      c a k + Nat.choose (d a k) 2 := by
  classical
  have hdk : d a k ≤ k :=
    le_trans (d_le_c (k := k) (n := n) (a := a) hle) (Nat.sub_le k (a 0))
  have hge : a 0 + d a k ≤ k := by
    have hd := d_le_c (k := k) (n := n) (a := a) hle
    have hca : c a k = k - a 0 := rfl
    have hd' : d a k ≤ k - a 0 := by simpa only [c] using hd
    have := Nat.add_le_of_le_sub (Nat.le_of_lt ha0) hd'
    simpa only [Nat.add_comm] using this
  rw [Fintype.card_sum]
  have hmono : Fintype.card {p : Fin k × Fin k // (p.1 : ℕ) + (p.2 : ℕ) < d a k} =
      d a k * (d a k + 1) / 2 := by
    rw [Fintype.card_congr (monoIndexEquiv (k := k) (n := n) (a := a) hdk)]
    rw [Fintype.card_sigma]
    have hterm : ∀ s : Fin (d a k),
        Fintype.card (Fin ((s : ℕ) + 1)) = (s : ℕ) + 1 := by
      intro s
      rw [Fintype.card_fin]
    simp only [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (d a k)]
    have hsum : ∑ i ∈ Finset.range (d a k), (i + 1) =
        ∑ i ∈ Finset.range (d a k), i + ∑ i ∈ Finset.range (d a k), (1 : ℕ) := by
      rw [← Finset.sum_add_distrib]
    rw [hsum, Finset.sum_range_id, Finset.sum_const, Finset.card_range]
    simp only [smul_eq_mul, mul_one]
    have hsplit0 : d a k * ((d a k) - 1) / 2 + d a k =
        d a k * ((d a k) + 1) / 2 := by
      cases hd0 : d a k with
      | zero => simp only [zero_mul, Nat.zero_div, Nat.zero_add]
      | succ m =>
        have hfact : (m + 1) * ((m + 1) - 1) = (m + 1) * m := by
          rw [Nat.add_sub_cancel]
        have hmul : (m + 1) * ((m + 1) + 1) = (m + 1) * m + (m + 1) * 2 := by
          ring
        rw [hfact, hmul, Nat.add_mul_div_right _ _ (by exact Nat.two_pos)]
    rw [← hsplit0]
  have hbeta : Fintype.card {r : Fin k // a 0 + d a k ≤ (r : ℕ)} =
      k - (a 0 + d a k) := by
    rw [Fintype.card_congr (betaIndexEquiv (k := k) (n := n) (a := a) hge)]
    rw [Fintype.card_fin]
  rw [hmono, hbeta]
  have hd_le_c : d a k ≤ c a k := d_le_c (k := k) (n := n) (a := a) hle
  have hsplit : d a k * ((d a k) + 1) / 2 = d a k + d a k * ((d a k) - 1) / 2 := by
    cases hd0 : d a k with
    | zero => simp only [zero_mul, Nat.zero_div, Nat.zero_add]
    | succ m =>
      have hfact : (m + 1) * ((m + 1) - 1) = (m + 1) * m := by
        rw [Nat.add_sub_cancel]
      have hmul : (m + 1) * ((m + 1) + 1) = (m + 1) * m + (m + 1) * 2 := by
        ring
      rw [hfact, hmul, Nat.add_mul_div_right _ _ (by exact Nat.two_pos)]
      rw [add_comm]
  have hbeta_eq : k - (a 0 + d a k) = c a k - d a k := by
    rw [c, Nat.sub_sub]
  rw [hsplit, hbeta_eq, Nat.choose_two_right]
  rw [add_right_comm, Nat.add_sub_of_le hd_le_c]

end CardCount

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section DimensionTheorem

variable [NeZero n] (a : Fin n → ℕ)

/-- Dimension of the space of admissible forms: `dim W = c + binom d 2`. -/
theorem finrank_W_eq
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) :
    Module.finrank F (W k n (diagForm (F := F) k n a)) =
      c a k + Nat.choose (d a k) 2 := by
  classical
  rw [admissible_forms_eq_span (k := k) (n := n) (a := a) hmono hle ha0]
  have hlin := admissForm_linearIndependent (F := F) (k := k) (n := n) (a := a) ha0
  have hcard := finrank_span_eq_card (R := F) hlin
  rw [range_admissForm] at hcard
  rw [hcard]
  exact card_admissIndex (k := k) (n := n) (a := a) hle ha0

end DimensionTheorem

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section GenericFinrank

/-- `R_k` is a free `F`-module with power basis. -/
instance instModuleFreeRk : Module.Free F (Rk F k) :=
  Module.Free.of_basis (basis (F := F) k)

/-- `R_k` is finite-dimensional over `F`. -/
instance instModuleFiniteRk : Module.Finite F (Rk F k) :=
  Module.Finite.of_basis (basis (F := F) k)

lemma finrank_Rk : Module.finrank F (Rk F k) = k := by
  rw [Module.finrank_eq_card_basis (basis (F := F) k), Fintype.card_fin]

lemma finrank_V : Module.finrank F (V F k n) = n * k := by
  rw [Module.finrank_pi_fintype (R := F)]
  simp only [finrank_Rk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

lemma finrank_tensor : Module.finrank F (V F k n ⊗[F] V F k n) = (n * k) * (n * k) := by
  rw [Module.finrank_tensorProduct, finrank_V]

/-- Linear equivalence between scalar bilinear forms on `V` and linear functionals
on `V ⊗ V`. -/
abbrev evalEquiv : (V F k n →ₗ[F] V F k n →ₗ[F] F) ≃ₗ[F]
    (V F k n ⊗[F] V F k n →ₗ[F] F) :=
  TensorProduct.lift.equiv (RingHom.id F) (V F k n) (V F k n) F

lemma evalEquiv_tmul (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F) (x y : V F k n) :
    evalEquiv k n ψ (x ⊗ₜ[F] y) = ψ x y := rfl

/-- `W` is the preimage of the dual annihilator of `Z₂`. -/
lemma W_eq_comap_dualAnnihilator (μ : V F k n →ₗ[F] V F k n →ₗ[F] Rk F k) :
    W k n μ = Submodule.comap (evalEquiv k n).toLinearMap
      (Z2Form k n μ).dualAnnihilator := by
  ext ψ
  rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  constructor
  · intro hψ z hz
    have hle : Z2Form k n μ ≤ LinearMap.ker (evalEquiv k n ψ) := by
      rw [Z2Form, Submodule.span_le]
      rintro z ⟨x, y, hxy, rfl⟩
      change evalEquiv k n ψ (x ⊗ₜ[F] y) = 0
      rw [evalEquiv_tmul]
      exact hψ x y hxy
    exact hle hz
  · intro hφ x y hxy
    have hmem : x ⊗ₜ[F] y ∈ Z2Form k n μ :=
      Submodule.subset_span ⟨x, y, hxy, rfl⟩
    have hzero := hφ (x ⊗ₜ[F] y) hmem
    change evalEquiv k n ψ (x ⊗ₜ[F] y) = 0 at hzero
    rw [evalEquiv_tmul] at hzero
    exact hzero

lemma finrank_W_eq_dualAnnihilator (μ : V F k n →ₗ[F] V F k n →ₗ[F] Rk F k) :
    Module.finrank F (W k n μ) =
      Module.finrank F ((Z2Form k n μ).dualAnnihilator) := by
  let e := evalEquiv (F := F) k n
  rw [W_eq_comap_dualAnnihilator]
  calc Module.finrank F (Submodule.comap e.toLinearMap (Z2Form k n μ).dualAnnihilator)
      = Module.finrank F (Submodule.map e.toLinearMap
          (Submodule.comap e.toLinearMap (Z2Form k n μ).dualAnnihilator)) :=
          (LinearEquiv.finrank_map_eq e _).symm
    _ = Module.finrank F ((Z2Form k n μ).dualAnnihilator) := by
          rw [Submodule.map_comap_eq_of_surjective e.surjective]

lemma finrank_Z2_add_finrank_W (μ : V F k n →ₗ[F] V F k n →ₗ[F] Rk F k) :
    Module.finrank F (Z2Form k n μ) + Module.finrank F (W k n μ) =
      Module.finrank F (V F k n ⊗[F] V F k n) := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (K := F) (V := V F k n ⊗[F] V F k n)
    (Z2Form k n μ)
  rw [← finrank_W_eq_dualAnnihilator] at h
  exact h

lemma finrank_range_add_finrank_ker (μ : V F k n →ₗ[F] V F k n →ₗ[F] Rk F k) :
    Module.finrank F (LinearMap.range (tensorLiftR k n μ)) +
      Module.finrank F (LinearMap.ker (tensorLiftR k n μ)) =
        Module.finrank F (V F k n ⊗[F] V F k n) :=
  LinearMap.finrank_range_add_finrank_ker (tensorLiftR k n μ)

end GenericFinrank

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section RangeDiag

variable [NeZero n] (a : Fin n → ℕ)

/-- The family `t^(a_0+s)` for `0 ≤ s < c`. -/
def shiftBasis {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (aa : Fin n → ℕ) (kk : ℕ) (s : Fin (c aa kk)) : Rk F kk :=
  t (F := F) kk ^ (aa 0 + (s : ℕ))

lemma shiftBasis_val_lt {n : ℕ} [NeZero n] (aa : Fin n → ℕ) (kk : ℕ)
    (s : Fin (c aa kk)) : aa 0 + (s : ℕ) < kk := by
  have hs : (s : ℕ) < kk - aa 0 := by simpa only [c] using s.isLt
  exact (Nat.lt_sub_iff_add_lt' (a := (s : ℕ)) (b := aa 0) (c := kk)).mp hs

lemma shiftBasis_linearIndependent :
    LinearIndependent F (shiftBasis (F := F) (n := n) (aa := a) (kk := k)) := by
  let f : Fin (c a k) → Fin k := fun s => ⟨a 0 + (s : ℕ),
    shiftBasis_val_lt (n := n) a k s⟩
  have hcomp : shiftBasis (F := F) (n := n) (aa := a) (kk := k) =
      (basis (F := F) k) ∘ f := by
    funext s
    rw [shiftBasis, Function.comp_apply, basis_apply]
  rw [hcomp]
  refine (basis (F := F) k).linearIndependent.comp f ?_
  intro s t hst
  apply Fin.ext
  have hv : (f s : ℕ) = (f t : ℕ) := congrArg Fin.val hst
  dsimp only [f] at hv
  exact Nat.add_left_cancel hv

/-- Coefficients below `a_0` of `F_P(x,y)` vanish when `a` is sorted. -/
lemma coeff_diagForm_eq_zero_of_lt_a0
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (x y : V F k n) (r : Fin k) (hr : (r : ℕ) < a 0) :
    coeff (F := F) k r (diagForm (F := F) k n a x y) = 0 := by
  rw [diagForm_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hcomm : x i * t (F := F) k ^ (a i) * y i =
      t (F := F) k ^ (a i) * (x i * y i) := by ring
  rw [hcomm]
  have h0i : a 0 ≤ a i := hmono 0 i (by
    change 0 ≤ i.val
    exact Nat.zero_le _)
  exact coeff_t_pow_mul_eq_zero (F := F) k (lt_of_lt_of_le hr h0i) r.isLt (x i * y i)

/-- The range of `F_P` is the span of the shifted powers `t^(a_0+s)`, `s < c`. -/
lemma range_diagForm_eq_span_shift
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) :
    LinearMap.range (tensorLiftR k n (diagForm (F := F) k n a)) =
      Submodule.span F (Set.range (shiftBasis (F := F) (n := n) (aa := a) (kk := k))) := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le (a 0)) ha0
  set S : Submodule F (Rk F k) :=
    Submodule.span F (Set.range (shiftBasis (F := F) (n := n) (aa := a) (kk := k))) with hS
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    refine TensorProduct.inductionOn z ?_ ?_
    · intro x y
      rw [tensorLiftR_tmul]
      rw [show diagForm (F := F) k n a x y =
          ∑ r : Fin k, coeff (F := F) k r (diagForm (F := F) k n a x y) •
            t (F := F) k ^ (r : ℕ) from (sum_coeff_t (F := F) k _).symm]
      refine Submodule.sum_mem _ fun r _ => ?_
      by_cases hr : (r : ℕ) < a 0
      · rw [coeff_diagForm_eq_zero_of_lt_a0 (k := k) (n := n) (a := a)
          hmono hle x y r hr, zero_smul]
        exact S.zero_mem
      · have hge : a 0 ≤ (r : ℕ) := Nat.le_of_not_lt hr
        have hs_lt_c : (r : ℕ) - a 0 < c a k := by
          have hrk : (r : ℕ) < k := r.isLt
          have h1 : a 0 + ((r : ℕ) - a 0) = (r : ℕ) := Nat.add_sub_of_le hge
          exact (Nat.lt_sub_iff_add_lt' (a := (r : ℕ) - a 0) (b := a 0) (c := k)).mpr
            (by rwa [h1])
        let s : Fin (c a k) := ⟨(r : ℕ) - a 0, hs_lt_c⟩
        have hpow : t (F := F) k ^ (r : ℕ) =
            shiftBasis (F := F) (n := n) (aa := a) (kk := k) s := by
          rw [shiftBasis]
          congr 1
          dsimp only [s]
          exact (Nat.add_sub_of_le hge).symm
        rw [hpow]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    · intro z₁ z₂ h₁ h₂
      rw [map_add]
      exact S.add_mem h₁ h₂
  · rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    let q : Fin k := ⟨(s : ℕ), lt_of_lt_of_le s.isLt (Nat.sub_le k (a 0))⟩
    refine ⟨std (F := F) k n 0 (zeroFin hk) ⊗ₜ[F] std (F := F) k n 0 q, ?_⟩
    rw [tensorLiftR_tmul, diagForm_std]
    rw [if_pos rfl]
    rw [shiftBasis]
    congr 1

/-- The range of `F_P` has dimension `c = k - a_0`. -/
lemma finrank_range_diagForm
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) :
    Module.finrank F (LinearMap.range (tensorLiftR k n (diagForm (F := F) k n a))) =
      c a k := by
  classical
  rw [range_diagForm_eq_span_shift (k := k) (n := n) (a := a) hmono hle ha0]
  have hlin := shiftBasis_linearIndependent (F := F) (k := k) (n := n) (a := a)
  have hcard := finrank_span_eq_card (R := F) hlin
  rw [hcard, Fintype.card_fin]

end RangeDiag

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section DefectCriterion

variable [NeZero n] (a : Fin n → ℕ)

/-- The reduced defect `δ = dim ker F̃_P - dim Z₂(F_P)`. -/
noncomputable def defectDiag : ℕ :=
  Module.finrank F (LinearMap.ker (tensorLiftR k n (diagForm (F := F) k n a))) -
    Module.finrank F (Z2Form k n (diagForm (F := F) k n a))

lemma range_diagForm_add_ker_finrank (x y : Rk F k)
    (hx : x ∈ LinearMap.range (tensorLiftR k n (diagForm (F := F) k n a)))
    (hy : y ∈ LinearMap.range (tensorLiftR k n (diagForm (F := F) k n a))) :
    x + y ∈ LinearMap.range (tensorLiftR k n (diagForm (F := F) k n a)) :=
  Submodule.add_mem _ hx hy

lemma Z2Form_le_ker (μ : V F k n →ₗ[F] V F k n →ₗ[F] Rk F k) :
    Z2Form k n μ ≤ LinearMap.ker (tensorLiftR k n μ) := by
  rw [Z2Form, Submodule.span_le]
  rintro z ⟨x, y, hxy, rfl⟩
  change tensorLiftR k n μ (x ⊗ₜ[F] y) = 0
  rw [tensorLiftR_tmul]
  exact hxy

/-- Theorem `thm:truncated-criterion` (1): the reduced defect is `binom d 2`. -/
theorem defectDiag_eq
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) :
    defectDiag (F := F) k n a = Nat.choose (d a k) 2 := by
  classical
  let μ := diagForm (F := F) k n a
  let E := V F k n ⊗[F] V F k n
  let z := Module.finrank F (Z2Form k n μ)
  let kk := Module.finrank F (LinearMap.ker (tensorLiftR k n μ))
  let rr := Module.finrank F (LinearMap.range (tensorLiftR k n μ))
  let w := Module.finrank F (W k n μ)
  have hZW : z + w = Module.finrank F E :=
    finrank_Z2_add_finrank_W (k := k) (n := n) μ
  have hRK : rr + kk = Module.finrank F E :=
    finrank_range_add_finrank_ker (k := k) (n := n) μ
  have hw : w = c a k + Nat.choose (d a k) 2 :=
    finrank_W_eq (k := k) (n := n) (a := a) hmono hle ha0
  have hr : rr = c a k :=
    finrank_range_diagForm (k := k) (n := n) (a := a) hmono hle ha0
  have hE1 : z + (c a k + Nat.choose (d a k) 2) = Module.finrank F E := by
    rw [← hw]
    exact hZW
  have hE2 : c a k + kk = Module.finrank F E := by
    rw [hr] at hRK
    exact hRK
  have hEq : c a k + kk = c a k + (z + Nat.choose (d a k) 2) := by
    calc c a k + kk = Module.finrank F E := hE2
      _ = z + (c a k + Nat.choose (d a k) 2) := hE1.symm
      _ = c a k + (z + Nat.choose (d a k) 2) := by ac_rfl
  have hk_eq : kk = z + Nat.choose (d a k) 2 := Nat.add_left_cancel hEq
  change kk - z = Nat.choose (d a k) 2
  rw [hk_eq, Nat.add_sub_cancel_left]

/-- Theorem `thm:truncated-criterion` (3), reduced form: `ker F̃_P = Z₂(F_P)`
if and only if the gap `d` is at most `1`. -/
theorem ker_tensorLift_diagForm_eq_Z2_iff
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) :
    LinearMap.ker (tensorLiftR k n (diagForm (F := F) k n a)) =
      Z2Form k n (diagForm (F := F) k n a) ↔ d a k ≤ 1 := by
  classical
  let μ := diagForm (F := F) k n a
  have hleZ := Z2Form_le_ker (k := k) (n := n) (μ := μ)
  have hdef := defectDiag_eq (F := F) (k := k) (n := n) (a := a) hmono hle ha0
  have hfinle : Module.finrank F (Z2Form k n μ) ≤
      Module.finrank F (LinearMap.ker (tensorLiftR k n μ)) :=
    Submodule.finrank_mono hleZ
  constructor
  · intro heq
    have hsub : defectDiag (F := F) k n a = 0 := by
      change Module.finrank F (LinearMap.ker (tensorLiftR k n μ)) -
        Module.finrank F (Z2Form k n μ) = 0
      rw [heq, Nat.sub_self]
    rw [hdef] at hsub
    have hlt : d a k < 2 := (Nat.choose_eq_zero_iff (n := d a k) (k := 2)).mp hsub
    exact Nat.lt_succ_iff.mp (by simpa only [Nat.succ_eq_add_one] using hlt)
  · intro hd
    have hchoose : Nat.choose (d a k) 2 = 0 := by
      apply Nat.choose_eq_zero_of_lt
      exact Nat.lt_succ_iff.mpr (by simpa only [Nat.succ_eq_add_one] using hd)
    have hzero : Module.finrank F (LinearMap.ker (tensorLiftR k n μ)) -
        Module.finrank F (Z2Form k n μ) = 0 := by
      change defectDiag (F := F) k n a = 0
      rw [hdef, hchoose]
    have hfin : Module.finrank F (LinearMap.ker (tensorLiftR k n μ)) =
        Module.finrank F (Z2Form k n μ) := by
      have hkz : Module.finrank F (LinearMap.ker (tensorLiftR k n μ)) ≤
          Module.finrank F (Z2Form k n μ) := Nat.sub_eq_zero_iff_le.mp hzero
      exact le_antisymm hkz hfinle
    exact (Submodule.eq_of_le_of_finrank_eq hleZ hfin.symm).symm

end DefectCriterion

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section BalancedCriterion

variable [NeZero n] (a : Fin n → ℕ)

/-- Row action `u ↦ u P Y` for diagonal `P = diag(t^{a_i})`. -/
def rowMulDiag (u : V F k n) (Y : Fin n → Fin n → Rk F k) : V F k n :=
  fun l => ∑ j : Fin n, u j * t (F := F) k ^ (a j) * Y j l

/-- Column action `v ↦ Y P v` for diagonal `P = diag(t^{a_i})`. -/
def diagMulCol (Y : Fin n → Fin n → Rk F k) (v : V F k n) : V F k n :=
  fun j => ∑ l : Fin n, Y j l * t (F := F) k ^ (a l) * v l

/-- The balance identity for a scalar bilinear form with respect to the diagonal sandwich
form `P = diag(t^{a_i})`. -/
def IsBalancedDiag (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F) : Prop :=
  ∀ (u v : V F k n) (Y : Fin n → Fin n → Rk F k),
    ψ (rowMulDiag (F := F) k n a u Y) v = ψ u (diagMulCol (F := F) k n a Y v)

/-- The diagonal sandwich form satisfies the balance identity identically. -/
lemma diagForm_balance_identity (u v : V F k n) (Y : Fin n → Fin n → Rk F k) :
    diagForm (F := F) k n a (rowMulDiag (F := F) k n a u Y) v =
      diagForm (F := F) k n a u (diagMulCol (F := F) k n a Y v) := by
  rw [diagForm_apply, diagForm_apply]
  conv_lhs =>
    enter [2, i]
    rw [rowMulDiag]
  conv_rhs =>
    enter [2, j]
    rw [diagMulCol]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Every coefficient form `β_r` is balanced. -/
lemma betaAt_isBalancedDiag (r : Fin k) :
    IsBalancedDiag (F := F) k n a (betaAt (F := F) k n a r) := by
  intro u v Y
  rw [betaAt_apply, betaAt_apply]
  rw [diagForm_balance_identity (F := F) k n a u v Y]

end BalancedCriterion

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section BalancedEval

variable [NeZero n] (a : Fin n → ℕ)

/-- The elementary matrix with a single entry `r` at `(i,j)`. -/
def matUnit (i j : Fin n) (r : Rk F k) : Fin n → Fin n → Rk F k :=
  fun x y => if x = i ∧ y = j then r else 0

lemma rowMulDiag_matUnit (u : V F k n) (i j : Fin n) (r : Rk F k) (l : Fin n) :
    rowMulDiag (F := F) k n a u (matUnit (F := F) k n i j r) l =
      if l = j then u i * t (F := F) k ^ (a i) * r else 0 := by
  rw [rowMulDiag]
  by_cases hlj : l = j
  · rw [if_pos hlj]
    rw [Finset.sum_eq_single i]
    · simp only [matUnit, hlj, and_true, ↓reduceIte]
    · intro x _ hxi
      have hne : ¬ (x = i ∧ l = j) := fun h => hxi h.1
      simp only [matUnit, hne, ↓reduceIte, mul_zero]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  · rw [if_neg hlj]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : ¬ (x = i ∧ l = j) := fun h => hlj h.2
    simp only [matUnit, hne, ↓reduceIte, mul_zero]

lemma diagMulCol_matUnit (v : V F k n)
    (i j : Fin n) (r : Rk F k) (x : Fin n) :
    diagMulCol (F := F) k n a (matUnit (F := F) k n i j r) v x =
      if x = i then r * t (F := F) k ^ (a j) * v j else 0 := by
  rw [diagMulCol]
  by_cases hxi : x = i
  · rw [if_pos hxi]
    rw [Finset.sum_eq_single j]
    · simp only [matUnit, hxi, true_and, ↓reduceIte]
    · intro l _ hlj
      have hne : ¬ (x = i ∧ l = j) := fun h => hlj h.2
      simp only [matUnit, hne, ↓reduceIte, zero_mul]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  · rw [if_neg hxi]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hne : ¬ (x = i ∧ l = j) := fun h => hxi h.1
    simp only [matUnit, hne, ↓reduceIte, zero_mul]

lemma coeff_zero_mul (hk : 0 < k) (z w : Rk F k) :
    coeff (F := F) k (zeroFin hk) (z * w) =
      coeff (F := F) k (zeroFin hk) z * coeff (F := F) k (zeroFin hk) w := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (zeroFin hk)]
  · rw [Finset.sum_eq_single (zeroFin hk)]
    · have hsum : (zeroFin hk : ℕ) + (zeroFin hk : ℕ) = (zeroFin hk : ℕ) := rfl
      simp only [hsum, ↓reduceIte]
    · intro j _ hjne
      have hne : ¬ ((zeroFin hk : ℕ) + (j : ℕ) = (zeroFin hk : ℕ)) := by
        intro hEq
        apply hjne
        apply Fin.ext
        have hj0 : (j : ℕ) = 0 := Nat.eq_zero_of_add_eq_zero_left (by simpa only [zeroFin_val] using hEq)
        simpa only [zeroFin_val] using hj0
      simp only [hne, ↓reduceIte]
    · intro h
      exact (h (Finset.mem_univ (zeroFin hk))).elim
  · intro i _ hine
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : ¬ ((i : ℕ) + (j : ℕ) = (zeroFin hk : ℕ)) := by
      intro hEq
      have hEq' : (i : ℕ) + (j : ℕ) = 0 := by simpa only [zeroFin_val] using hEq
      have hi0 : (i : ℕ) = 0 := Nat.eq_zero_of_add_eq_zero_right hEq'
      apply hine
      apply Fin.ext
      simpa only [zeroFin_val] using hi0
    simp only [hne, ↓reduceIte]
  · intro h
    exact (h (Finset.mem_univ (zeroFin hk))).elim

end BalancedEval

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section MonoBalance

variable [NeZero n] (a : Fin n → ℕ)

@[simp]
lemma mono_zero_apply (p q : Fin k) (x y : V F k n) :
    mono (F := F) k n (0 : Fin n) p (0 : Fin n) q x y =
      coeff (F := F) k p (x 0) * coeff (F := F) k q (y 0) := by
  rw [mono_apply, coord_apply, coord_apply]

lemma rowMulDiag_matUnit00_zero (u : V F k n) (r : Rk F k) :
    rowMulDiag (F := F) k n a u (matUnit (F := F) k n 0 0 r) 0 =
      u 0 * t (F := F) k ^ (a 0) * r := by
  rw [rowMulDiag_matUnit]
  exact if_pos rfl

lemma diagMulCol_matUnit00_zero (v : V F k n) (r : Rk F k) :
    diagMulCol (F := F) k n a (matUnit (F := F) k n 0 0 r) v 0 =
      r * t (F := F) k ^ (a 0) * v 0 := by
  rw [diagMulCol_matUnit]
  exact if_pos rfl

lemma coeff_one (hk : 0 < k) (i : Fin k) :
    coeff (F := F) k i (1 : Rk F k) = if (i : ℕ) = 0 then 1 else 0 := by
  rw [show (1 : Rk F k) = t (F := F) k ^ 0 from (pow_zero _).symm]
  exact coeff_t_pow_eq (F := F) k 0 hk i

/-- When `a_0 = 0` and all other `a_j > 0`, the constant coefficient of the row
action is the product of constant coefficients. -/
lemma coeff_zero_rowMulDiag_of_a0_zero (hk : 0 < k) (ha0 : a 0 = 0)
    (hpos : ∀ j : Fin n, j ≠ 0 → 0 < a j)
    (u : V F k n) (Y : Fin n → Fin n → Rk F k) :
    coeff (F := F) k (zeroFin hk) (rowMulDiag (F := F) k n a u Y 0) =
      coeff (F := F) k (zeroFin hk) (u 0) *
        coeff (F := F) k (zeroFin hk) (Y 0 0) := by
  rw [rowMulDiag, map_sum]
  rw [Finset.sum_eq_single (0 : Fin n)]
  · have hcomm : u 0 * t (F := F) k ^ (a 0) * Y 0 0 = u 0 * Y 0 0 := by
      rw [ha0, pow_zero, mul_one]
    rw [hcomm, coeff_zero_mul (F := F) k hk]
  · intro j _ hj0
    have hcomm : u j * t (F := F) k ^ (a j) * Y j 0 =
        t (F := F) k ^ (a j) * (u j * Y j 0) := by ring
    rw [hcomm]
    exact coeff_t_pow_mul_eq_zero (F := F) k (hpos j hj0) hk (u j * Y j 0)
  · intro h
    exact (h (Finset.mem_univ (0 : Fin n))).elim

/-- Symmetric statement for the column action. -/
lemma coeff_zero_diagMulCol_of_a0_zero (hk : 0 < k) (ha0 : a 0 = 0)
    (hpos : ∀ j : Fin n, j ≠ 0 → 0 < a j)
    (Y : Fin n → Fin n → Rk F k) (v : V F k n) :
    coeff (F := F) k (zeroFin hk) (diagMulCol (F := F) k n a Y v 0) =
      coeff (F := F) k (zeroFin hk) (Y 0 0) *
        coeff (F := F) k (zeroFin hk) (v 0) := by
  rw [diagMulCol, map_sum]
  rw [Finset.sum_eq_single (0 : Fin n)]
  · have hcomm : Y 0 0 * t (F := F) k ^ (a 0) * v 0 = Y 0 0 * v 0 := by
      rw [ha0, pow_zero, mul_one]
    rw [hcomm, coeff_zero_mul (F := F) k hk]
  · intro l _ hl0
    have hcomm : Y 0 l * t (F := F) k ^ (a l) * v l =
        t (F := F) k ^ (a l) * (Y 0 l * v l) := by ring
    rw [hcomm]
    exact coeff_t_pow_mul_eq_zero (F := F) k (hpos l hl0) hk (Y 0 l * v l)
  · intro h
    exact (h (Finset.mem_univ (0 : Fin n))).elim

/-- If every `a_j > r`, then the coefficient at `r` of the row action vanishes. -/
lemma coeff_rowMulDiag_eq_zero_of_lt (hk : 0 < k) (r : Fin k)
    (hu : ∀ j : Fin n, (r : ℕ) < a j)
    (u : V F k n) (Y : Fin n → Fin n → Rk F k) :
    coeff (F := F) k r (rowMulDiag (F := F) k n a u Y 0) = 0 := by
  rw [rowMulDiag, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hcomm : u j * t (F := F) k ^ (a j) * Y j 0 =
      t (F := F) k ^ (a j) * (u j * Y j 0) := by ring
  rw [hcomm]
  exact coeff_t_pow_mul_eq_zero (F := F) k (hu j) r.isLt (u j * Y j 0)

/-- Symmetric statement for the column action. -/
lemma coeff_diagMulCol_eq_zero_of_lt (hk : 0 < k) (r : Fin k)
    (hv : ∀ l : Fin n, (r : ℕ) < a l)
    (Y : Fin n → Fin n → Rk F k) (v : V F k n) :
    coeff (F := F) k r (diagMulCol (F := F) k n a Y v 0) = 0 := by
  rw [diagMulCol, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hcomm : Y 0 l * t (F := F) k ^ (a l) * v l =
      t (F := F) k ^ (a l) * (Y 0 l * v l) := by ring
  rw [hcomm]
  exact coeff_t_pow_mul_eq_zero (F := F) k (hv l) r.isLt (Y 0 l * v l)

end MonoBalance

end MunnTruncated
end Zpd

namespace Zpd
namespace MunnTruncated

variable {F : Type*} [Field F] (k n : ℕ)

section MonoCriterion

variable [NeZero n] (a : Fin n → ℕ)

/-- The balanced scalar bilinear forms form a linear subspace. -/
def balancedDiagSubmodule :
    Submodule F (V F k n →ₗ[F] V F k n →ₗ[F] F) where
  carrier := {ψ | IsBalancedDiag (F := F) k n a ψ}
  add_mem' := by
    intro ψ₁ ψ₂ h₁ h₂ u v Y
    simp only [LinearMap.add_apply]
    rw [h₁ u v Y, h₂ u v Y]
  zero_mem' := by
    intro u v Y
    simp only [LinearMap.zero_apply]
  smul_mem' := by
    intro c ψ hψ u v Y
    simp only [LinearMap.smul_apply, smul_eq_mul, hψ u v Y]

@[simp]
lemma mem_balancedDiagSubmodule {ψ : V F k n →ₗ[F] V F k n →ₗ[F] F} :
    ψ ∈ balancedDiagSubmodule (F := F) k n a ↔ IsBalancedDiag (F := F) k n a ψ := Iff.rfl

/-- Specialization of the balance identity for the monomial form `x_{0,p} y_{0,q}`
to the matrix unit `Y = E_{00} y`. -/
lemma mono_zero_balance_matUnit00
    (p q : Fin k)
    (hbal : IsBalancedDiag (F := F) k n a
      (mono (F := F) k n (0 : Fin n) p (0 : Fin n) q))
    (u v : V F k n) (y : Rk F k) :
    coeff (F := F) k p (u 0 * t (F := F) k ^ (a 0) * y) * coeff (F := F) k q (v 0) =
      coeff (F := F) k p (u 0) * coeff (F := F) k q (y * t (F := F) k ^ (a 0) * v 0) := by
  have h := hbal u v (matUnit (F := F) k n 0 0 y)
  rw [mono_zero_apply, mono_zero_apply, rowMulDiag_matUnit00_zero,
    diagMulCol_matUnit00_zero] at h
  exact h

/-- Monomial test for the balance identity: for `p+q<d`, the monomial form
`x_{0,p}y_{0,q}` is balanced exactly in the two characteristic cases described in the paper. -/
lemma mono_zero_isBalanced_iff
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) (p q : Fin k) (hpq : (p : ℕ) + (q : ℕ) < d a k) :
    IsBalancedDiag (F := F) k n a (mono (F := F) k n (0 : Fin n) p (0 : Fin n) q) ↔
      (a 0 = 0 ∧ (p : ℕ) = 0 ∧ (q : ℕ) = 0) ∨
        (0 < a 0 ∧ (p : ℕ) < a 0 ∧ (q : ℕ) < a 0) := by
  classical
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le (a 0)) ha0
  have hdc : d a k ≤ c a k := d_le_c (k := k) (n := n) (a := a) hle
  have hpk : (p : ℕ) < k :=
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_right (p : ℕ) (q : ℕ)) hpq)
      (le_trans hdc (Nat.sub_le k (a 0)))
  have hqk : (q : ℕ) < k :=
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_left (q : ℕ) (p : ℕ)) hpq)
      (le_trans hdc (Nat.sub_le k (a 0)))
  have hpqk : (p : ℕ) + (q : ℕ) < k :=
    lt_of_lt_of_le hpq (le_trans hdc (Nat.sub_le k (a 0)))
  constructor
  · intro hbal
    have hid : ∀ (x z y : Rk F k),
        coeff (F := F) k p (x * t (F := F) k ^ (a 0) * y) * coeff (F := F) k q z =
          coeff (F := F) k p x * coeff (F := F) k q (y * t (F := F) k ^ (a 0) * z) := by
      intro x z y
      have h := mono_zero_balance_matUnit00 (F := F) k n a p q hbal
        (Pi.single (0 : Fin n) x) (Pi.single (0 : Fin n) z) y
      simpa only [Pi.single_eq_same] using h
    by_cases ha0z : a 0 = 0
    · left
      have hpval : (p : ℕ) = 0 := by
        -- `p > 0` contradicts the identity with `x = 1`, `z = t^q`, `y = t^p`
        by_contra hpne
        have hpgt : 0 < (p : ℕ) := Nat.pos_of_ne_zero hpne
        have h := hid 1 (t (F := F) k ^ (q : ℕ)) (t (F := F) k ^ (p : ℕ))
        rw [ha0z] at h
        simp only [pow_zero, one_mul, mul_one] at h
        rw [← pow_add] at h
        rw [coeff_t_pow (F := F) k p, coeff_t_pow (F := F) k q,
          coeff_one (F := F) k hk p,
          coeff_t_pow_eq (F := F) k ((p : ℕ) + (q : ℕ)) hpqk q] at h
        have hne : ¬ ((q : ℕ) = (p : ℕ) + (q : ℕ)) := by
          intro heq
          have hlt : (q : ℕ) < (p : ℕ) + (q : ℕ) := Nat.lt_add_of_pos_left hpgt
          rw [← heq] at hlt
          exact lt_irrefl _ hlt
        rw [if_neg hpne, if_neg hne] at h
        simp only [mul_one, zero_mul] at h
        exact one_ne_zero h
      refine ⟨ha0z, hpval, ?_⟩
      -- if `p = 0` and `q > 0`, take `x = 1`, `z = t^(q-1)`, `y = t`
      by_contra hqne
      have hqgt : 0 < (q : ℕ) := Nat.pos_of_ne_zero hqne
      have hpz : p = zeroFin hk := Fin.ext (by simpa only [zeroFin_val] using hpval)
      have hk1 : 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt hqgt) hqk
      have hqm : (q : ℕ) - 1 < k := lt_of_le_of_lt (Nat.sub_le _ _) hqk
      have h := hid 1 (t (F := F) k ^ ((q : ℕ) - 1)) (t (F := F) k ^ 1)
      rw [ha0z] at h
      simp only [pow_zero, one_mul, mul_one] at h
      rw [hpz] at h
      rw [coeff_t_pow_eq (F := F) k 1 hk1 (zeroFin hk),
        coeff_one (F := F) k hk (zeroFin hk),
        coeff_t_pow_eq (F := F) k ((q : ℕ) - 1) hqm q] at h
      rw [← pow_add] at h
      rw [Nat.add_sub_of_le (Nat.succ_le_of_lt hqgt), coeff_t_pow (F := F) k q] at h
      have hlt : (q : ℕ) - 1 < (q : ℕ) :=
        Nat.sub_lt_self Nat.one_pos (Nat.succ_le_of_lt hqgt)
      have hne1 : ¬ ((zeroFin hk : ℕ) = 1) := by
        simp only [zeroFin_val]
        exact Nat.zero_ne_one
      have hne2 : ¬ ((q : ℕ) = (q : ℕ) - 1) := by
        intro heq
        exact absurd heq.symm (Nat.ne_of_lt hlt)
      rw [if_neg hne1, if_neg hne2] at h
      simp only [zeroFin_val, ↓reduceIte, mul_one, zero_mul] at h
      exact zero_ne_one h
    · right
      have ha0pos : 0 < a 0 := Nat.pos_of_ne_zero ha0z
      refine ⟨ha0pos, ?_, ?_⟩
      · -- if `p ≥ a_0`, take `x = t^(p-a_0)`, `z = t^q`, `y = 1`
        by_contra hplt
        have hpa : a 0 ≤ (p : ℕ) := Nat.le_of_not_lt hplt
        have hpm : (p : ℕ) - a 0 < k := lt_of_le_of_lt (Nat.sub_le _ _) hpk
        have h := hid (t (F := F) k ^ ((p : ℕ) - a 0)) (t (F := F) k ^ (q : ℕ)) 1
        simp only [mul_one, one_mul] at h
        rw [← pow_add, ← pow_add] at h
        rw [Nat.sub_add_cancel hpa] at h
        rw [coeff_t_pow (F := F) k p, coeff_t_pow (F := F) k q,
          coeff_t_pow_eq (F := F) k ((p : ℕ) - a 0) hpm p] at h
        have hlt : (p : ℕ) - a 0 < (p : ℕ) := Nat.sub_lt_self ha0pos hpa
        have hne : ¬ ((p : ℕ) = (p : ℕ) - a 0) := by
          intro heq
          exact absurd heq.symm (Nat.ne_of_lt hlt)
        rw [if_neg hne] at h
        simp only [mul_one, zero_mul] at h
        exact one_ne_zero h
      · -- if `q ≥ a_0`, take `x = t^p`, `z = t^(q-a_0)`, `y = 1`
        by_contra hqlt
        have hqa : a 0 ≤ (q : ℕ) := Nat.le_of_not_lt hqlt
        have hqm : (q : ℕ) - a 0 < k := lt_of_le_of_lt (Nat.sub_le _ _) hqk
        have h := hid (t (F := F) k ^ (p : ℕ)) (t (F := F) k ^ ((q : ℕ) - a 0)) 1
        simp only [mul_one, one_mul] at h
        rw [coeff_t_pow_eq (F := F) k ((q : ℕ) - a 0) hqm q] at h
        have hlt : (q : ℕ) - a 0 < (q : ℕ) := Nat.sub_lt_self ha0pos hqa
        have hne : ¬ ((q : ℕ) = (q : ℕ) - a 0) := by
          intro heq
          exact absurd heq.symm (Nat.ne_of_lt hlt)
        rw [if_neg hne] at h
        rw [← pow_add, ← pow_add] at h
        rw [Nat.add_sub_of_le hqa] at h
        rw [coeff_t_pow (F := F) k p, coeff_t_pow (F := F) k q] at h
        simp only [mul_zero, mul_one] at h
        exact zero_ne_one h
  · rintro (⟨ha0z, hpval, hqval⟩ | ⟨ha0pos, hplt, hqlt⟩)
    · -- case `a_0 = 0`, `p = q = 0`
      have hpz : p = zeroFin hk := Fin.ext (by simpa only [zeroFin_val] using hpval)
      have hqz : q = zeroFin hk := Fin.ext (by simpa only [zeroFin_val] using hqval)
      have hdpos : 0 < d a k := by
        have h := hpq
        rw [hpval, hqval] at h
        simpa only [Nat.zero_add] using h
      have hpos : ∀ j : Fin n, j ≠ 0 → 0 < a j := by
        intro j hj
        have hdj := d_le_a_sub (k := k) (n := n) (a := a) hmono hle j hj
        rw [ha0z, Nat.sub_zero] at hdj
        exact lt_of_lt_of_le hdpos hdj
      intro u v Y
      rw [mono_zero_apply, mono_zero_apply, hpz, hqz,
        coeff_zero_rowMulDiag_of_a0_zero (F := F) k n a hk ha0z hpos u Y,
        coeff_zero_diagMulCol_of_a0_zero (F := F) k n a hk ha0z hpos Y v]
      ring
    · -- case `a_0 > 0`, `p, q < a_0`
      intro u v Y
      rw [mono_zero_apply, mono_zero_apply]
      have hu : ∀ j : Fin n, (p : ℕ) < a j := by
        intro j
        exact lt_of_lt_of_le hplt
          (hmono 0 j (by change 0 ≤ j.val; exact Nat.zero_le _))
      have hv : ∀ l : Fin n, (q : ℕ) < a l := by
        intro l
        exact lt_of_lt_of_le hqlt
          (hmono 0 l (by change 0 ≤ l.val; exact Nat.zero_le _))
      rw [coeff_rowMulDiag_eq_zero_of_lt (F := F) k n a hk p hu u Y,
        coeff_diagMulCol_eq_zero_of_lt (F := F) k n a hk q hv Y v]
      simp only [zero_mul, mul_zero]

end MonoCriterion

section ZpbTheorem

variable [NeZero n] (a : Fin n → ℕ)

/-- If every admissible monomial form is balanced, then every form in `W` is balanced
(using the span description of `W`). -/
lemma balanced_of_mem_W_of_mono_balanced
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k)
    (hmonobal : ∀ p q : Fin k, (p : ℕ) + (q : ℕ) < d a k →
      IsBalancedDiag (F := F) k n a (mono (F := F) k n (0 : Fin n) p (0 : Fin n) q))
    (ψ : V F k n →ₗ[F] V F k n →ₗ[F] F) (hψ : ψ ∈ W k n (diagForm (F := F) k n a)) :
    IsBalancedDiag (F := F) k n a ψ := by
  rw [admissible_forms_eq_span (k := k) (n := n) (a := a) hmono hle ha0] at hψ
  have hle_span : Submodule.span F (admissibleSet (F := F) k n a) ≤
      balancedDiagSubmodule (F := F) k n a := by
    rw [Submodule.span_le]
    rintro φ (⟨p, q, hpq, rfl⟩ | ⟨r, _, rfl⟩)
    · exact hmonobal p q hpq
    · exact betaAt_isBalancedDiag (F := F) k n a r
  exact hle_span hψ

/-- Theorem `thm:truncated-zpb`, first part: if `d ≤ 1`, every form in `W` is balanced. -/
theorem truncated_zpb_of_le_one
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) (hd : d a k ≤ 1) :
    ∀ ψ ∈ W k n (diagForm (F := F) k n a), IsBalancedDiag (F := F) k n a ψ := by
  refine balanced_of_mem_W_of_mono_balanced (F := F) k n a hmono hle ha0 ?_
  intro p q hpq
  rw [mono_zero_isBalanced_iff (F := F) k n a hmono hle ha0 p q hpq]
  have hsum0 : (p : ℕ) + (q : ℕ) = 0 :=
    Nat.lt_one_iff.mp (lt_of_lt_of_le hpq hd)
  have hp0 : (p : ℕ) = 0 := (Nat.add_eq_zero.mp hsum0).1
  have hq0 : (q : ℕ) = 0 := (Nat.add_eq_zero.mp hsum0).2
  by_cases h0 : a 0 = 0
  · exact Or.inl ⟨h0, hp0, hq0⟩
  · exact Or.inr ⟨Nat.pos_of_ne_zero h0, by rw [hp0]; exact Nat.pos_of_ne_zero h0,
      by rw [hq0]; exact Nat.pos_of_ne_zero h0⟩

/-- Theorem `thm:truncated-zpb`, second part: for `d ≥ 2`, every form in `W` is balanced
if and only if `a_0 ≥ 1` and `d ≤ a_0`. -/
theorem truncated_zpb_iff
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) (hd : 2 ≤ d a k) :
    (∀ ψ ∈ W k n (diagForm (F := F) k n a), IsBalancedDiag (F := F) k n a ψ) ↔
      (1 ≤ a 0 ∧ d a k ≤ a 0) := by
  classical
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le (a 0)) ha0
  have hdc : d a k ≤ c a k := d_le_c (k := k) (n := n) (a := a) hle
  have hdk : d a k ≤ k := le_trans hdc (Nat.sub_le k (a 0))
  have hk1 : 1 < k := lt_of_lt_of_le (Nat.lt_succ_self 1) (le_trans hd hdk)
  constructor
  · intro hall
    have h1 : 1 ≤ a 0 := by
      by_contra hnot
      have h0 : a 0 = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hnot)
      let p1 : Fin k := ⟨1, hk1⟩
      let q0 : Fin k := zeroFin hk
      have hpq1 : (p1 : ℕ) + (q0 : ℕ) < d a k := by
        change 1 + 0 < d a k
        rw [Nat.add_zero]
        exact lt_of_lt_of_le (Nat.lt_succ_self 1) hd
      have hmem : mono (F := F) k n (0 : Fin n) p1 (0 : Fin n) q0 ∈
          W k n (diagForm (F := F) k n a) :=
        mono_zero_mem_W (F := F) k n a hmono hle ha0 p1 q0 hpq1
      have hbal := hall _ hmem
      rw [mono_zero_isBalanced_iff (F := F) k n a hmono hle ha0 p1 q0 hpq1] at hbal
      rcases hbal with ⟨_, hpz, _⟩ | ⟨hpos, _, _⟩
      · exact Nat.one_ne_zero hpz
      · rw [h0] at hpos
        exact Nat.lt_irrefl 0 hpos
    refine ⟨h1, ?_⟩
    by_contra hnot
    have hgt : a 0 < d a k := Nat.lt_of_not_le hnot
    have ha0pos : 0 < a 0 := lt_of_lt_of_le Nat.zero_lt_one h1
    let pa : Fin k := ⟨a 0, ha0⟩
    let q0 : Fin k := zeroFin hk
    have hpq : (pa : ℕ) + (q0 : ℕ) < d a k := by
      change a 0 + 0 < d a k
      rw [Nat.add_zero]
      exact hgt
    have hmem : mono (F := F) k n (0 : Fin n) pa (0 : Fin n) q0 ∈
        W k n (diagForm (F := F) k n a) :=
      mono_zero_mem_W (F := F) k n a hmono hle ha0 pa q0 hpq
    have hbal := hall _ hmem
    rw [mono_zero_isBalanced_iff (F := F) k n a hmono hle ha0 pa q0 hpq] at hbal
    rcases hbal with ⟨h0, _, _⟩ | ⟨_, hp_lt, _⟩
    · exact ha0pos.ne' h0
    · exact Nat.lt_irrefl (a 0) hp_lt
  · rintro ⟨h1, hdle⟩
    refine balanced_of_mem_W_of_mono_balanced (F := F) k n a hmono hle ha0 ?_
    intro p q hpq
    rw [mono_zero_isBalanced_iff (F := F) k n a hmono hle ha0 p q hpq]
    right
    have ha0pos : 0 < a 0 := lt_of_lt_of_le Nat.zero_lt_one h1
    have hplt : (p : ℕ) < a 0 :=
      lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_right (p : ℕ) (q : ℕ)) hpq) hdle
    have hqlt : (q : ℕ) < a 0 :=
      lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_left (q : ℕ) (p : ℕ)) hpq) hdle
    exact ⟨ha0pos, hplt, hqlt⟩

/-- Theorem `thm:truncated-zpb` (combined statement): for `d ≤ 1` every form in `W`
is balanced, and for `d ≥ 2` this holds iff `a_0 ≥ 1` and `d ≤ a_0`. -/
theorem truncated_zpb
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) :
    (d a k ≤ 1 → ∀ ψ ∈ W k n (diagForm (F := F) k n a), IsBalancedDiag (F := F) k n a ψ) ∧
      (2 ≤ d a k →
        ((∀ ψ ∈ W k n (diagForm (F := F) k n a), IsBalancedDiag (F := F) k n a ψ) ↔
          (1 ≤ a 0 ∧ d a k ≤ a 0))) :=
  ⟨truncated_zpb_of_le_one (F := F) k n a hmono hle ha0,
    fun hd => truncated_zpb_iff (F := F) k n a hmono hle ha0 hd⟩

/-- Theorem `thm:truncated-criterion` (2), first formula:
`dim ker F̃_P = (n k)^2 - (k - a_0)`. -/
theorem finrank_ker_tensorLift_diagForm
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) :
    Module.finrank F (LinearMap.ker (tensorLiftR k n (diagForm (F := F) k n a))) =
      (n * k) * (n * k) - c a k := by
  have hRK := finrank_range_add_finrank_ker (k := k) (n := n)
    (μ := diagForm (F := F) k n a)
  have hr := finrank_range_diagForm (F := F) (k := k) (n := n) (a := a) hmono hle ha0
  have hE := finrank_tensor (F := F) k n
  rw [hr] at hRK
  rw [hE] at hRK
  rw [← hRK]
  exact (Nat.add_sub_cancel_left (c a k)
    (Module.finrank F (LinearMap.ker (tensorLiftR k n (diagForm (F := F) k n a))))).symm

/-- Theorem `thm:truncated-criterion` (2), second formula:
`dim Z₂(F_P) = (n k)^2 - (c + binom d 2)`. -/
theorem finrank_Z2Form_diagForm
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) :
    Module.finrank F (Z2Form k n (diagForm (F := F) k n a)) =
      (n * k) * (n * k) - (c a k + Nat.choose (d a k) 2) := by
  have hZW := finrank_Z2_add_finrank_W (k := k) (n := n)
    (μ := diagForm (F := F) k n a)
  have hw := finrank_W_eq (F := F) (k := k) (n := n) (a := a) hmono hle ha0
  have hE := finrank_tensor (F := F) k n
  rw [hw] at hZW
  rw [hE] at hZW
  rw [← hZW]
  exact (Nat.add_sub_cancel
    (Module.finrank F (Z2Form k n (diagForm (F := F) k n a)))
    (c a k + Nat.choose (d a k) 2)).symm

/-- Theorem `thm:truncated-criterion` (2), difference form:
`dim Z₂(F_P) = dim ker F̃_P - binom d 2`. -/
theorem finrank_Z2Form_diagForm_eq_ker_sub
    (hmono : ∀ i j : Fin n, i ≤ j → a i ≤ a j) (hle : ∀ i, a i ≤ k)
    (ha0 : a 0 < k) :
    Module.finrank F (Z2Form k n (diagForm (F := F) k n a)) =
      Module.finrank F (LinearMap.ker (tensorLiftR k n (diagForm (F := F) k n a))) -
        Nat.choose (d a k) 2 := by
  rw [finrank_ker_tensorLift_diagForm (F := F) k n a hmono hle ha0,
    finrank_Z2Form_diagForm (F := F) k n a hmono hle ha0]
  exact (Nat.sub_sub ((n * k) * (n * k)) (c a k) (Nat.choose (d a k) 2)).symm

end ZpbTheorem

end MunnTruncated
end Zpd
