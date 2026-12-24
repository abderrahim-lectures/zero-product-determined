import Mathlib
import Research.Zpd.Foundation

/-!
# Zero product determined Lie algebras and vanishing second cohomology

Formalization of the paper `zpd-lie-h2.tex`:
* the two-dimensional abelian Lie algebra is zpd and has nonvanishing `H²`;
* the four-dimensional Lie algebra `L₄` (`[a,x]=x`, `[a,y]=y`, `[a,z]=2z`, `[x,y]=z`)
  has vanishing `H²` and is not zpd, over a field of characteristic zero.

The paper's bilinear zpd predicate is the generic `Zpd.IsZPD` applied to the bracket map.
-/

open scoped BigOperators

namespace Zpd

section LieBasics

variable {F : Type*} [Field F]

/-- Standard basis vector of `Fin n → F`. -/
def stdVec (n : ℕ) (i : Fin n) : Fin n → F := Pi.single i (1 : F)

@[simp]
lemma stdVec_apply_self (n : ℕ) (i : Fin n) : stdVec (F := F) n i i = 1 := by
  simp [stdVec]

@[simp]
lemma stdVec_apply_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    stdVec (F := F) n i j = 0 := by
  simp [stdVec, Pi.single_apply, h]

/-- A bilinear functional is skew-symmetric. -/
def IsSkew {n : ℕ} (φ : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F) : Prop :=
  ∀ x y, φ x y = -φ y x

lemma isSkew_neg_swap {n : ℕ} {φ : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F}
    (h : IsSkew φ) (x y : Fin n → F) : φ y x = - φ x y := by
  have hxy := h x y
  rw [hxy]
  ring

lemma isSkew_self [CharZero F] {n : ℕ} {φ : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F}
    (h : IsSkew φ) (x : Fin n → F) : φ x x = 0 := by
  have hxx := h x x
  have h2 : (2 : F) * φ x x = 0 := by
    linear_combination hxx
  have h2ne : (2 : F) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp h2).resolve_left h2ne

/-- 2-cocycle identity for a bilinear bracket `β`. -/
def IsCocycle {n : ℕ}
    (β : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F))
    (φ : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F) : Prop :=
  IsSkew φ ∧ ∀ x y z, φ (β x y) z + φ (β z x) y + φ (β y z) x = 0

/-- A coboundary is a bilinear form `(x,y) ↦ τ (β x y)`. -/
def IsCoboundary {n : ℕ}
    (β : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F))
    (φ : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F) : Prop :=
  ∃ τ : (Fin n → F) →ₗ[F] F, ∀ x y, φ x y = τ (β x y)

/-- `H²(L,F) = 0`: every 2-cocycle is a coboundary. -/
def H2Vanishes {n : ℕ}
    (β : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)) : Prop :=
  ∀ φ, IsCocycle β φ → IsCoboundary β φ

/-- Expansion of a linear functional on `Fin n → F`. -/
lemma linearMap_apply_eq_sum_single {n : ℕ} (f : (Fin n → F) →ₗ[F] F)
    (u : Fin n → F) :
    f u = ∑ i, u i * f (stdVec (F := F) n i) := by
  have hu : u = ∑ i, u i • stdVec (F := F) n i := by
    funext j
    simp [stdVec, Pi.single_apply]
  calc
    f u = f (∑ i, u i • stdVec (F := F) n i) := congrArg f hu
    _ = ∑ i, f (u i • stdVec (F := F) n i) := by rw [map_sum]
    _ = ∑ i, u i • f (stdVec (F := F) n i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_smul]
    _ = ∑ i, u i * f (stdVec (F := F) n i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [smul_eq_mul]

/-- Expansion of a bilinear map into a vector space on the standard basis. -/
lemma bilinear_apply_sum_vec {n : ℕ}
    (β : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F))
    (u v : Fin n → F) :
    β u v = ∑ i, ∑ j, (u i * v j) • β (stdVec (F := F) n i) (stdVec (F := F) n j) := by
  have hu : u = ∑ i, u i • stdVec (F := F) n i := by
    funext k
    simp [stdVec, Pi.single_apply]
  have hv : v = ∑ j, v j • stdVec (F := F) n j := by
    funext k
    simp [stdVec, Pi.single_apply]
  have hfirst : β u v = ∑ i, u i • β (stdVec (F := F) n i) v := by
    calc
      β u v = β (∑ i, u i • stdVec (F := F) n i) v := by
        exact congrArg (fun z => β z v) hu
      _ = (∑ i, β (u i • stdVec (F := F) n i)) v := by rw [map_sum]
      _ = (∑ i, u i • β (stdVec (F := F) n i)) v := by
        simp only [map_smul]
      _ = ∑ i, (u i • β (stdVec (F := F) n i)) v := by
        rw [LinearMap.sum_apply]
      _ = ∑ i, u i • β (stdVec (F := F) n i) v := by
        simp [LinearMap.smul_apply]
  have hstep : ∀ i : Fin n,
      β (stdVec (F := F) n i) v =
        ∑ j, v j • β (stdVec (F := F) n i) (stdVec (F := F) n j) := by
    intro i
    calc
      β (stdVec (F := F) n i) v
          = β (stdVec (F := F) n i) (∑ j, v j • stdVec (F := F) n j) := by
            exact congrArg (fun z => β (stdVec (F := F) n i) z) hv
      _ = ∑ j, β (stdVec (F := F) n i) (v j • stdVec (F := F) n j) := by
            rw [map_sum]
      _ = ∑ j, v j • β (stdVec (F := F) n i) (stdVec (F := F) n j) := by
            simp only [map_smul]
  rw [hfirst]
  simp_rw [hstep, Finset.smul_sum, smul_smul]

/-- Expansion of a bilinear functional on `Fin n → F` on the standard basis. -/
lemma bilinear_apply_sum {n : ℕ}
    (φ : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F) (u v : Fin n → F) :
    φ u v = ∑ i, ∑ j, u i * v j * φ (stdVec (F := F) n i) (stdVec (F := F) n j) := by
  have hu : u = ∑ i, u i • stdVec (F := F) n i := by
    funext k
    simp [stdVec, Pi.single_apply]
  have hsum : (φ u) = ∑ i, u i • (φ (stdVec (F := F) n i) : (Fin n → F) →ₗ[F] F) := by
    calc
      φ u = φ (∑ i, u i • stdVec (F := F) n i) := congrArg φ hu
      _ = ∑ i, φ (u i • stdVec (F := F) n i) := by rw [map_sum]
      _ = ∑ i, u i • φ (stdVec (F := F) n i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [map_smul]
  have hfirst : φ u v = ∑ i, u i * (φ (stdVec (F := F) n i) v) := by
    calc
      φ u v = (φ u) v := rfl
      _ = (∑ i, u i • (φ (stdVec (F := F) n i) : (Fin n → F) →ₗ[F] F)) v := congrArg (fun z => z v) hsum
      _ = ∑ i, (u i • (φ (stdVec (F := F) n i) : (Fin n → F) →ₗ[F] F)) v := by
        rw [LinearMap.sum_apply]
      _ = ∑ i, u i * (φ (stdVec (F := F) n i) v) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        simp [LinearMap.smul_apply, smul_eq_mul]
  rw [hfirst]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [linearMap_apply_eq_sum_single (φ (stdVec (F := F) n i)) v]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

/-- Two bilinear functionals agreeing on all standard basis pairs are equal. -/
lemma bilinear_ext_basis {n : ℕ}
    {φ ψ : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] F}
    (h : ∀ i j, φ (stdVec (F := F) n i) (stdVec (F := F) n j) =
      ψ (stdVec (F := F) n i) (stdVec (F := F) n j)) :
    φ = ψ := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [bilinear_apply_sum φ u v, bilinear_apply_sum ψ u v]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [h i j]

end LieBasics

/-! ## The two-dimensional abelian Lie algebra -/

section Abelian2

variable {F : Type*} [Field F]

/-- The zero bracket on the two-dimensional abelian Lie algebra. -/
def bracket2 : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] (Fin 2 → F) := 0

lemma bracket2_zero (x y : Fin 2 → F) : bracket2 (F := F) x y = 0 := by
  simp [bracket2]

/-- The two-dimensional abelian Lie algebra is zpd. -/
theorem abelian2_isZPD : IsZPD (K := F) (A := Fin 2 → F) (bracket2 (F := F)) := by
  intro φ hφ
  refine ⟨0, ?_⟩
  intro x y
  have h := hφ x y (bracket2_zero x y)
  simpa using h

/-- A nondegenerate alternating form on the two-dimensional abelian Lie algebra. -/
def abelian2Form : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] F :=
  LinearMap.mk₂ F (fun u v : Fin 2 → F => u 0 * v 1 - u 1 * v 0)
    (by intro u₁ u₂ v; simp; ring)
    (by intro c u v; simp; ring)
    (by intro u v₁ v₂; simp; ring)
    (by intro c u v; simp; ring)

@[simp]
lemma abelian2Form_apply (u v : Fin 2 → F) :
    abelian2Form (F := F) u v = u 0 * v 1 - u 1 * v 0 := rfl

lemma abelian2Form_isCocycle : IsCocycle (bracket2 (F := F)) (abelian2Form (F := F)) := by
  constructor
  · intro x y
    simp [abelian2Form_apply]
    ring
  · intro x y z
    simp [bracket2_zero]

lemma abelian2Form_not_coboundary : ¬ IsCoboundary (bracket2 (F := F)) (abelian2Form (F := F)) := by
  rintro ⟨τ, hτ⟩
  have h := hτ (stdVec 2 0) (stdVec 2 1)
  have h0 : bracket2 (F := F) (stdVec 2 0) (stdVec 2 1) = 0 := bracket2_zero _ _
  rw [h0] at h
  have hleft : abelian2Form (F := F) (stdVec 2 0) (stdVec 2 1) = 1 := by
    simp [abelian2Form_apply]
  rw [hleft] at h
  have hz : τ (0 : Fin 2 → F) = 0 := map_zero τ
  rw [hz] at h
  exact one_ne_zero h

/-- Proposition `prop:abelian`: the two-dimensional abelian Lie algebra is zpd and
`H²(L,F) ≠ 0` (a 2-cocycle which is not a coboundary exists). -/
theorem prop_abelian :
    IsZPD (K := F) (A := Fin 2 → F) (bracket2 (F := F)) ∧
      ¬ H2Vanishes (F := F) (bracket2 (F := F)) := by
  refine ⟨abelian2_isZPD, ?_⟩
  intro hH2
  exact abelian2Form_not_coboundary (hH2 abelian2Form abelian2Form_isCocycle)

end Abelian2

/-! ## The four-dimensional Lie algebra `L₄` -/

section L4

variable {F : Type*} [Field F]

/-- The alternating bracket of `L₄` with basis `a,x,y,z` (indices `0,1,2,3`):
`[a,x]=x`, `[a,y]=y`, `[a,z]=2z`, `[x,y]=z`. -/
def bracket4 : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] (Fin 4 → F) :=
  LinearMap.mk₂ F
    (fun u v : Fin 4 → F => ![
      (0 : F),
      u 0 * v 1 - u 1 * v 0,
      u 0 * v 2 - u 2 * v 0,
      2 * (u 0 * v 3 - u 3 * v 0) + (u 1 * v 2 - u 2 * v 1)])
    (by intro u₁ u₂ v; ext i; fin_cases i <;> simp <;> ring)
    (by intro c u v; ext i; fin_cases i <;> simp <;> ring)
    (by intro u v₁ v₂; ext i; fin_cases i <;> simp <;> ring)
    (by intro c u v; ext i; fin_cases i <;> simp <;> ring)

@[simp]
lemma bracket4_apply (u v : Fin 4 → F) :
    bracket4 (F := F) u v = ![
      (0 : F),
      u 0 * v 1 - u 1 * v 0,
      u 0 * v 2 - u 2 * v 0,
      2 * (u 0 * v 3 - u 3 * v 0) + (u 1 * v 2 - u 2 * v 1)] := rfl

/-- The bilinear functional `φ(u,v) = u_x v_y - u_y v_x`. -/
def l4Form : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] F :=
  LinearMap.mk₂ F (fun u v : Fin 4 → F => u 1 * v 2 - u 2 * v 1)
    (by intro u₁ u₂ v; simp; ring)
    (by intro c u v; simp; ring)
    (by intro u v₁ v₂; simp; ring)
    (by intro c u v; simp; ring)

@[simp]
lemma l4Form_apply (u v : Fin 4 → F) :
    l4Form (F := F) u v = u 1 * v 2 - u 2 * v 1 := rfl

/-- Lemma `lem:l4-commuting`: the coordinate commutator formula, and the fact
that `φ(u,v) = u_x v_y - u_y v_x` vanishes on commuting pairs. -/
theorem lem_l4_commuting (u v : Fin 4 → F) :
    bracket4 (F := F) u v = ![
      (0 : F),
      u 0 * v 1 - u 1 * v 0,
      u 0 * v 2 - u 2 * v 0,
      2 * (u 0 * v 3 - u 3 * v 0) + (u 1 * v 2 - u 2 * v 1)] ∧
    (bracket4 (F := F) u v = 0 → l4Form (F := F) u v = 0) := by
  constructor
  · rfl
  · intro h
    have h1 : u 0 * v 1 - u 1 * v 0 = 0 := by
      have := congrFun h 1
      simpa using this
    have h2 : u 0 * v 2 - u 2 * v 0 = 0 := by
      have := congrFun h 2
      simpa using this
    have h3 : 2 * (u 0 * v 3 - u 3 * v 0) + (u 1 * v 2 - u 2 * v 1) = 0 := by
      have := congrFun h 3
      simpa using this
    by_cases hu0 : u 0 = 0
    · have hA : u 1 * v 2 - u 2 * v 1 = 0 := by
        by_cases hv0 : v 0 = 0
        · simpa [hu0, hv0] using h3
        · have hu1 : u 1 = 0 := by
            have hh := h1
            rw [hu0] at hh
            simp only [zero_mul, zero_sub] at hh
            exact (mul_eq_zero.mp (neg_eq_zero.mp hh)).resolve_right hv0
          have hu2 : u 2 = 0 := by
            have hh := h2
            rw [hu0] at hh
            simp only [zero_mul, zero_sub] at hh
            exact (mul_eq_zero.mp (neg_eq_zero.mp hh)).resolve_right hv0
          rw [hu1, hu2]
          ring
      simpa [l4Form_apply] using hA
    · have hx : u 1 * v 0 = u 0 * v 1 := by
        linear_combination -h1
      have hy : u 2 * v 0 = u 0 * v 2 := by
        linear_combination -h2
      have hmul : u 0 * (u 1 * v 2 - u 2 * v 1) = 0 := by
        calc
          u 0 * (u 1 * v 2 - u 2 * v 1)
              = u 1 * (u 0 * v 2) - u 2 * (u 0 * v 1) := by ring
          _ = u 1 * (u 2 * v 0) - u 2 * (u 1 * v 0) := by rw [hy, hx]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hmul).resolve_left hu0

/-- The four-dimensional Lie algebra `L₄` over a field of characteristic zero has
vanishing second cohomology. -/
theorem prop_l4_h2 [CharZero F] : H2Vanishes (F := F) (bracket4 (F := F)) := by
  intro φ hφ
  rcases hφ with ⟨hskew, hcocycle⟩
  -- evaluate the cocycle identity at three basis triples
  have hA := hcocycle (stdVec 4 0) (stdVec 4 1) (stdVec 4 2)
  have hB := hcocycle (stdVec 4 0) (stdVec 4 1) (stdVec 4 3)
  have hC := hcocycle (stdVec 4 0) (stdVec 4 2) (stdVec 4 3)
  -- reduce these identities to equations among the six values
  let A : F := φ (stdVec 4 0) (stdVec 4 1)
  let B : F := φ (stdVec 4 0) (stdVec 4 2)
  let C : F := φ (stdVec 4 0) (stdVec 4 3)
  let D : F := φ (stdVec 4 1) (stdVec 4 2)
  let E : F := φ (stdVec 4 1) (stdVec 4 3)
  let G : F := φ (stdVec 4 2) (stdVec 4 3)
  have hb01 : bracket4 (F := F) (stdVec 4 0) (stdVec 4 1) = stdVec 4 1 := by
    funext i; fin_cases i <;> simp [bracket4_apply, stdVec, Pi.single_apply]
  have hb02 : bracket4 (F := F) (stdVec 4 0) (stdVec 4 2) = stdVec 4 2 := by
    funext i; fin_cases i <;> simp [bracket4_apply, stdVec, Pi.single_apply]
  have hb03 : bracket4 (F := F) (stdVec 4 0) (stdVec 4 3) = (2 : F) • stdVec 4 3 := by
    funext i; fin_cases i <;> simp [bracket4_apply, stdVec, Pi.single_apply]
  have hb12 : bracket4 (F := F) (stdVec 4 1) (stdVec 4 2) = stdVec 4 3 := by
    funext i; fin_cases i <;> simp [bracket4_apply, stdVec, Pi.single_apply]
  have hb21 : bracket4 (F := F) (stdVec 4 2) (stdVec 4 1) = - stdVec 4 3 := by
    funext i; fin_cases i <;> simp [bracket4_apply, stdVec, Pi.single_apply]
  have hb10 : bracket4 (F := F) (stdVec 4 1) (stdVec 4 0) = - stdVec 4 1 := by
    funext i; fin_cases i <;> simp [bracket4_apply, stdVec, Pi.single_apply]
  have hb20 : bracket4 (F := F) (stdVec 4 2) (stdVec 4 0) = - stdVec 4 2 := by
    funext i; fin_cases i <;> simp [bracket4_apply, stdVec, Pi.single_apply]
  have hb13 : bracket4 (F := F) (stdVec 4 1) (stdVec 4 3) = 0 := by
    funext i; fin_cases i <;> simp [bracket4_apply, stdVec, Pi.single_apply]
  have hb23 : bracket4 (F := F) (stdVec 4 2) (stdVec 4 3) = 0 := by
    funext i; fin_cases i <;> simp [bracket4_apply, stdVec, Pi.single_apply]
  have hb31 : bracket4 (F := F) (stdVec 4 3) (stdVec 4 1) = 0 := by
    funext i; fin_cases i <;> simp [bracket4_apply, stdVec, Pi.single_apply]
  have hb32 : bracket4 (F := F) (stdVec 4 3) (stdVec 4 2) = 0 := by
    funext i; fin_cases i <;> simp [bracket4_apply, stdVec, Pi.single_apply]
  have hb30 : bracket4 (F := F) (stdVec 4 3) (stdVec 4 0) = (-2 : F) • stdVec 4 3 := by
    funext i; fin_cases i <;> simp [bracket4_apply, stdVec, Pi.single_apply]
  -- first cocycle identity: C = 2 D
  have e1 : C = 2 * D := by
    -- φ([a,x],y) + φ([y,a],x) + φ([x,y],a) = D + D - C = 0
    have h := hA
    rw [hb01, hb20, hb12] at h
    -- h : φ e1 e2 + φ (-e2) e1 + φ e3 e0 = 0
    simp only [map_neg, LinearMap.neg_apply, map_zero, LinearMap.zero_apply] at h
    -- use skew to replace φ e2 e1 by -D and φ e3 e0 by -C
    have s21 : φ (stdVec 4 2) (stdVec 4 1) = -D := by
      simpa [D] using isSkew_neg_swap hskew (stdVec 4 1) (stdVec 4 2)
    have s30 : φ (stdVec 4 3) (stdVec 4 0) = -C := by
      simpa [C] using isSkew_neg_swap hskew (stdVec 4 0) (stdVec 4 3)
    rw [s21, s30] at h
    have h' : φ (stdVec 4 1) (stdVec 4 2) = D := rfl
    rw [h'] at h
    linear_combination -h
  -- second cocycle identity: 3 E = 0
  have e2 : E = 0 := by
    have h := hB
    rw [hb01, hb30, hb13] at h
    simp only [map_neg, LinearMap.neg_apply, map_zero, LinearMap.zero_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have s31 : φ (stdVec 4 3) (stdVec 4 1) = -E := by
      simpa [E] using isSkew_neg_swap hskew (stdVec 4 1) (stdVec 4 3)
    rw [s31] at h
    have hE : φ (stdVec 4 1) (stdVec 4 3) = E := rfl
    rw [hE] at h
    -- h : E + 2 E = 0
    have h3 : (3 : F) * E = 0 := by linear_combination h
    have h3ne : (3 : F) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h3).resolve_left h3ne
  -- third cocycle identity: 3 G = 0
  have e3 : G = 0 := by
    have h := hC
    rw [hb02, hb30, hb23] at h
    simp only [map_neg, LinearMap.neg_apply, map_zero, LinearMap.zero_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    have s32 : φ (stdVec 4 3) (stdVec 4 2) = -G := by
      simpa [G] using isSkew_neg_swap hskew (stdVec 4 2) (stdVec 4 3)
    rw [s32] at h
    have hG : φ (stdVec 4 2) (stdVec 4 3) = G := rfl
    rw [hG] at h
    have h3 : (3 : F) * G = 0 := by linear_combination h
    have h3ne : (3 : F) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h3).resolve_left h3ne
  -- build τ(x e1 + y e2 + z e3 + a e0) = A x + B y + D z
  let τ : (Fin 4 → F) →ₗ[F] F :=
    { toFun := fun u => u 1 * A + u 2 * B + u 3 * D
      map_add' := by intro x y; simp; ring
      map_smul' := by intro c x; simp; ring }
  refine ⟨τ, ?_⟩
  -- it suffices to check the equality on the standard basis
  have hbasis : ∀ i j : Fin 4,
      φ (stdVec 4 i) (stdVec 4 j) = τ (bracket4 (F := F) (stdVec 4 i) (stdVec 4 j)) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [bracket4_apply, stdVec, Pi.single_apply, τ, A, B, C, D, E, G]
    all_goals
      first
      | exact isSkew_self hskew _
      | exact isSkew_neg_swap hskew _ _
      | (change φ (stdVec 4 0) (stdVec 4 3) = 2 * φ (stdVec 4 1) (stdVec 4 2)
         simpa [C, D] using e1)
      | (change φ (stdVec 4 1) (stdVec 4 3) = 0
         simpa [E] using e2)
      | (change φ (stdVec 4 2) (stdVec 4 3) = 0
         simpa [G] using e3)
      | (change φ (stdVec 4 3) (stdVec 4 1) = 0
         have hf : φ (stdVec 4 1) (stdVec 4 3) = 0 := by simpa [E] using e2
         rw [isSkew_neg_swap hskew (stdVec 4 1) (stdVec 4 3), hf]
         simp)
      | (change φ (stdVec 4 3) (stdVec 4 2) = 0
         have hf : φ (stdVec 4 2) (stdVec 4 3) = 0 := by simpa [G] using e3
         rw [isSkew_neg_swap hskew (stdVec 4 2) (stdVec 4 3), hf]
         simp)
      | (change φ (stdVec 4 3) (stdVec 4 0) = -(2 * φ (stdVec 4 1) (stdVec 4 2))
         rw [isSkew_neg_swap hskew (stdVec 4 0) (stdVec 4 3)]
         have h := congrArg Neg.neg e1
         simp [C, D] at h ⊢
         exact h)
  intro x y
  -- expand both sides using the basis
  have hxβ := bilinear_apply_sum_vec (β := bracket4 (F := F)) x y
  have hxφ := bilinear_apply_sum (φ := φ) x y
  rw [hxφ]
  calc
    (∑ i, ∑ j, x i * y j * φ (stdVec 4 i) (stdVec 4 j))
        = ∑ i, ∑ j, x i * y j * τ (bracket4 (F := F) (stdVec 4 i) (stdVec 4 j)) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [hbasis i j]
    _ = τ (∑ i, ∑ j, (x i * y j) • bracket4 (F := F) (stdVec 4 i) (stdVec 4 j)) := by
          simp only [map_sum, map_smul, LinearMap.sum_apply]
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro j _
          simp [smul_eq_mul]
    _ = τ (bracket4 (F := F) x y) := by rw [hxβ]

/-- The functional `φ(u,v) = u_x v_y - u_y v_x` is not a coboundary: evaluating
at `(x,y)` gives `τ(z)=1`, while evaluating at `(a, z/2)` gives `τ(z)=0`. -/
lemma l4Form_not_coboundary [CharZero F] :
    ¬ IsCoboundary (F := F) (bracket4 (F := F)) (l4Form (F := F)) := by
  rintro ⟨τ, hτ⟩
  have hxy := hτ (stdVec 4 1) (stdVec 4 2)
  have hb12 : bracket4 (F := F) (stdVec 4 1) (stdVec 4 2) = stdVec 4 3 := by
    funext i; fin_cases i <;> simp [bracket4_apply, stdVec, Pi.single_apply]
  have hxy' : l4Form (F := F) (stdVec 4 1) (stdVec 4 2) = 1 := by
    simp [l4Form_apply, stdVec, Pi.single_apply]
  rw [hb12, hxy'] at hxy
  -- τ(e3) = 1
  have hz : τ (stdVec 4 3) = 1 := hxy.symm
  -- now evaluate on (a, z/2)
  let w : Fin 4 → F := (2 : F)⁻¹ • stdVec 4 3
  have haz := hτ (stdVec 4 0) w
  have hbaz : bracket4 (F := F) (stdVec 4 0) w = stdVec 4 3 := by
    funext i; fin_cases i <;>
      simp [w, bracket4_apply, stdVec, Pi.single_apply]
  have hform : l4Form (F := F) (stdVec 4 0) w = 0 := by
    simp [w, l4Form_apply, stdVec, Pi.single_apply]
  rw [hbaz, hform] at haz
  have hz0 : τ (stdVec 4 3) = 0 := haz.symm
  rw [hz] at hz0
  exact one_ne_zero hz0

/-- Theorem `thm:l4-not-zpd`: `L₄` is not zpd over a field of characteristic zero. -/
theorem thm_l4_not_zpd [CharZero F] :
    ¬ IsZPD (K := F) (A := Fin 4 → F) (bracket4 (F := F)) := by
  intro hzpd
  have hcomm : ∀ u v : Fin 4 → F, bracket4 (F := F) u v = 0 → l4Form (F := F) u v = 0 := by
    intro u v h
    exact (lem_l4_commuting u v).2 h
  obtain ⟨τ, hτ⟩ := hzpd (l4Form (F := F)) hcomm
  exact l4Form_not_coboundary ⟨τ, hτ⟩

end L4

end Zpd
