import Research.Zpd.FzpdM2RegularZeroAlgebra
import Research.Zpd.FzpdM2RegularZeroCoordinates
import Research.Zpd.FzpdM2RegularZeroDeterminant
import Mathlib.RingTheory.Nullstellensatz

/-!
# Polynomial presentation of the regular-zero theorem

This module constructs the nonzero-Jacobian presentation and proves `paper_deg4_regular_zero`.
-/
open scoped BigOperators

namespace Zpd.FzpdM2.RegularZero

/-- Indices of the three nonscalar coordinates in each of the four slots. -/
abbrev ParamIdx := Fin 4 × Fin 3

/-- Polynomial ring in the 12 nonscalar coordinates. -/
abbrev ParamRing (K : Type*) [Field K] := MvPolynomial ParamIdx K

/-- Polynomial ring in four scalar variables over `ParamRing`. -/
abbrev LambdaRing (K : Type*) [Field K] := MvPolynomial (Fin 4) (ParamRing K)

/-- The full set of 16 variables, before using `sumAlgEquiv`. -/
abbrev FlatIdx := (Fin 4) ⊕ ParamIdx

/-- Polynomial ring over the base field in all 16 variables. -/
abbrev FlatRing (K : Type*) [Field K] := MvPolynomial FlatIdx K

/-- Basis-matrix indices `E₀₁,E₁₀,E₀₀` for a complement of the scalars. -/
def vBasis : Fin 3 → Fin 4 := ![1, 2, 0]

/-- The three coordinates complementary to the scalar matrix coordinate. The
last coordinate is `X₀₀-X₁₁`, so the scalar coefficient is simply `X₁₁`. -/
def vcoord {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R)
    (r : Fin 3) : R :=
  match r with
  | 0 => coord4 X 1
  | 1 => coord4 X 2
  | _ => coord4 X 0 - coord4 X 3

/-- The nonscalar part of a matrix in the basis `E₀₁,E₁₀,E₀₀`. -/
def complementMat {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  ∑ r : Fin 3, vcoord X r • basisMat4 (R := R) (vBasis r)

/-- Matrix with formal nonscalar coordinates in one slot. -/
noncomputable def parameterMat {K : Type*} [Field K] (s : Fin 4) :
    Matrix (Fin 2) (Fin 2) (ParamRing K) :=
  ∑ r : Fin 3, (MvPolynomial.X (s, r) : ParamRing K) •
    basisMat4 (R := ParamRing K) (vBasis r)

/-- Matrix whose scalar coordinate is the `s`-th scalar variable. -/
noncomputable def lambdaMat {K : Type*} [Field K] (s : Fin 4) :
    Matrix (Fin 2) (Fin 2) (LambdaRing K) :=
  (parameterMat s).map (MvPolynomial.C : ParamRing K →+* LambdaRing K) +
    (MvPolynomial.X s : LambdaRing K) • 1

/-- The four output-coordinate relations for a regular-zero presentation. -/
noncomputable def regularRelation {K : Type*} [Field K] (α : P4c K) (r : Fin 4) :
    LambdaRing K := coord4 (eval4R α (fun s => lambdaMat s)) r

/-- A matrix is its nonscalar part plus its `(1,1)` scalar coordinate. -/
lemma complementMat_add_scalar {R : Type*} [CommRing R]
    (X : Matrix (Fin 2) (Fin 2) R) :
    complementMat X + coord4 X 3 • (1 : Matrix (Fin 2) (Fin 2) R) = X := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complementMat, vBasis, vcoord, coord4, basisMat4, Fin.sum_univ_three,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

/-- Evaluation of a word of polynomial matrices. -/
lemma map_word4R {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (g : LambdaRing K →ₐ[K] R) (j : Fin 24)
    (x : Fin 4 → Matrix (Fin 2) (Fin 2) (LambdaRing K))
    (a : Fin 4 → Matrix (Fin 2) (Fin 2) R)
    (hx : ∀ s, g.toRingHom.mapMatrix (x s) = a s) :
    g.toRingHom.mapMatrix (word4R j x) = word4R j a := by
  simp only [word4R, map_mul, hx]

/-- Evaluation of `eval4R` on polynomial matrices. -/
lemma map_eval4R_entry {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (g : LambdaRing K →ₐ[K] R) (α : P4c K)
    (x : Fin 4 → Matrix (Fin 2) (Fin 2) (LambdaRing K))
    (a : Fin 4 → Matrix (Fin 2) (Fin 2) R)
    (hx : ∀ s, g.toRingHom.mapMatrix (x s) = a s) (u v : Fin 2) :
    g.toRingHom ((eval4R α x) u v) = (eval4R α a) u v := by
  simp only [eval4R, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change g.toRingHom (MvPolynomial.C (algebraMap K (ParamRing K) (α j)) *
    word4R j x u v) = _
  rw [map_mul]
  have hg : g.toRingHom (MvPolynomial.C (algebraMap K (ParamRing K) (α j))) =
      algebraMap K R (α j) := by
    change g.toRingHom (algebraMap K (LambdaRing K) (α j)) = algebraMap K R (α j)
    exact g.commutes _
  rw [hg]
  have hw := congrArg (fun Z : Matrix (Fin 2) (Fin 2) R => Z u v) (map_word4R g j x a hx)
  have hw' := congrArg (fun z => algebraMap K R (α j) * z) hw
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul] using hw'

/-- Evaluation of a coordinate projection of a matrix. -/
lemma map_coord4 {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (g : LambdaRing K →ₐ[K] R) (X : Matrix (Fin 2) (Fin 2) (LambdaRing K))
    (r : Fin 4) :
    g (coord4 X r) = coord4 (g.toRingHom.mapMatrix X) r := by
  fin_cases r <;> rfl

/-- Partial differentiation commutes with coordinate projection. -/
lemma map_pderiv_coord4 {K : Type*} [Field K] (g : LambdaRing K →ₐ[K] K)
    (t : Fin 4) (X : Matrix (Fin 2) (Fin 2) (LambdaRing K)) (r : Fin 4) :
    g (MvPolynomial.pderiv t (coord4 X r)) =
      coord4 (g.toRingHom.mapMatrix (pderivMat t X)) r := by
  fin_cases r <;> rfl

/-- Evaluation of `eval4R` as a whole matrix. -/
lemma map_eval4R {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (g : LambdaRing K →ₐ[K] R) (α : P4c K)
    (x : Fin 4 → Matrix (Fin 2) (Fin 2) (LambdaRing K))
    (a : Fin 4 → Matrix (Fin 2) (Fin 2) R)
    (hx : ∀ s, g.toRingHom.mapMatrix (x s) = a s) :
    g.toRingHom.mapMatrix (eval4R α x) = eval4R α a := by
  apply Matrix.ext
  intro u v
  change g.toRingHom ((eval4R α x) u v) = (eval4R α a) u v
  simpa only [RingHom.mapMatrix_apply, Matrix.map_apply] using map_eval4R_entry g α x a hx u v

/-- The quotient by the four output-coordinate relations. -/
abbrev RegularQuotient (K : Type*) [Field K] (α : P4c K) :=
  LambdaRing K ⧸ Ideal.span (Set.range (regularRelation α))

/-- The naive pre-submersive presentation of the four relations in four
scalar variables. -/
noncomputable def regularPrePresentation {K : Type*} [Field K] (α : P4c K) :
    Algebra.PreSubmersivePresentation (ParamRing K) (RegularQuotient K α)
      (Fin 4) (Fin 4) where
  toPresentation := Algebra.Presentation.naive
  map := id
  map_inj := Function.injective_id

/-- Evaluation of a parameter matrix at concrete nonscalar coordinates. -/
lemma parameterMat_eval {K : Type*} [Field K] (u₀ : ParamIdx → K) (s : Fin 4) :
    (MvPolynomial.aeval u₀).mapMatrix (parameterMat (K := K) s) =
      ∑ r : Fin 3, u₀ (s, r) • basisMat4 (R := K) (vBasis r) := by
  simp only [parameterMat, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Matrix.ext
  intro i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, map_mul, MvPolynomial.aeval_X, basisMat4, apply_ite,
    map_zero, map_one]
  split_ifs <;> simp only [mul_one, mul_zero]

/-- Evaluate a scalar-extended matrix, assuming that its nonscalar and scalar
coordinates describe the concrete matrix `a s`. -/
lemma map_lambdaMat {K : Type*} [Field K] (g : LambdaRing K →ₐ[K] K)
    (u₀ : ParamIdx → K) (lam₀ : Fin 4 → K) (a : Fin 4 → M2 K)
    (hgC : ∀ p, g (MvPolynomial.C p) = MvPolynomial.aeval u₀ p)
    (hgX : ∀ s, g (MvPolynomial.X s) = lam₀ s)
    (hu : ∀ s r, u₀ (s, r) = vcoord (a s) r)
    (hlam : ∀ s, lam₀ s = coord4 (a s) 3) (s : Fin 4) :
    g.toRingHom.mapMatrix (lambdaMat s) = a s := by
  have hC : g.toRingHom.mapMatrix ((parameterMat (K := K) s).map
      (MvPolynomial.C : ParamRing K →+* LambdaRing K)) =
      (MvPolynomial.aeval u₀).mapMatrix (parameterMat (K := K) s) := by
    apply Matrix.ext
    intro i j
    change g.toRingHom (MvPolynomial.C (parameterMat (K := K) s i j)) =
      (MvPolynomial.aeval u₀) (parameterMat (K := K) s i j)
    exact hgC _
  have hXs : g.toRingHom.mapMatrix ((MvPolynomial.X s : LambdaRing K) •
      (1 : Matrix (Fin 2) (Fin 2) (LambdaRing K))) =
      lam₀ s • (1 : Matrix (Fin 2) (Fin 2) K) := by
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, apply_ite, map_zero, map_one, map_mul, hgX]
    split_ifs <;> simp only [hgX, mul_one, mul_zero]
    exact hgX s
  calc
    g.toRingHom.mapMatrix (lambdaMat s) =
        g.toRingHom.mapMatrix ((parameterMat (K := K) s).map
          (MvPolynomial.C : ParamRing K →+* LambdaRing K)) + lam₀ s • 1 := by
      rw [lambdaMat, map_add, hXs]
    _ = (MvPolynomial.aeval u₀).mapMatrix (parameterMat (K := K) s) + lam₀ s • 1 := by
      rw [hC]
    _ = complementMat (a s) + coord4 (a s) 3 • 1 := by
      rw [parameterMat_eval, hlam]
      simp only [complementMat, hu]
    _ = a s := complementMat_add_scalar _

/-- The derivative of a scalar-extended matrix is nonzero only when the two
slot indices agree. -/
lemma pderiv_lambdaMat {K : Type*} [Field K] (s t : Fin 4) :
    pderivMat t (lambdaMat (K := K) s) = if s = t then 1 else 0 := by
  apply Matrix.ext
  intro u v
  by_cases h : s = t
  · subst s
    simp only [lambdaMat, pderivMat, Matrix.map_apply, MvPolynomial.pderiv_C,
      Matrix.add_apply, map_add, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]
    split_ifs <;> simp_all only [MvPolynomial.pderiv_one, map_zero,
      zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one,
      Matrix.one_apply, Matrix.zero_apply, Pi.zero_apply, if_true, if_false]
  · simp only [lambdaMat, pderivMat, Matrix.map_apply, MvPolynomial.pderiv_C,
      Matrix.add_apply, map_add, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne h, Matrix.zero_apply]
    split_ifs <;> simp_all only [MvPolynomial.pderiv_one, map_zero,
      zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one,
      Matrix.one_apply, Matrix.zero_apply, Pi.zero_apply, if_true, if_false]

/-- A regular zero yields a solution of the four scalar relations over the
algebraic closure of the parameter fraction field. -/
theorem exists_regular_generic_solution {K : Type*} [Field K] (α : P4c K)
    (a : Fin 4 → M2 K) (ha : IsRegularZero4 α a) :
    ∃ x : Fin 4 → AlgebraicClosure (FractionRing (ParamRing K)),
      ∀ r, MvPolynomial.aeval x (regularRelation α r) = 0 := by
  let u₀ : ParamIdx → K := fun q => vcoord (a q.1) q.2
  let lam₀ : Fin 4 → K := fun s => coord4 (a s) 3
  letI : Algebra (ParamRing K) K := (MvPolynomial.aeval u₀).toRingHom.toAlgebra
  let g₀ : LambdaRing K →ₐ[ParamRing K] K := MvPolynomial.aeval lam₀
  have hgC : ∀ p, (g₀.restrictScalars K) (MvPolynomial.C p) =
      MvPolynomial.aeval u₀ p := by
    intro p
    exact MvPolynomial.aeval_C _ _
  have hgX : ∀ s, (g₀.restrictScalars K) (MvPolynomial.X s) = lam₀ s := by
    intro s
    exact MvPolynomial.aeval_X _ _
  have hx : ∀ s, (g₀.restrictScalars K).toRingHom.mapMatrix (lambdaMat s) = a s := by
    intro s
    exact map_lambdaMat (g₀.restrictScalars K) u₀ lam₀ a hgC hgX
      (fun _ _ => rfl) (fun _ => rfl) s
  have hd (t : Fin 4) : ∀ s,
      (g₀.restrictScalars K).toRingHom.mapMatrix (pderivMat t (lambdaMat s)) =
        if s = t then (fun _ => I2 K) s else 0 := by
    intro s
    rw [pderiv_lambdaMat]
    by_cases h : s = t
    · subst s
      simp only [if_true, RingHom.mapMatrix_apply, Matrix.map_one, map_zero, map_one]
    · simp only [h, if_false, RingHom.mapMatrix_apply, Matrix.map_zero, map_zero]
  have hrel : ∀ p ∈ Ideal.span (Set.range (regularRelation α)), g₀ p = 0 := by
    have hle : Ideal.span (Set.range (regularRelation α)) ≤ RingHom.ker g₀.toRingHom := by
      rw [Ideal.span_le]
      intro p hp
      rcases hp with ⟨r, rfl⟩
      change (g₀.restrictScalars K) (regularRelation α r) = 0
      rw [regularRelation, map_coord4 (g₀.restrictScalars K),
        map_eval4R (g₀.restrictScalars K) α (fun s => lambdaMat s) a hx]
      change coord4 (eval4 α a) r = 0
      rw [ha.1]
      rfl
    exact fun p hp => hle hp
  let g : RegularQuotient K α →ₐ[ParamRing K] K :=
    Ideal.Quotient.liftₐ _ g₀ hrel
  have hJ : g (regularPrePresentation α).jacobian = (contractionMatrix α a).det := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    change g₀ (regularPrePresentation α).jacobiMatrix.det = _
    rw [AlgHom.map_det]
    have hm : g₀.mapMatrix (regularPrePresentation α).jacobiMatrix =
        (contractionMatrix α a).transpose := by
      apply Matrix.ext
      intro i j
      change (g₀.restrictScalars K) ((regularPrePresentation α).jacobiMatrix i j) =
        (contractionMatrix α a).transpose i j
      rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
      change (g₀.restrictScalars K) (MvPolynomial.pderiv i (regularRelation α j)) =
        (contractionMatrix α a).transpose i j
      rw [regularRelation, map_pderiv_coord4 (g₀.restrictScalars K)]
      have he : (g₀.restrictScalars K).toRingHom.mapMatrix
          (pderivMat i (eval4R α (fun s => lambdaMat s))) =
          eval4 α (Function.update a i (I2 K)) := by
        apply Matrix.ext
        intro u v
        exact map_pderiv_eval4R (g₀.restrictScalars K) i α (fun s => lambdaMat s)
          a (fun _ => I2 K) hx (hd i) u v
      rw [he]
      simp only [Matrix.transpose_apply, contractionMatrix]
    rw [hm, Matrix.det_transpose]
  have hg : g (regularPrePresentation α).jacobian ≠ 0 := by
    rw [hJ]
    exact det_contractionMatrix_ne_zero α a ha
  exact exists_aeval_relation_eq_zero_of_jacobian_ne_zero
    (regularPrePresentation α) g hg

/-- The scalar identity maps to zero in the matrix quotient. -/
lemma qmap_one_zero {K : Type*} [Field K] : qmap K (1 : M2 K) = 0 := by
  rw [qmap, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Set.mem_singleton 1)

/-- The three quotient basis classes for the chosen nonscalar complement. -/
noncomputable def vbar (K : Type*) [Field K] : Fin 3 → Vquot K :=
  fun r => qmap K (basisMat4 (vBasis r))

/-- Quotient coordinates expand in `vbar`, in every characteristic. -/
lemma qmap_eq_sum_vbar {K : Type*} [Field K] (X : M2 K) :
    qmap K X = ∑ r : Fin 3, vcoord X r • vbar K r := by
  have hX := complementMat_add_scalar X
  calc
    qmap K X = qmap K (complementMat X + coord4 X 3 • (1 : M2 K)) :=
      congrArg (qmap K) hX.symm
    _ = qmap K (complementMat X) + coord4 X 3 • qmap K (1 : M2 K) := by
      rw [map_add, map_smul]
    _ = qmap K (complementMat X) := by rw [qmap_one_zero, smul_zero, add_zero]
    _ = ∑ r : Fin 3, vcoord X r • vbar K r := by
      simp only [complementMat, vbar, map_sum, map_smul]

/-- Expansion of a quotient multilinear form in the three quotient basis
classes. -/
lemma core_expand_vbar {K : Type*} [Field K]
    (ψ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => Vquot K) K)
    (a : Fin 4 → M2 K) :
    ψ (fun s => qmap K (a s)) =
      ∑ σ : Fin 4 → Fin 3,
        (∏ s : Fin 4, vcoord (a s) (σ s)) * ψ (fun s => vbar K (σ s)) := by
  have hsub : (fun s => qmap K (a s)) =
      fun s => ∑ r : Fin 3, vcoord (a s) r • vbar K r := by
    funext s
    exact qmap_eq_sum_vbar (a s)
  conv_lhs => rw [hsub]
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  simp only [RingHom.id_apply]

/-- Concrete nonscalar coordinates assigned to four matrices. -/
def ucoord {K : Type*} [Field K] (a : Fin 4 → M2 K) : ParamIdx → K :=
  fun q => vcoord (a q.1) q.2

/-- Polynomial representing a quotient multilinear form in the 12 nonscalar
coordinates. -/
noncomputable def psiPoly {K : Type*} [Field K]
    (ψ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => Vquot K) K) : ParamRing K :=
  ∑ σ : Fin 4 → Fin 3,
    (∏ s : Fin 4, MvPolynomial.X (s, σ s)) *
      MvPolynomial.C (ψ (fun s => vbar K (σ s)))

/-- Evaluating `psiPoly` at matrix coordinates evaluates the original quotient
multilinear form. -/
lemma eval_psiPoly_ucoord {K : Type*} [Field K]
    (ψ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => Vquot K) K)
    (a : Fin 4 → M2 K) :
    MvPolynomial.eval (ucoord a) (psiPoly ψ) = ψ (fun s => qmap K (a s)) := by
  rw [core_expand_vbar]
  simp only [psiPoly, ucoord, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_prod, MvPolynomial.eval_X]

/-- Flattening the scalar and nonscalar variables with `sumAlgEquiv`. -/
noncomputable def flatEquiv (K : Type*) [Field K] :
    FlatRing K ≃ₐ[K] LambdaRing K := MvPolynomial.sumAlgEquiv K (Fin 4) ParamIdx

/-- A relation viewed in the flattened 16-variable ring. -/
noncomputable def flatRelation {K : Type*} [Field K] (α : P4c K) (r : Fin 4) :
    FlatRing K := (flatEquiv K).symm (regularRelation α r)

/-- The ideal generated by the four flattened relations. -/
noncomputable def flatIdeal {K : Type*} [Field K] (α : P4c K) : Ideal (FlatRing K) :=
  Ideal.span (Set.range (flatRelation α))

/-- The functional polynomial viewed in the flattened ring. -/
noncomputable def flatPsiPoly {K : Type*} [Field K]
    (ψ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => Vquot K) K) : FlatRing K :=
  MvPolynomial.rename Sum.inr (psiPoly ψ)

/-- Evaluation through `sumAlgEquiv` is nested polynomial evaluation. -/
lemma aeval_flatEquiv {K : Type*} [Field K] (z : FlatIdx → K)
    [Algebra (ParamRing K) K]
    (hu : algebraMap (ParamRing K) K = (MvPolynomial.aeval (z ∘ Sum.inr)).toRingHom)
    (p : LambdaRing K) :
    MvPolynomial.aeval z ((flatEquiv K).symm p) =
      MvPolynomial.aeval (z ∘ Sum.inl) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      have hc : (flatEquiv K).symm (MvPolynomial.C c) =
          MvPolynomial.rename Sum.inr c := by
        apply (flatEquiv K).injective
        have h := congrArg (fun H : ParamRing K →ₐ[K] LambdaRing K => H c)
          (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := K) (S₁ := Fin 4) (S₂ := ParamIdx))
        rw [AlgEquiv.apply_symm_apply]
        exact h.symm
      rw [hc, MvPolynomial.aeval_rename, MvPolynomial.aeval_C, hu]
      rfl
  | add p q hp hq =>
      simp only [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, flatEquiv, MvPolynomial.sumAlgEquiv_symm_X,
        MvPolynomial.aeval_X, Function.comp_def]
      exact congrArg (fun y => y * z (Sum.inl i)) hp

/-- Evaluation of a flattened relation at a full 16-variable point. -/
lemma eval_flatRelation {K : Type*} [Field K] (α : P4c K) (z : FlatIdx → K)
    [Algebra (ParamRing K) K]
    (hu : algebraMap (ParamRing K) K = (MvPolynomial.aeval (z ∘ Sum.inr)).toRingHom)
    (r : Fin 4) :
    MvPolynomial.aeval z (flatRelation α r) =
      MvPolynomial.aeval (z ∘ Sum.inl) (regularRelation α r) := by
  exact aeval_flatEquiv z hu (regularRelation α r)

/-- Evaluation of the flattened functional polynomial at a full point. -/
lemma eval_flatPsiPoly {K : Type*} [Field K]
    (ψ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => Vquot K) K)
    (z : FlatIdx → K) :
    MvPolynomial.eval z (flatPsiPoly ψ) =
      MvPolynomial.eval (z ∘ Sum.inr) (psiPoly ψ) := by
  exact MvPolynomial.eval_rename Sum.inr z (psiPoly ψ)

/-- Base-field `eval4R` agrees with `eval4`. -/
lemma eval4R_self {K : Type*} [Field K] (α : P4c K) (a : Fin 4 → M2 K) :
    eval4R α a = eval4 α a := by
  apply Matrix.ext
  intro u v
  simp only [eval4R, eval4, Zpd.M2Deg4.evalP4, word4R, Zpd.M2Deg4.word4,
    List.ofFn_succ, List.prod_cons, List.prod_nil, mul_assoc,
    Algebra.algebraMap_self_apply]

/-- The concrete matrix with the indicated three nonscalar coordinates and
scalar `(1,1)` coordinate. -/
def mkMatrix {K : Type*} [Field K] (u₀ : ParamIdx → K) (lam₀ : Fin 4 → K)
    (s : Fin 4) : M2 K :=
  (∑ r : Fin 3, u₀ (s, r) • basisMat4 (vBasis r)) + lam₀ s • 1

/-- The nonscalar coordinates of `mkMatrix` are the prescribed ones. -/
lemma vcoord_mkMatrix {K : Type*} [Field K] (u₀ : ParamIdx → K)
    (lam₀ : Fin 4 → K) (s : Fin 4) (r : Fin 3) :
    vcoord (mkMatrix u₀ lam₀ s) r = u₀ (s, r) := by
  fin_cases r <;>
    norm_num [mkMatrix, vcoord, vBasis, coord4, basisMat4, Fin.sum_univ_three,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]

/-- The scalar coordinate of `mkMatrix` is the prescribed one. -/
lemma coord4_mkMatrix_3 {K : Type*} [Field K] (u₀ : ParamIdx → K)
    (lam₀ : Fin 4 → K) (s : Fin 4) :
    coord4 (mkMatrix u₀ lam₀ s) 3 = lam₀ s := by
  norm_num [mkMatrix, vBasis, coord4, basisMat4, Fin.sum_univ_three,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]

/-- The functional polynomial vanishes on the zero locus of the flattened
relations, by the zero-preserving hypothesis. -/
lemma flatPsiPoly_mem_vanishingIdeal {K : Type*} [Field K] [IsAlgClosed K]
    (α : P4c K) (ψ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => Vquot K) K)
    (hψ : ∀ a : Fin 4 → M2 K, eval4 α a = 0 → ψ (fun s => qmap K (a s)) = 0) :
    flatPsiPoly ψ ∈ MvPolynomial.vanishingIdeal K
      (MvPolynomial.zeroLocus K (flatIdeal α) ) := by
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  intro z hz
  rw [MvPolynomial.aeval_eq_eval, eval_flatPsiPoly]
  let u₀ : ParamIdx → K := z ∘ Sum.inr
  let lam₀ : Fin 4 → K := z ∘ Sum.inl
  letI : Algebra (ParamRing K) K := (MvPolynomial.aeval u₀).toRingHom.toAlgebra
  let g₀ : LambdaRing K →ₐ[ParamRing K] K := MvPolynomial.aeval lam₀
  let a : Fin 4 → M2 K := mkMatrix u₀ lam₀
  have hgC : ∀ p, (g₀.restrictScalars K) (MvPolynomial.C p) =
      MvPolynomial.aeval u₀ p := by
    intro p
    exact MvPolynomial.aeval_C _ _
  have hgX : ∀ s, (g₀.restrictScalars K) (MvPolynomial.X s) = lam₀ s := by
    intro s
    exact MvPolynomial.aeval_X _ _
  have hx : ∀ s, (g₀.restrictScalars K).toRingHom.mapMatrix (lambdaMat s) = a s := by
    intro s
    exact map_lambdaMat (g₀.restrictScalars K) u₀ lam₀ a hgC hgX
      (fun _ _ => (vcoord_mkMatrix _ _ _ _).symm)
      (fun _ => (coord4_mkMatrix_3 _ _ _).symm) s
  have hrel : ∀ r : Fin 4, g₀ (regularRelation α r) = 0 := by
    intro r
    have hr := (MvPolynomial.mem_zeroLocus_iff).mp hz (flatRelation α r)
      (Ideal.subset_span ⟨r, rfl⟩)
    rw [eval_flatRelation α z (by rfl) r] at hr
    exact hr
  have hzeroR : eval4R α a = 0 := by
    have he := map_eval4R (g₀.restrictScalars K) α (fun s => lambdaMat s) a hx
    have hrel' : ∀ r : Fin 4, coord4 (eval4R α a) r = 0 := by
      intro r
      have hr := hrel r
      rw [← he, ← map_coord4 (g₀.restrictScalars K)]
      exact hr
    apply Matrix.ext
    intro u v
    have huv : u.val * 2 + v.val < 4 := by
      have hu : u.val * 2 ≤ 2 :=
        Nat.mul_le_mul_right 2 (Nat.le_of_lt_succ u.isLt)
      exact Nat.add_lt_add_of_le_of_lt hu v.isLt
    have hr := hrel' ⟨u.val * 2 + v.val, huv⟩
    fin_cases u <;> fin_cases v <;> norm_num [coord4] at hr ⊢
    all_goals exact hr
  have hzero : eval4 α a = 0 := by
    rw [← eval4R_self α a, hzeroR]
  have hψzero := hψ a hzero
  have hcoord : ucoord a = z ∘ Sum.inr := by
    funext q
    exact vcoord_mkMatrix u₀ lam₀ q.1 q.2
  rw [← hcoord, eval_psiPoly_ucoord]
  exact hψzero

/-- The functional polynomial vanishes identically after eliminating the
radical power through the generic solution. -/
lemma psiPoly_eq_zero_of_regular {K : Type*} [Field K] [IsAlgClosed K]
    (α : P4c K) (a : Fin 4 → M2 K) (ha : IsRegularZero4 α a)
    (ψ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => Vquot K) K)
    (hψ : ∀ x : Fin 4 → M2 K, eval4 α x = 0 → ψ (fun s => qmap K (x s)) = 0) :
    psiPoly ψ = 0 := by
  have hvan := flatPsiPoly_mem_vanishingIdeal α ψ hψ
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hvan
  rw [Ideal.mem_radical_iff] at hvan
  obtain ⟨n, hn⟩ := hvan
  have hset : (flatEquiv K).toRingHom '' Set.range (flatRelation α) =
      Set.range (regularRelation α) := by
    apply Set.Subset.antisymm
    · rintro p ⟨q, ⟨r, rfl⟩, rfl⟩
      exact ⟨r, ((flatEquiv K).apply_symm_apply _).symm⟩
    · intro p hp
      rcases hp with ⟨r, rfl⟩
      exact ⟨flatRelation α r, ⟨r, rfl⟩, (flatEquiv K).apply_symm_apply _⟩
  have hmap : Ideal.map (flatEquiv K).toRingHom (flatIdeal α) =
      Ideal.span (Set.range (regularRelation α)) := by
    rw [flatIdeal, Ideal.map_span, hset]
  have hn' := Ideal.mem_map_of_mem (flatEquiv K).toRingHom hn
  rw [hmap] at hn'
  have hE : (flatEquiv K) (flatPsiPoly ψ) = MvPolynomial.C (psiPoly ψ) := by
    exact congrArg (fun H : ParamRing K →ₐ[K] LambdaRing K => H (psiPoly ψ))
      (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := K) (S₁ := Fin 4) (S₂ := ParamIdx))
  have hn'' : (MvPolynomial.C (psiPoly ψ)) ^ n ∈
      Ideal.span (Set.range (regularRelation α)) := by
    rw [← hE, ← map_pow]
    exact hn'
  obtain ⟨x, hx⟩ := exists_regular_generic_solution α a ha
  have hle : Ideal.span (Set.range (regularRelation α)) ≤
      RingHom.ker (MvPolynomial.aeval x).toRingHom := by
    rw [Ideal.span_le]
    intro p hp
    rcases hp with ⟨r, rfl⟩
    exact hx r
  have hpow := hle hn''
  change MvPolynomial.aeval x (MvPolynomial.C (psiPoly ψ) ^ n) = 0 at hpow
  rw [map_pow] at hpow
  have hq : MvPolynomial.aeval x (MvPolynomial.C (psiPoly ψ)) = 0 :=
    eq_zero_of_pow_eq_zero hpow
  rw [MvPolynomial.aeval_C] at hq
  exact algebraMap_injective_algebraicClosureFractionRing (ParamRing K)
    (by simpa only [map_zero] using hq)

/-- Indicator evaluation of `psiPoly` isolates one quotient-basis coefficient. -/
def indicator {K : Type*} [Field K] (σ : Fin 4 → Fin 3) : ParamIdx → K :=
  fun q => if q.2 = σ q.1 then 1 else 0

/-- Evaluation at an indicator point gives the coefficient of its monomial. -/
lemma eval_psiPoly_indicator {K : Type*} [Field K]
    (ψ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => Vquot K) K)
    (σ : Fin 4 → Fin 3) :
    MvPolynomial.eval (indicator σ) (psiPoly ψ) = ψ (fun s => vbar K (σ s)) := by
  rw [psiPoly, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod,
    MvPolynomial.eval_X, indicator]
  refine (Finset.sum_eq_single (s := Finset.univ)
    (f := fun τ : Fin 4 → Fin 3 =>
      (∏ i : Fin 4, if τ i = σ i then (1 : K) else 0) *
        ψ (fun s => vbar K (τ s))) σ ?_ ?_).trans ?_
  · intro τ _ hτ
    have hne : σ ≠ τ := Ne.symm hτ
    obtain ⟨s, hs⟩ : ∃ s, σ s ≠ τ s := by
      by_contra hn
      push_neg at hn
      exact hne (funext hn)
    have hprod : (∏ s : Fin 4, if τ s = σ s then (1 : K) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ s)
      exact if_neg (Ne.symm hs)
    rw [hprod, zero_mul]
  · intro h
    exact (h (Finset.mem_univ σ)).elim
  · simp only [if_pos, Finset.prod_const_one, one_mul]

/-- Every coefficient of a quotient multilinear form vanishes if `psiPoly`
vanishes identically. -/
lemma coeff_vbar_eq_zero_of_psiPoly_eq_zero {K : Type*} [Field K]
    (ψ : MultilinearMap (RingHom.id K) (fun _ : Fin 4 => Vquot K) K)
    (h : psiPoly ψ = 0) (σ : Fin 4 → Fin 3) :
    ψ (fun s => vbar K (σ s)) = 0 := by
  have he := congrArg (fun p => MvPolynomial.eval (indicator σ) p) h
  simp only [map_zero] at he
  rw [eval_psiPoly_indicator] at he
  exact he

/-- A regular zero implies the core annihilator condition. -/
theorem core_of_regular {K : Type*} [Field K] [IsAlgClosed K]
    (α : P4c K) (a : Fin 4 → M2 K) (ha : IsRegularZero4 α a) : CoreLemma4 α := by
  intro ψ hψ
  have hpoly := psiPoly_eq_zero_of_regular α a ha ψ hψ
  apply MultilinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := Function.Surjective.piMap
    (fun _ : Fin 4 => Submodule.mkQ_surjective
      (p := Submodule.span K {(1 : M2 K)})) v
  change ψ (fun s => qmap K (x s)) = 0
  rw [core_expand_vbar]
  apply Finset.sum_eq_zero
  intro σ _
  rw [coeff_vbar_eq_zero_of_psiPoly_eq_zero ψ hpoly σ, mul_zero]

/-- The paper's regular-zero theorem, in its exact ledger formulation. -/
theorem paper_deg4_regular_zero : Statement_deg4_regular_zero := by
  intro K _ _ α hzero
  obtain ⟨a, ha⟩ := hzero
  exact core_of_regular α a ha

#print axioms vBasis
#print axioms vcoord
#print axioms complementMat
#print axioms parameterMat
#print axioms lambdaMat
#print axioms regularRelation
#print axioms complementMat_add_scalar
#print axioms map_word4R
#print axioms map_eval4R_entry
#print axioms map_coord4
#print axioms map_pderiv_coord4
#print axioms map_eval4R
#print axioms regularPrePresentation
#print axioms parameterMat_eval
#print axioms map_lambdaMat
#print axioms pderiv_lambdaMat
#print axioms exists_regular_generic_solution
#print axioms qmap_one_zero
#print axioms vbar
#print axioms qmap_eq_sum_vbar
#print axioms core_expand_vbar
#print axioms ucoord
#print axioms psiPoly
#print axioms eval_psiPoly_ucoord
#print axioms flatEquiv
#print axioms flatRelation
#print axioms flatIdeal
#print axioms flatPsiPoly
#print axioms aeval_flatEquiv
#print axioms eval_flatRelation
#print axioms eval_flatPsiPoly
#print axioms eval4R_self
#print axioms mkMatrix
#print axioms vcoord_mkMatrix
#print axioms coord4_mkMatrix_3
#print axioms flatPsiPoly_mem_vanishingIdeal
#print axioms psiPoly_eq_zero_of_regular
#print axioms indicator
#print axioms eval_psiPoly_indicator
#print axioms coeff_vbar_eq_zero_of_psiPoly_eq_zero
#print axioms core_of_regular
#print axioms paper_deg4_regular_zero

end Zpd.FzpdM2.RegularZero
