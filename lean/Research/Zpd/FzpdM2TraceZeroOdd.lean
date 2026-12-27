import Research.Zpd.FzpdM2F0Form
import Research.Zpd.FzpdM2TraceIdentity
import Research.Zpd.FzpdM2SwarmBridge

/-! ## Source: `OddCert.lean` -/

/-!
# Integer tensor certificates for the odd trace-zero plane

This file contains the field-independent linear-algebra interface used by the
trace-zero proof.  A certificate consists of an integer matrix `M` and an
integer left inverse `N` with `N * M = d • 1`.  The identity is checked over
`ℤ`, so casting it to a field only requires `(d : F) ≠ 0`.
-/

open Matrix

namespace Zpd.FZPDM2.TraceZeroOdd

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperDeg3
open Zpd.FZPDM2.M8 Zpd.FZPDM2.M9

/-- Entrywise cast of an integer matrix to a field. -/
def castZMat {m n : Type*} (F : Type*) [Field F]
    (M : Matrix m n ℤ) : Matrix m n F :=
  M.map (Int.castRingHom F)

/-- Matrix multiplication commutes with the entrywise integer cast. -/
lemma castZMat_mul {l m n : Type*} [Fintype m] (F : Type*) [Field F]
    (M : Matrix l m ℤ) (N : Matrix m n ℤ) :
    castZMat F (M * N) = castZMat F M * castZMat F N := by
  ext i j
  exact RingHom.map_matrix_mul M N i j (Int.castRingHom F)

/-- A certified integer left inverse detects a zero vector over every field in
which its determinant scalar is nonzero. -/
lemma eq_zero_of_mulVec_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (M N : Matrix n n ℤ) (d : ℤ) (v : n → F)
    (hNM : N * M = d • (1 : Matrix n n ℤ)) (hd : (d : F) ≠ 0)
    (hv : (castZMat F M) *ᵥ v = 0) : v = 0 := by
  -- Cast the integer inverse identity to `F`.
  have hcast : castZMat F N * castZMat F M = (d : F) • (1 : Matrix n n F) := by
    rw [← castZMat_mul, hNM]
    ext i j
    simp only [castZMat, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, map_mul]
    split_ifs with hij <;> simp only [map_one, map_zero, one_mul, mul_one, mul_zero] <;> rfl
  -- Apply `N` to the hypothesis `M *ᵥ v = 0` and reassociate.
  have hzero : (castZMat F N * castZMat F M) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rw [hcast] at hzero
  have hdv : ∀ i, (d : F) * v i = 0 := by
    intro i
    have hi := congrFun hzero i
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at hi
    exact hi
  funext i
  exact (mul_eq_zero.mp (hdv i)).resolve_left hd

/-- Convert row equations into the `mulVec` hypothesis of
`eq_zero_of_mulVec_eq_zero`. -/
lemma eq_zero_of_rows {n : Type*} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (M N : Matrix n n ℤ) (d : ℤ) (v : n → F)
    (hNM : N * M = d • (1 : Matrix n n ℤ)) (hd : (d : F) ≠ 0)
    (hrows : ∀ r, ∑ q, (M r q : F) * v q = 0) : v = 0 := by
  apply eq_zero_of_mulVec_eq_zero M N d v hNM hd
  funext r
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  exact hrows r

/-- The product index `(i,j,k)` is packed into `Fin 27` using the usual
lexicographic equivalence. -/
def tensorIndex : ((Fin 3 × Fin 3) × Fin 3) ≃ Fin 27 :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin 3))).trans finProdFinEquiv

/-- Integer coordinates of one vector in a tensor certificate. -/
abbrev CertVec := Fin 27 → Fin 3 → ℤ

/-- Cast a certificate coordinate vector into `sl₂(F)`. -/
noncomputable def certSl2 {F : Type*} [Field F] (X : Fin 3 → ℤ) : Sl2 F :=
  linComb (fun i => (X i : F))

/-- The integer tensor matrix associated to three coordinate tables. -/
def tensorMat (X Y Z : CertVec) : Matrix (Fin 27) (Fin 27) ℤ :=
  fun r q =>
    let p := tensorIndex.symm q
    X r p.1.1 * Y r p.1.2 * Z r p.2

/-- A trilinear form vanishes on the certificate tensors precisely when its
flattened coefficient vector is killed by `tensorMat`. -/
lemma psi_cert_rows {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F)
    (X Y Z : CertVec)
    (hzero : ∀ r, ψ ![certSl2 (X r), certSl2 (Y r), certSl2 (Z r)] = 0) :
    ∀ r, ∑ q, (tensorMat X Y Z r q : F) *
      (let p := tensorIndex.symm q
       psiCoeff ψ p.1.1 p.1.2 p.2) = 0 := by
  intro r
  have h := hzero r
  rw [show (![certSl2 (X r), certSl2 (Y r), certSl2 (Z r)] :
      Fin 3 → Sl2 F) = trip3 (certSl2 (X r)) (certSl2 (Y r)) (certSl2 (Z r)) by
    funext s; fin_cases s <;> rfl] at h
  rw [psi_expand_trip3 h2] at h
  simp only [certSl2, coords_linComb h2] at h
  -- Repack the three finite sums as a sum over `Fin 27`.
  rw [← Equiv.sum_comp tensorIndex
    (fun q => (tensorMat X Y Z r q : F) *
      (let p := tensorIndex.symm q
       psiCoeff ψ p.1.1 p.1.2 p.2))]
  simp only [Equiv.symm_apply_apply, tensorMat]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three] at h ⊢
  -- Expand the certificate entries and use `h`.
  simp only [Int.cast_mul]
  convert h using 1 <;> ring

/-- Evaluation of `ψ` on a certificate tensor is the corresponding row of
`tensorMat` applied to its flattened coefficient vector. -/
lemma psi_cert_eval {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F)
    (X Y Z : CertVec) (r : Fin 27) :
    (∑ q, (tensorMat X Y Z r q : F) *
      (let p := tensorIndex.symm q
       psiCoeff ψ p.1.1 p.1.2 p.2)) =
      ψ ![certSl2 (X r), certSl2 (Y r), certSl2 (Z r)] := by
  rw [show (![certSl2 (X r), certSl2 (Y r), certSl2 (Z r)] :
      Fin 3 → Sl2 F) = trip3 (certSl2 (X r)) (certSl2 (Y r)) (certSl2 (Z r)) by
    funext s; fin_cases s <;> rfl]
  rw [psi_expand_trip3 h2]
  simp only [certSl2, coords_linComb h2]
  rw [← Equiv.sum_comp tensorIndex
    (fun q => (tensorMat X Y Z r q : F) *
      (let p := tensorIndex.symm q
       psiCoeff ψ p.1.1 p.1.2 p.2))]
  simp only [Equiv.symm_apply_apply, tensorMat]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  simp only [Int.cast_mul]
  ring

/-- If the certificate has a left inverse with nonzero determinant scalar,
then a trilinear form vanishing on all its tensors is identically zero. -/
lemma psi_eq_zero_of_cert {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F)
    (X Y Z : CertVec) (N : Matrix (Fin 27) (Fin 27) ℤ) (d : ℤ)
    (hNM : N * tensorMat X Y Z = d • (1 : Matrix (Fin 27) (Fin 27) ℤ))
    (hd : (d : F) ≠ 0)
    (hzero : ∀ r, ψ ![certSl2 (X r), certSl2 (Y r), certSl2 (Z r)] = 0) :
    ψ = 0 := by
  let C : Fin 27 → F := fun q =>
    let p := tensorIndex.symm q
    psiCoeff ψ p.1.1 p.1.2 p.2
  have hC : C = 0 := eq_zero_of_rows (tensorMat X Y Z) N d C hNM hd
    (psi_cert_rows h2 ψ X Y Z hzero)
  apply MultilinearMap.ext
  intro v
  rw [show v = trip3 (v 0) (v 1) (v 2) by funext s; fin_cases s <;> rfl]
  rw [psi_expand_trip3 h2]
  have hcoeff : ∀ i j k, psiCoeff ψ i j k = 0 := by
    intro i j k
    have hq := congrFun hC (tensorIndex ((i, j), k))
    simp only [C, Equiv.symm_apply_apply, Pi.zero_apply] at hq
    exact hq
  simp only [hcoeff, zero_mul, Finset.sum_const_zero, MultilinearMap.zero_apply]

end Zpd.FZPDM2.TraceZeroOdd

/-! ## Source: `OddModel.lean` -/

/-!
# Coordinate model for a trace-zero degree-three form

We work in the basis `eb0, eb1, eb2` of `sl₂(F)`.  The Lie bracket is the
signed cross product, and the three brackets in the structural identity are
assembled into one `3 × 3` matrix.  Cramer's rule then solves the zero equation
whenever that matrix has nonzero determinant.
-/

open Matrix

namespace Zpd.FZPDM2.TraceZeroOdd

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperDeg3
open Zpd.FZPDM2.M8 Zpd.FZPDM2.M9

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {F : Type*} [Field F]

/-- The integer cross-product formula for the bracket on `sl₂`. -/
def brInt (X Y : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![ -2 * (X 1 * Y 2 - X 2 * Y 1),
      2 * (X 0 * Y 2 - X 2 * Y 0),
      2 * (X 0 * Y 1 - X 1 * Y 0) ]

/-- The bracket on `sl₂`, defined by its coordinates in `eb`. -/
noncomputable def br (x y : Sl2 F) : Sl2 F :=
  linComb ![ -2 * (coords x 1 * coords y 2 - coords x 2 * coords y 1),
      2 * (coords x 0 * coords y 2 - coords x 2 * coords y 0),
      2 * (coords x 0 * coords y 1 - coords x 1 * coords y 0) ]

/-- The coordinate definition of `br` really is the matrix commutator. -/
lemma br_coe (h2 : (2 : F) ≠ 0) (x y : Sl2 F) :
    (br x y).1 = (x : M2 F) * (y : M2 F) - (y : M2 F) * (x : M2 F) := by
  rw [br, linComb_val]
  have hx : x.1 1 1 = - x.1 0 0 := by
    have h := trace_zero_entry_sum x
    linear_combination h
  have hy : y.1 1 1 = - y.1 0 0 := by
    have h := trace_zero_entry_sum y
    linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [coords_zero, coords_one, coords_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.of_apply, Fin.reduceFinMk, Fin.reduceEq,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals
    try simp only [hx, hy]
    field_simp
    ring

/-- Coordinates of the bracket are given by `brInt`. -/
lemma coords_br (h2 : (2 : F) ≠ 0) (x y : Sl2 F) (i : Fin 3) :
    coords (br x y) i =
      ![ -2 * (coords x 1 * coords y 2 - coords x 2 * coords y 1),
          2 * (coords x 0 * coords y 2 - coords x 2 * coords y 0),
          2 * (coords x 0 * coords y 1 - coords x 1 * coords y 0) ] i := by
  rw [br, coords_linComb h2]

/-- The bracket on an integer certificate vector, after casting, agrees with
`brInt`. -/
lemma coords_br_cert (h2 : (2 : F) ≠ 0) (X Y : Fin 3 → ℤ) (i : Fin 3) :
    coords (br (certSl2 X) (certSl2 Y)) i = (brInt X Y i : F) := by
  rw [coords_br h2]
  simp only [certSl2, coords_linComb h2, brInt]
  fin_cases i <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk, Fin.reduceEq,
      Int.cast_neg, Int.cast_ofNat, Int.cast_mul, Int.cast_sub]
  all_goals ring

/-- The trilinear map in the structural identity, taking values in `sl₂`. -/
noncomputable def model (c1 c2 c3 l1 l2 l3 a0 b0 c0 : F)
    (x y z : Sl2 F) : Sl2 F :=
  FcFn c1 c2 c3 x y z + (a0 * l1) • br y z +
    (b0 * l2) • br x z + (c0 * l3) • br x y

/-- Coordinates are additive and scalar-linear for `model`. -/
lemma coords_model (h2 : (2 : F) ≠ 0)
    (c1 c2 c3 l1 l2 l3 a0 b0 c0 : F) (x y z : Sl2 F) (i : Fin 3) :
    coords (model c1 c2 c3 l1 l2 l3 a0 b0 c0 x y z) i =
      coords (FcFn c1 c2 c3 x y z) i + (a0 * l1) * coords (br y z) i +
        (b0 * l2) * coords (br x z) i + (c0 * l3) * coords (br x y) i := by
  simp only [model, coords_add, coords_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]

/-- The three bracket columns in a certificate, in the order
`[y,z], [x,z], [x,y]`. -/
def bracketMat (X Y Z : CertVec) (r : Fin 27) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => match j with
    | 0 => brInt (Y r) (Z r) i
    | 1 => brInt (X r) (Z r) i
    | _ => brInt (X r) (Y r) i

/-- The cast bracket matrix has the expected coordinate columns. -/
lemma bracketMat_cast (h2 : (2 : F) ≠ 0) (X Y Z : CertVec) (r : Fin 27) (i j : Fin 3) :
    castZMat F (bracketMat X Y Z r) i j =
      ![coords (br (certSl2 (Y r)) (certSl2 (Z r))) i,
        coords (br (certSl2 (X r)) (certSl2 (Z r))) i,
        coords (br (certSl2 (X r)) (certSl2 (Y r))) i] j := by
  fin_cases j <;>
    simp only [bracketMat, castZMat, Matrix.map_apply,
      coords_br_cert h2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk,
      Fin.reduceEq] <;> rfl

/-- The determinant of the three bracket columns, regarded as a basis
nondegeneracy condition on a triple in `sl₂`. -/
noncomputable def bracketDet (x y z : Sl2 F) : F :=
  Matrix.det !![coords (br y z) 0, coords (br x z) 0, coords (br x y) 0;
    coords (br y z) 1, coords (br x z) 1, coords (br x y) 1;
    coords (br y z) 2, coords (br x z) 2, coords (br x y) 2]

/-- The determinant of the coordinate matrix of three vectors. -/
noncomputable def coordDet (x y z : Sl2 F) : F :=
  Matrix.det !![coords x 0, coords y 0, coords z 0;
    coords x 1, coords y 1, coords z 1; coords x 2, coords y 2, coords z 2]

/-- The bracket determinant is `-8` times the square of the coordinate
determinant. -/
lemma bracketDet_eq_neg_eight (h2 : (2 : F) ≠ 0) (x y z : Sl2 F) :
    bracketDet x y z = -8 * (coordDet x y z) ^ 2 := by
  rw [bracketDet, coordDet]
  simp only [Matrix.det_fin_three, coords_br h2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Fin.reduceFinMk, Fin.reduceEq, Matrix.of_apply]
  ring

/-- On an integer certificate triple, `bracketDet` is the cast determinant of
`bracketMat`. -/
lemma bracketDet_cert (h2 : (2 : F) ≠ 0) (X Y Z : CertVec) (r : Fin 27) :
    bracketDet (certSl2 (X r)) (certSl2 (Y r)) (certSl2 (Z r)) =
      ((bracketMat X Y Z r).det : F) := by
  rw [bracketDet]
  have hmap := (Int.castRingHom F).map_det (bracketMat X Y Z r)
  change ((bracketMat X Y Z r).det : F) =
    (castZMat F (bracketMat X Y Z r)).det at hmap
  rw [hmap]
  apply congrArg Matrix.det
  ext i j
  fin_cases i <;> fin_cases j <;> apply Eq.symm <;> apply bracketMat_cast <;> exact h2

/-- Cramer's rule supplies scalar parts making `model` zero when all three
`l` coefficients and the bracket determinant are nonzero. -/
lemma exists_model_zero_of_det (h2 : (2 : F) ≠ 0)
    (c1 c2 c3 l1 l2 l3 : F) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0) (hl3 : l3 ≠ 0)
    (X Y Z : CertVec) (r : Fin 27)
    (hdet : ((bracketMat X Y Z r).det : F) ≠ 0) :
    ∃ a0 b0 c0 : F, model c1 c2 c3 l1 l2 l3 a0 b0 c0
      (certSl2 (X r)) (certSl2 (Y r)) (certSl2 (Z r)) = 0 := by
  let x : Sl2 F := certSl2 (X r)
  let y : Sl2 F := certSl2 (Y r)
  let z : Sl2 F := certSl2 (Z r)
  let B : Matrix (Fin 3) (Fin 3) F := castZMat F (bracketMat X Y Z r)
  let fc : Fin 3 → F := fun i => coords (FcFn c1 c2 c3 x y z) i
  let s : Fin 3 → F := (B.det)⁻¹ • (B.adjugate *ᵥ (-fc))
  have hBdet : B.det ≠ 0 := by
    have hmap := (Int.castRingHom F).map_det (bracketMat X Y Z r)
    change ((bracketMat X Y Z r).det : F) =
      (castZMat F (bracketMat X Y Z r)).det at hmap
    change (castZMat F (bracketMat X Y Z r)).det ≠ 0
    rw [← hmap]
    exact hdet
  have hBs : B *ᵥ s = -fc := by
    dsimp only [s]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hBdet,
      one_smul]
  refine ⟨s 0 / l1, s 1 / l2, s 2 / l3, ?_⟩
  apply eq_zero_of_coords_eq_zero h2
  funext i
  rw [coords_model h2]
  have hs0 : s 0 / l1 * l1 = s 0 := by field_simp [hl1]
  have hs1 : s 1 / l2 * l2 = s 1 := by field_simp [hl2]
  have hs2 : s 2 / l3 * l3 = s 2 := by field_simp [hl3]
  rw [hs0, hs1, hs2]
  have hi := congrFun hBs i
  simp only [B, bracketMat_cast h2, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Pi.neg_apply, fc, x, y, z] at hi
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk, Fin.reduceEq] at hi
  change coords (FcFn c1 c2 c3 x y z) i + s 0 * _ + s 1 * _ + s 2 * _ = 0
  linear_combination hi

end Zpd.FZPDM2.TraceZeroOdd

/-! ## Source: `OddReduced.lean` -/

/-!
# The reduced zero-preservation problem, without large certificates

If the scalar part is zero, the reduced hypothesis is exactly the hypothesis
of `paper_lem_F0_form`. Equal-argument zeros then compare the three bracket
functionals with the resulting functional on `FcFn`. Only three explicit
eigenvectors of the bracket are used; no tensor certificate is needed.
-/

open Matrix
namespace Zpd.FZPDM2.TraceZeroOdd

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperDeg3
open Zpd.FZPDM2.M8 Zpd.FZPDM2.M9

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {F : Type*} [Field F]

/-- The scalar zero-preservation equation after splitting scalar and
traceless parts. -/
def Reduced (c1 c2 c3 l1 l2 l3 : F)
    (ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F)
    (τ1 τ2 τ3 : Sl2 F →ₗ[F] F) : Prop :=
  ∀ (a0 b0 c0 : F) (x y z : Sl2 F),
    model c1 c2 c3 l1 l2 l3 a0 b0 c0 x y z = 0 →
      a0 * τ1 (br y z) + b0 * τ2 (br x z) + c0 * τ3 (br x y) +
        ψ ![x, y, z] = 0

lemma eq_of_coords_eq (h2 : (2 : F) ≠ 0) {x y : Sl2 F}
    (h : coords x = coords y) : x = y := by
  rw [← eq_linComb_coords h2 x, ← eq_linComb_coords h2 y, h]

lemma sl2g_comm' (h2 : (2 : F) ≠ 0) (x y : Sl2 F) :
    sl2g x y = sl2g y x := by
  rw [sl2g_coords h2, sl2g_coords h2]
  ring

lemma br_self (h2 : (2 : F) ≠ 0) (x : Sl2 F) : br x x = 0 := by
  apply Subtype.ext
  change (br x x).1 = (0 : M2 F)
  rw [br_coe h2]
  exact sub_self _

lemma br_swap (h2 : (2 : F) ≠ 0) (x y : Sl2 F) : br x y = - br y x := by
  apply Subtype.ext
  change (br x y).1 = (- br y x).1
  rw [br_coe h2]
  change (x : M2 F) * y - y * x = - (br y x).1
  rw [br_coe h2]
  change (x : M2 F) * y - y * x = - (y * x - x * y)
  abel

lemma Fc_120 (h2 : (2 : F) ≠ 0) (c1 c2 c3 : F) (w u : Sl2 F)
    (hgu : sl2g w u = 0) :
    FcFn c1 c2 c3 w w u = (c3 * sl2g w w) • u := by
  have huw : sl2g u w = 0 := by
    rw [← sl2g_comm' h2 w u]
    exact hgu
  simp only [FcFn, hgu, huw, mul_zero, zero_smul, zero_add, add_zero]

lemma Fc_101 (h2 : (2 : F) ≠ 0) (c1 c2 c3 : F) (w u : Sl2 F)
    (hgu : sl2g w u = 0) :
    FcFn c1 c2 c3 w u w = (c2 * sl2g w w) • u := by
  have huw : sl2g u w = 0 := by
    rw [← sl2g_comm' h2 w u]
    exact hgu
  simp only [FcFn, hgu, huw, mul_zero, zero_smul, zero_add, add_zero]

lemma Fc_011 (h2 : (2 : F) ≠ 0) (c1 c2 c3 : F) (w u : Sl2 F)
    (hgu : sl2g w u = 0) :
    FcFn c1 c2 c3 u w w = (c1 * sl2g w w) • u := by
  have huw : sl2g u w = 0 := by
    rw [← sl2g_comm' h2 w u]
    exact hgu
  simp only [FcFn, hgu, huw, mul_zero, zero_smul, zero_add, add_zero]

lemma model_120 (h2 : (2 : F) ≠ 0) (c1 c2 c3 l1 l2 l3 lam a b : F)
    (w u : Sl2 F) (hgu : sl2g w u = 0) (hbr : br w u = lam • u) :
    model c1 c2 c3 l1 l2 l3 a b 0 w w u =
      (c3 * sl2g w w + lam * (a * l1 + b * l2)) • u := by
  rw [model, Fc_120 h2 _ _ _ _ _ hgu, hbr, br_self h2]
  simp only [smul_zero, add_zero, smul_smul]
  module

lemma model_101 (h2 : (2 : F) ≠ 0) (c1 c2 c3 l1 l2 l3 lam a c : F)
    (w u : Sl2 F) (hgu : sl2g w u = 0) (hbr : br w u = lam • u) :
    model c1 c2 c3 l1 l2 l3 a 0 c w u w =
      (c2 * sl2g w w + lam * (-a * l1 + c * l3)) • u := by
  rw [model, Fc_101 h2 _ _ _ _ _ hgu, br_swap h2, hbr, br_self h2]
  simp only [smul_zero, add_zero, smul_smul, neg_smul]
  module

lemma model_011 (h2 : (2 : F) ≠ 0) (c1 c2 c3 l1 l2 l3 lam b c : F)
    (w u : Sl2 F) (hgu : sl2g w u = 0) (hbr : br w u = lam • u) :
    model c1 c2 c3 l1 l2 l3 0 b c u w w =
      (c1 * sl2g w w + lam * (-b * l2 - c * l3)) • u := by
  have huw : br u w = -lam • u := by
    rw [br_swap h2 u w, hbr]
    exact (neg_smul lam u).symm
  rw [model, Fc_011 h2 _ _ _ _ _ hgu, huw, br_self h2]
  simp only [smul_zero, add_zero, smul_smul, neg_smul, zero_add]
  module

/-- Scalar form of a reduced equation with `x = y = w`. -/
lemma reduced_120 (h2 : (2 : F) ≠ 0) {c1 c2 c3 l1 l2 l3 lam : F}
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 τ : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3)
    (hψ : ∀ x y z, ψ ![x, y, z] = τ (FcFn c1 c2 c3 x y z))
    {w u : Sl2 F} (hgu : sl2g w u = 0) (hbr : br w u = lam • u)
    (a b : F) (hab : c3 * sl2g w w + lam * (a * l1 + b * l2) = 0) :
    lam * (a * τ1 u + b * τ2 u) + c3 * sl2g w w * τ u = 0 := by
  have hm : model c1 c2 c3 l1 l2 l3 a b 0 w w u = 0 := by
    rw [model_120 h2 c1 c2 c3 l1 l2 l3 lam a b w u hgu hbr, hab, zero_smul]
  have h := hz a b 0 w w u hm
  rw [hbr] at h
  simp only [zero_mul, add_zero, hψ, Fc_120 h2 c1 c2 c3 w u hgu,
    map_smul, smul_eq_mul] at h
  linear_combination h

/-- Scalar form of a reduced equation with `x = z = w`. -/
lemma reduced_101 (h2 : (2 : F) ≠ 0) {c1 c2 c3 l1 l2 l3 lam : F}
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 τ : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3)
    (hψ : ∀ x y z, ψ ![x, y, z] = τ (FcFn c1 c2 c3 x y z))
    {w u : Sl2 F} (hgu : sl2g w u = 0) (hbr : br w u = lam • u)
    (a c : F) (hac : c2 * sl2g w w + lam * (-a * l1 + c * l3) = 0) :
    lam * (-a * τ1 u + c * τ3 u) + c2 * sl2g w w * τ u = 0 := by
  have hm : model c1 c2 c3 l1 l2 l3 a 0 c w u w = 0 := by
    rw [model_101 h2 c1 c2 c3 l1 l2 l3 lam a c w u hgu hbr, hac, zero_smul]
  have h := hz a 0 c w u w hm
  rw [br_swap h2, hbr] at h
  simp only [zero_mul, add_zero, zero_add, hψ, Fc_101 h2 c1 c2 c3 w u hgu,
    map_smul, map_neg, smul_eq_mul] at h
  linear_combination h

/-- Scalar form of a reduced equation with `y = z = w`. -/
lemma reduced_011 (h2 : (2 : F) ≠ 0) {c1 c2 c3 l1 l2 l3 lam : F}
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 τ : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3)
    (hψ : ∀ x y z, ψ ![x, y, z] = τ (FcFn c1 c2 c3 x y z))
    {w u : Sl2 F} (hgu : sl2g w u = 0) (hbr : br w u = lam • u)
    (b c : F) (hbc : c1 * sl2g w w + lam * (-b * l2 - c * l3) = 0) :
    lam * (-b * τ2 u - c * τ3 u) + c1 * sl2g w w * τ u = 0 := by
  have hm : model c1 c2 c3 l1 l2 l3 0 b c u w w = 0 := by
    rw [model_011 h2 c1 c2 c3 l1 l2 l3 lam b c w u hgu hbr, hbc, zero_smul]
  have h := hz 0 b c u w w hm
  have huw : br u w = -lam • u := by
    rw [br_swap h2 u w, hbr]
    exact (neg_smul lam u).symm
  rw [huw] at h
  simp only [zero_mul, add_zero, zero_add, hψ, Fc_011 h2 c1 c2 c3 w u hgu,
    map_smul, map_neg, smul_eq_mul] at h
  linear_combination h

lemma ratio12_on_eigen (h2 : (2 : F) ≠ 0) {c1 c2 c3 l1 l2 l3 lam : F}
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 τ : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3)
    (hψ : ∀ x y z, ψ ![x, y, z] = τ (FcFn c1 c2 c3 x y z))
    {w u : Sl2 F} (hgu : sl2g w u = 0) (hbr : br w u = lam • u)
    (hlam : lam ≠ 0) (hl : l1 ≠ 0 ∨ l2 ≠ 0) :
    l2 * τ1 u - l1 * τ2 u = 0 := by
  obtain ⟨a, b, hab⟩ : ∃ a b : F,
      c3 * sl2g w w + lam * (a * l1 + b * l2) = 0 := by
    rcases hl with hl1 | hl2
    · refine ⟨-(c3 * sl2g w w) / (lam * l1), 0, ?_⟩
      field_simp [hlam, hl1]
      ring
    · refine ⟨0, -(c3 * sl2g w w) / (lam * l2), ?_⟩
      field_simp [hlam, hl2]
      ring
  have hvar : c3 * sl2g w w +
      lam * ((a + l2) * l1 + (b - l1) * l2) = 0 := by
    linear_combination hab
  have h1 := reduced_120 h2 hz hψ hgu hbr a b hab
  have h2' := reduced_120 h2 hz hψ hgu hbr (a + l2) (b - l1) hvar
  have hres : lam * (l2 * τ1 u - l1 * τ2 u) = 0 := by
    linear_combination h2' - h1
  exact (mul_eq_zero.mp hres).resolve_left hlam

lemma ratio13_on_eigen (h2 : (2 : F) ≠ 0) {c1 c2 c3 l1 l2 l3 lam : F}
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 τ : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3)
    (hψ : ∀ x y z, ψ ![x, y, z] = τ (FcFn c1 c2 c3 x y z))
    {w u : Sl2 F} (hgu : sl2g w u = 0) (hbr : br w u = lam • u)
    (hlam : lam ≠ 0) (hl : l1 ≠ 0 ∨ l3 ≠ 0) :
    l3 * τ1 u - l1 * τ3 u = 0 := by
  obtain ⟨a, c, hac⟩ : ∃ a c : F,
      c2 * sl2g w w + lam * (-a * l1 + c * l3) = 0 := by
    rcases hl with hl1 | hl3
    · refine ⟨(c2 * sl2g w w) / (lam * l1), 0, ?_⟩
      field_simp [hlam, hl1]
      ring
    · refine ⟨0, -(c2 * sl2g w w) / (lam * l3), ?_⟩
      field_simp [hlam, hl3]
      ring
  have hvar : c2 * sl2g w w +
      lam * (-(a + l3) * l1 + (c + l1) * l3) = 0 := by
    linear_combination hac
  have h1 := reduced_101 h2 hz hψ hgu hbr a c hac
  have h2' := reduced_101 h2 hz hψ hgu hbr (a + l3) (c + l1) hvar
  have hres : lam * (l3 * τ1 u - l1 * τ3 u) = 0 := by
    linear_combination h1 - h2'
  exact (mul_eq_zero.mp hres).resolve_left hlam

lemma ratio23_on_eigen (h2 : (2 : F) ≠ 0) {c1 c2 c3 l1 l2 l3 lam : F}
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 τ : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3)
    (hψ : ∀ x y z, ψ ![x, y, z] = τ (FcFn c1 c2 c3 x y z))
    {w u : Sl2 F} (hgu : sl2g w u = 0) (hbr : br w u = lam • u)
    (hlam : lam ≠ 0) (hl : l2 ≠ 0 ∨ l3 ≠ 0) :
    l3 * τ2 u - l2 * τ3 u = 0 := by
  obtain ⟨b, c, hbc⟩ : ∃ b c : F,
      c1 * sl2g w w + lam * (-b * l2 - c * l3) = 0 := by
    rcases hl with hl2 | hl3
    · refine ⟨(c1 * sl2g w w) / (lam * l2), 0, ?_⟩
      field_simp [hlam, hl2]
      ring
    · refine ⟨0, (c1 * sl2g w w) / (lam * l3), ?_⟩
      field_simp [hlam, hl3]
      ring
  have hvar : c1 * sl2g w w +
      lam * (-(b + l3) * l2 - (c - l2) * l3) = 0 := by
    linear_combination hbc
  have h1 := reduced_011 h2 hz hψ hgu hbr b c hbc
  have h2' := reduced_011 h2 hz hψ hgu hbr (b + l3) (c - l2) hvar
  have hres : lam * (l3 * τ2 u - l2 * τ3 u) = 0 := by
    linear_combination h1 - h2'
  exact (mul_eq_zero.mp hres).resolve_left hlam

/-- Once the ratios are known, the same zero compares `τ` with the
functional obtained from the `F₀` lemma. -/
lemma compare_120 (h2 : (2 : F) ≠ 0) {c1 c2 c3 l1 l2 l3 lam : F}
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 τ0 τ : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3)
    (hψ : ∀ x y z, ψ ![x, y, z] = τ0 (FcFn c1 c2 c3 x y z))
    (hτ1 : τ1 = l1 • τ) (hτ2 : τ2 = l2 • τ)
    {w u : Sl2 F} (hgu : sl2g w u = 0) (hbr : br w u = lam • u)
    (hlam : lam ≠ 0) (hl : l1 ≠ 0 ∨ l2 ≠ 0) :
    c3 * sl2g w w * (τ0 u - τ u) = 0 := by
  obtain ⟨a, b, hab⟩ : ∃ a b : F,
      c3 * sl2g w w + lam * (a * l1 + b * l2) = 0 := by
    rcases hl with hl1 | hl2
    · refine ⟨-(c3 * sl2g w w) / (lam * l1), 0, ?_⟩
      field_simp [hlam, hl1]
      ring
    · refine ⟨0, -(c3 * sl2g w w) / (lam * l2), ?_⟩
      field_simp [hlam, hl2]
      ring
  have h := reduced_120 h2 hz hψ hgu hbr a b hab
  rw [hτ1, hτ2] at h
  simp only [LinearMap.smul_apply, smul_eq_mul] at h
  linear_combination h - (τ u) * hab

lemma compare_101 (h2 : (2 : F) ≠ 0) {c1 c2 c3 l1 l2 l3 lam : F}
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 τ0 τ : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3)
    (hψ : ∀ x y z, ψ ![x, y, z] = τ0 (FcFn c1 c2 c3 x y z))
    (hτ1 : τ1 = l1 • τ) (hτ3 : τ3 = l3 • τ)
    {w u : Sl2 F} (hgu : sl2g w u = 0) (hbr : br w u = lam • u)
    (hlam : lam ≠ 0) (hl : l1 ≠ 0 ∨ l3 ≠ 0) :
    c2 * sl2g w w * (τ0 u - τ u) = 0 := by
  obtain ⟨a, c, hac⟩ : ∃ a c : F,
      c2 * sl2g w w + lam * (-a * l1 + c * l3) = 0 := by
    rcases hl with hl1 | hl3
    · refine ⟨(c2 * sl2g w w) / (lam * l1), 0, ?_⟩
      field_simp [hlam, hl1]
      ring
    · refine ⟨0, -(c2 * sl2g w w) / (lam * l3), ?_⟩
      field_simp [hlam, hl3]
      ring
  have h := reduced_101 h2 hz hψ hgu hbr a c hac
  rw [hτ1, hτ3] at h
  simp only [LinearMap.smul_apply, smul_eq_mul] at h
  linear_combination h - (τ u) * hac

lemma compare_011 (h2 : (2 : F) ≠ 0) {c1 c2 c3 l1 l2 l3 lam : F}
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 τ0 τ : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3)
    (hψ : ∀ x y z, ψ ![x, y, z] = τ0 (FcFn c1 c2 c3 x y z))
    (hτ2 : τ2 = l2 • τ) (hτ3 : τ3 = l3 • τ)
    {w u : Sl2 F} (hgu : sl2g w u = 0) (hbr : br w u = lam • u)
    (hlam : lam ≠ 0) (hl : l2 ≠ 0 ∨ l3 ≠ 0) :
    c1 * sl2g w w * (τ0 u - τ u) = 0 := by
  obtain ⟨b, c, hbc⟩ : ∃ b c : F,
      c1 * sl2g w w + lam * (-b * l2 - c * l3) = 0 := by
    rcases hl with hl2 | hl3
    · refine ⟨(c1 * sl2g w w) / (lam * l2), 0, ?_⟩
      field_simp [hlam, hl2]
      ring
    · refine ⟨0, (c1 * sl2g w w) / (lam * l3), ?_⟩
      field_simp [hlam, hl3]
      ring
  have h := reduced_011 h2 hz hψ hgu hbr b c hbc
  rw [hτ2, hτ3] at h
  simp only [LinearMap.smul_apply, smul_eq_mul] at h
  linear_combination h - (τ u) * hbc

/-! ### Three explicit vectors spanning `sl₂` -/

noncomputable def wE0 : Sl2 F := linComb ![1, 0, 0]
noncomputable def wE1 : Sl2 F := linComb ![0, 1, 0]
noncomputable def uE0p : Sl2 F := linComb ![0, 1, 1]
noncomputable def uE0m : Sl2 F := linComb ![0, 1, -1]
noncomputable def uE1p : Sl2 F := linComb ![1, 0, 1]

lemma g_wE0_uE0p (h2 : (2 : F) ≠ 0) : sl2g (wE0 : Sl2 F) uE0p = 0 := by
  rw [sl2g_coords h2]
  simp only [wE0, uE0p, coords_linComb h2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Fin.reduceFinMk, Fin.reduceEq]
  ring

lemma g_wE0_uE0m (h2 : (2 : F) ≠ 0) : sl2g (wE0 : Sl2 F) uE0m = 0 := by
  rw [sl2g_coords h2]
  simp only [wE0, uE0m, coords_linComb h2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Fin.reduceFinMk, Fin.reduceEq]
  ring

lemma g_wE1_uE1p (h2 : (2 : F) ≠ 0) : sl2g (wE1 : Sl2 F) uE1p = 0 := by
  rw [sl2g_coords h2]
  simp only [wE1, uE1p, coords_linComb h2, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Fin.reduceFinMk, Fin.reduceEq]
  ring

lemma g_wE0_self (h2 : (2 : F) ≠ 0) : sl2g (wE0 : Sl2 F) wE0 = 2 := by
  rw [sl2g_coords h2]
  simp only [wE0, coords_linComb h2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk,
    Fin.reduceEq]
  ring

lemma g_wE1_self (h2 : (2 : F) ≠ 0) : sl2g (wE1 : Sl2 F) wE1 = 2 := by
  rw [sl2g_coords h2]
  simp only [wE1, coords_linComb h2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk,
    Fin.reduceEq]
  ring

lemma br_wE0_uE0p (h2 : (2 : F) ≠ 0) :
    br (wE0 : Sl2 F) uE0p = (2 : F) • uE0p := by
  apply eq_of_coords_eq h2
  funext i
  rw [coords_br h2, coords_smul]
  simp only [wE0, uE0p, coords_linComb h2, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk, Fin.reduceEq] <;> ring

lemma br_wE0_uE0m (h2 : (2 : F) ≠ 0) :
    br (wE0 : Sl2 F) uE0m = (-2 : F) • uE0m := by
  apply eq_of_coords_eq h2
  funext i
  rw [coords_br h2, coords_smul]
  simp only [wE0, uE0m, coords_linComb h2, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk, Fin.reduceEq] <;> ring

lemma br_wE1_uE1p (h2 : (2 : F) ≠ 0) :
    br (wE1 : Sl2 F) uE1p = (-2 : F) • uE1p := by
  apply eq_of_coords_eq h2
  funext i
  rw [coords_br h2, coords_smul]
  simp only [wE1, uE1p, coords_linComb h2, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk, Fin.reduceEq] <;> ring

lemma linForm_eq_zero_of_three (h2 : (2 : F) ≠ 0) (δ : Sl2 F →ₗ[F] F)
    (h0p : δ uE0p = 0) (h0m : δ uE0m = 0) (h1p : δ uE1p = 0) : δ = 0 := by
  simp only [uE0p, linForm_linComb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk,
    Fin.reduceEq, zero_mul, one_mul, zero_add] at h0p
  simp only [uE0m, linForm_linComb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk,
    Fin.reduceEq, zero_mul, one_mul, neg_mul, zero_add] at h0m
  simp only [uE1p, linForm_linComb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk,
    Fin.reduceEq, zero_mul, one_mul, zero_add, add_zero] at h1p
  have hδ1 : δ eb1 = 0 := by
    have hh : (2 : F) * δ eb1 = 0 := by
      linear_combination h0p + h0m
    exact (mul_eq_zero.mp hh).resolve_left h2
  have hδ2 : δ eb2 = 0 := by
    linear_combination h0p - hδ1
  have hδ0 : δ eb0 = 0 := by
    linear_combination h1p - hδ2
  apply linForm_ext_eb h2
  intro i
  fin_cases i
  · change δ eb0 = 0
    exact hδ0
  · change δ eb1 = 0
    exact hδ1
  · change δ eb2 = 0
    exact hδ2

lemma ratio12_eq (h2 : (2 : F) ≠ 0) {c1 c2 c3 l1 l2 l3 : F}
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 τ : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3)
    (hψ : ∀ x y z, ψ ![x, y, z] = τ (FcFn c1 c2 c3 x y z)) :
    l2 • τ1 = l1 • τ2 := by
  by_cases hz12 : l1 = 0 ∧ l2 = 0
  · rw [hz12.1, hz12.2]
    simp only [zero_smul]
  · have hl : l1 ≠ 0 ∨ l2 ≠ 0 := by
      by_cases hl1 : l1 = 0
      · exact Or.inr (fun hl2 => hz12 ⟨hl1, hl2⟩)
      · exact Or.inl hl1
    have hδ : l2 • τ1 - l1 • τ2 = 0 := by
      apply linForm_eq_zero_of_three h2
      · simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using
          ratio12_on_eigen h2 hz hψ (g_wE0_uE0p h2) (br_wE0_uE0p h2) h2 hl
      · simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using
          ratio12_on_eigen h2 hz hψ (g_wE0_uE0m h2) (br_wE0_uE0m h2)
            (neg_ne_zero.mpr h2) hl
      · simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using
          ratio12_on_eigen h2 hz hψ (g_wE1_uE1p h2) (br_wE1_uE1p h2)
            (neg_ne_zero.mpr h2) hl
    exact sub_eq_zero.mp hδ

lemma ratio13_eq (h2 : (2 : F) ≠ 0) {c1 c2 c3 l1 l2 l3 : F}
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 τ : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3)
    (hψ : ∀ x y z, ψ ![x, y, z] = τ (FcFn c1 c2 c3 x y z)) :
    l3 • τ1 = l1 • τ3 := by
  by_cases hz13 : l1 = 0 ∧ l3 = 0
  · rw [hz13.1, hz13.2]
    simp only [zero_smul]
  · have hl : l1 ≠ 0 ∨ l3 ≠ 0 := by
      by_cases hl1 : l1 = 0
      · exact Or.inr (fun hl3 => hz13 ⟨hl1, hl3⟩)
      · exact Or.inl hl1
    have hδ : l3 • τ1 - l1 • τ3 = 0 := by
      apply linForm_eq_zero_of_three h2
      · simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using
          ratio13_on_eigen h2 hz hψ (g_wE0_uE0p h2) (br_wE0_uE0p h2) h2 hl
      · simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using
          ratio13_on_eigen h2 hz hψ (g_wE0_uE0m h2) (br_wE0_uE0m h2)
            (neg_ne_zero.mpr h2) hl
      · simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using
          ratio13_on_eigen h2 hz hψ (g_wE1_uE1p h2) (br_wE1_uE1p h2)
            (neg_ne_zero.mpr h2) hl
    exact sub_eq_zero.mp hδ

lemma ratio23_eq (h2 : (2 : F) ≠ 0) {c1 c2 c3 l1 l2 l3 : F}
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 τ : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3)
    (hψ : ∀ x y z, ψ ![x, y, z] = τ (FcFn c1 c2 c3 x y z)) :
    l3 • τ2 = l2 • τ3 := by
  by_cases hz23 : l2 = 0 ∧ l3 = 0
  · rw [hz23.1, hz23.2]
    simp only [zero_smul]
  · have hl : l2 ≠ 0 ∨ l3 ≠ 0 := by
      by_cases hl2 : l2 = 0
      · exact Or.inr (fun hl3 => hz23 ⟨hl2, hl3⟩)
      · exact Or.inl hl2
    have hδ : l3 • τ2 - l2 • τ3 = 0 := by
      apply linForm_eq_zero_of_three h2
      · simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using
          ratio23_on_eigen h2 hz hψ (g_wE0_uE0p h2) (br_wE0_uE0p h2) h2 hl
      · simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using
          ratio23_on_eigen h2 hz hψ (g_wE0_uE0m h2) (br_wE0_uE0m h2)
            (neg_ne_zero.mpr h2) hl
      · simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using
          ratio23_on_eigen h2 hz hψ (g_wE1_uE1p h2) (br_wE1_uE1p h2)
            (neg_ne_zero.mpr h2) hl
    exact sub_eq_zero.mp hδ

lemma psi_eq_fc_of_c_ne (h2 : (2 : F) ≠ 0) {c1 c2 c3 l1 l2 l3 : F}
    (hc : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) (hcsum : c1 + c2 + c3 = 0)
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3) :
    ∃ τ : Sl2 F →ₗ[F] F, ∀ x y z,
      ψ ![x, y, z] = τ (FcFn c1 c2 c3 x y z) := by
  have hchar : ¬ CharP F 2 := by
    intro h
    letI : CharP F 2 := h
    exact h2 (CharP.cast_eq_zero F 2)
  apply paper_lem_F0_form F hchar c1 c2 c3 hc hcsum ψ
  intro x y z hzero
  have h := hz 0 0 0 x y z (by simpa only [model, zero_mul, zero_smul, add_zero])
  simpa only [zero_mul, zero_add, add_zero] using h

lemma psi_eq_zero_of_c_zero {c1 c2 c3 l1 l2 l3 : F}
    (hc1 : c1 = 0) (hc2 : c2 = 0) (hc3 : c3 = 0)
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3) (x y z : Sl2 F) :
    ψ ![x, y, z] = 0 := by
  subst c1
  subst c2
  subst c3
  have hm : model 0 0 0 l1 l2 l3 0 0 0 x y z = 0 := by
    simp only [model, FcFn, zero_mul, zero_smul, add_zero]
  have h := hz 0 0 0 x y z hm
  simpa only [zero_mul, zero_add, add_zero] using h

lemma exists_tau_of_ratios {l1 l2 l3 : F} (τ1 τ2 τ3 : Sl2 F →ₗ[F] F)
    (hz1 : l1 = 0 → τ1 = 0) (hz2 : l2 = 0 → τ2 = 0)
    (hz3 : l3 = 0 → τ3 = 0)
    (h12 : l2 • τ1 = l1 • τ2) (h13 : l3 • τ1 = l1 • τ3)
    (h23 : l3 • τ2 = l2 • τ3) :
    ∃ τ : Sl2 F →ₗ[F] F, τ1 = l1 • τ ∧ τ2 = l2 • τ ∧ τ3 = l3 • τ := by
  by_cases hl1 : l1 = 0
  · by_cases hl2 : l2 = 0
    · by_cases hl3 : l3 = 0
      · refine ⟨0, ?_, ?_, ?_⟩
        · simp only [hz1 hl1, zero_smul, smul_zero]
        · simp only [hz2 hl2, zero_smul, smul_zero]
        · simp only [hz3 hl3, zero_smul, smul_zero]
      · refine ⟨l3⁻¹ • τ3, ?_, ?_, ?_⟩
        · simp only [hz1 hl1, hl1, zero_smul]
        · simp only [hz2 hl2, hl2, zero_smul]
        · rw [smul_smul, mul_inv_cancel₀ hl3, one_smul]
    · refine ⟨l2⁻¹ • τ2, ?_, ?_, ?_⟩
      · simp only [hz1 hl1, hl1, zero_smul]
      · rw [smul_smul, mul_inv_cancel₀ hl2, one_smul]
      · calc
          τ3 = l2⁻¹ • (l2 • τ3) := by rw [smul_smul, inv_mul_cancel₀ hl2, one_smul]
          _ = l2⁻¹ • (l3 • τ2) := by rw [← h23]
          _ = l3 • (l2⁻¹ • τ2) := by
            rw [smul_smul, smul_smul, mul_comm l2⁻¹ l3]
  · refine ⟨l1⁻¹ • τ1, ?_, ?_, ?_⟩
    · rw [smul_smul, mul_inv_cancel₀ hl1, one_smul]
    · calc
        τ2 = l1⁻¹ • (l1 • τ2) := by rw [smul_smul, inv_mul_cancel₀ hl1, one_smul]
        _ = l1⁻¹ • (l2 • τ1) := by rw [← h12]
        _ = l2 • (l1⁻¹ • τ1) := by
          rw [smul_smul, smul_smul, mul_comm l1⁻¹ l2]
    · calc
        τ3 = l1⁻¹ • (l1 • τ3) := by rw [smul_smul, inv_mul_cancel₀ hl1, one_smul]
        _ = l1⁻¹ • (l3 • τ1) := by rw [← h13]
        _ = l3 • (l1⁻¹ • τ1) := by
          rw [smul_smul, smul_smul, mul_comm l1⁻¹ l3]

/-- Complete solution of the reduced zero-preservation problem. -/
theorem exists_tau_of_reduced (h2 : (2 : F) ≠ 0) {c1 c2 c3 l1 l2 l3 : F}
    (hcsum : c1 + c2 + c3 = 0) (hlsum : l1 - l2 + l3 = 0)
    {ψ : MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F}
    {τ1 τ2 τ3 : Sl2 F →ₗ[F] F}
    (hz : Reduced c1 c2 c3 l1 l2 l3 ψ τ1 τ2 τ3)
    (hz1 : l1 = 0 → τ1 = 0) (hz2 : l2 = 0 → τ2 = 0)
    (hz3 : l3 = 0 → τ3 = 0) :
    ∃ τ : Sl2 F →ₗ[F] F, τ1 = l1 • τ ∧ τ2 = l2 • τ ∧ τ3 = l3 • τ ∧
      ∀ x y z, ψ ![x, y, z] = τ (FcFn c1 c2 c3 x y z) := by
  obtain ⟨τ0, hψ⟩ : ∃ τ0 : Sl2 F →ₗ[F] F, ∀ x y z,
      ψ ![x, y, z] = τ0 (FcFn c1 c2 c3 x y z) := by
    by_cases hc : c1 = 0 ∧ c2 = 0 ∧ c3 = 0
    · refine ⟨0, ?_⟩
      intro x y z
      rw [psi_eq_zero_of_c_zero hc.1 hc.2.1 hc.2.2 hz, LinearMap.zero_apply]
    · have hc' : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 := by
        by_cases hc1 : c1 = 0
        · by_cases hc2 : c2 = 0
          · exact Or.inr (Or.inr (fun hc3 => hc ⟨hc1, hc2, hc3⟩))
          · exact Or.inr (Or.inl hc2)
        · exact Or.inl hc1
      exact psi_eq_fc_of_c_ne h2 hc' hcsum hz
  by_cases hall : l1 = 0 ∧ l2 = 0 ∧ l3 = 0
  · refine ⟨τ0, ?_, ?_, ?_, hψ⟩
    · simp only [hz1 hall.1, hall.1, zero_smul]
    · simp only [hz2 hall.2.1, hall.2.1, zero_smul]
    · simp only [hz3 hall.2.2, hall.2.2, zero_smul]
  · have hl : l1 ≠ 0 ∨ l2 ≠ 0 ∨ l3 ≠ 0 := by
      by_cases hl1 : l1 = 0
      · by_cases hl2 : l2 = 0
        · exact Or.inr (Or.inr (fun hl3 => hall ⟨hl1, hl2, hl3⟩))
        · exact Or.inr (Or.inl hl2)
      · exact Or.inl hl1
    have hl12 : l1 ≠ 0 ∨ l2 ≠ 0 := by
      by_cases hl1 : l1 = 0
      · by_cases hl2 : l2 = 0
        · have hl3 : l3 = 0 := by linear_combination hlsum - hl1 + hl2
          exact False.elim (hall ⟨hl1, hl2, hl3⟩)
        · exact Or.inr hl2
      · exact Or.inl hl1
    have hl13 : l1 ≠ 0 ∨ l3 ≠ 0 := by
      by_cases hl1 : l1 = 0
      · by_cases hl3 : l3 = 0
        · have hl2 : l2 = 0 := by linear_combination -hlsum + hl1 + hl3
          exact False.elim (hall ⟨hl1, hl2, hl3⟩)
        · exact Or.inr hl3
      · exact Or.inl hl1
    have hl23 : l2 ≠ 0 ∨ l3 ≠ 0 := by
      by_cases hl2 : l2 = 0
      · by_cases hl3 : l3 = 0
        · have hl1 : l1 = 0 := by linear_combination hlsum + hl2 - hl3
          exact False.elim (hall ⟨hl1, hl2, hl3⟩)
        · exact Or.inr hl3
      · exact Or.inl hl2
    have h12 := ratio12_eq h2 hz hψ
    have h13 := ratio13_eq h2 hz hψ
    have h23 := ratio23_eq h2 hz hψ
    obtain ⟨τ, hτ1, hτ2, hτ3⟩ := exists_tau_of_ratios τ1 τ2 τ3 hz1 hz2 hz3 h12 h13 h23
    by_cases hc : c1 = 0 ∧ c2 = 0 ∧ c3 = 0
    · refine ⟨τ, hτ1, hτ2, hτ3, ?_⟩
      intro x y z
      rw [psi_eq_zero_of_c_zero hc.1 hc.2.1 hc.2.2 hz]
      rw [hc.1, hc.2.1, hc.2.2]
      simp only [FcFn, zero_mul, zero_smul, add_zero, map_zero]
    · have hτ : τ0 = τ := by
        by_cases hc3 : c3 = 0
        · by_cases hc2 : c2 = 0
          · have hc1 : c1 ≠ 0 := fun hc1 => hc ⟨hc1, hc2, hc3⟩
            have hδ : τ0 - τ = 0 := by
              apply linForm_eq_zero_of_three h2
              · have h := compare_011 h2 hz hψ hτ2 hτ3 (g_wE0_uE0p h2)
                  (br_wE0_uE0p h2) h2 hl23
                rw [g_wE0_self h2] at h
                have hf : c1 * (2 : F) ≠ 0 := mul_ne_zero hc1 h2
                have hu := (mul_eq_zero.mp h).resolve_left hf
                simpa only [LinearMap.sub_apply] using hu
              · have h := compare_011 h2 hz hψ hτ2 hτ3 (g_wE0_uE0m h2)
                  (br_wE0_uE0m h2) (neg_ne_zero.mpr h2) hl23
                rw [g_wE0_self h2] at h
                have hf : c1 * (2 : F) ≠ 0 := mul_ne_zero hc1 h2
                have hu := (mul_eq_zero.mp h).resolve_left hf
                simpa only [LinearMap.sub_apply] using hu
              · have h := compare_011 h2 hz hψ hτ2 hτ3 (g_wE1_uE1p h2)
                  (br_wE1_uE1p h2) (neg_ne_zero.mpr h2) hl23
                rw [g_wE1_self h2] at h
                have hf : c1 * (2 : F) ≠ 0 := mul_ne_zero hc1 h2
                have hu := (mul_eq_zero.mp h).resolve_left hf
                simpa only [LinearMap.sub_apply] using hu
            exact sub_eq_zero.mp hδ
          · have hδ : τ0 - τ = 0 := by
              apply linForm_eq_zero_of_three h2
              · have h := compare_101 h2 hz hψ hτ1 hτ3 (g_wE0_uE0p h2)
                  (br_wE0_uE0p h2) h2 hl13
                rw [g_wE0_self h2] at h
                have hf : c2 * (2 : F) ≠ 0 := mul_ne_zero hc2 h2
                have hu := (mul_eq_zero.mp h).resolve_left hf
                simpa only [LinearMap.sub_apply] using hu
              · have h := compare_101 h2 hz hψ hτ1 hτ3 (g_wE0_uE0m h2)
                  (br_wE0_uE0m h2) (neg_ne_zero.mpr h2) hl13
                rw [g_wE0_self h2] at h
                have hf : c2 * (2 : F) ≠ 0 := mul_ne_zero hc2 h2
                have hu := (mul_eq_zero.mp h).resolve_left hf
                simpa only [LinearMap.sub_apply] using hu
              · have h := compare_101 h2 hz hψ hτ1 hτ3 (g_wE1_uE1p h2)
                  (br_wE1_uE1p h2) (neg_ne_zero.mpr h2) hl13
                rw [g_wE1_self h2] at h
                have hf : c2 * (2 : F) ≠ 0 := mul_ne_zero hc2 h2
                have hu := (mul_eq_zero.mp h).resolve_left hf
                simpa only [LinearMap.sub_apply] using hu
            exact sub_eq_zero.mp hδ
        · have hδ : τ0 - τ = 0 := by
            apply linForm_eq_zero_of_three h2
            · have h := compare_120 h2 hz hψ hτ1 hτ2 (g_wE0_uE0p h2)
                (br_wE0_uE0p h2) h2 hl12
              rw [g_wE0_self h2] at h
              have hf : c3 * (2 : F) ≠ 0 := mul_ne_zero hc3 h2
              have hu := (mul_eq_zero.mp h).resolve_left hf
              simpa only [LinearMap.sub_apply] using hu
            · have h := compare_120 h2 hz hψ hτ1 hτ2 (g_wE0_uE0m h2)
                (br_wE0_uE0m h2) (neg_ne_zero.mpr h2) hl12
              rw [g_wE0_self h2] at h
              have hf : c3 * (2 : F) ≠ 0 := mul_ne_zero hc3 h2
              have hu := (mul_eq_zero.mp h).resolve_left hf
              simpa only [LinearMap.sub_apply] using hu
            · have h := compare_120 h2 hz hψ hτ1 hτ2 (g_wE1_uE1p h2)
                (br_wE1_uE1p h2) (neg_ne_zero.mpr h2) hl12
              rw [g_wE1_self h2] at h
              have hf : c3 * (2 : F) ≠ 0 := mul_ne_zero hc3 h2
              have hu := (mul_eq_zero.mp h).resolve_left hf
              simpa only [LinearMap.sub_apply] using hu
          exact sub_eq_zero.mp hδ
      refine ⟨τ, hτ1, hτ2, hτ3, ?_⟩
      rw [← hτ]
      exact hψ

end Zpd.FZPDM2.TraceZeroOdd

/-! ## Source: `OddBridge.lean` -/

/-!
# Scalar/traceless bridge for the odd trace-zero plane

This file expands a scalar trilinear form on `M₂` into its three mixed terms
and its restriction to `sl₂`.  It also proves the elementary fact that an
alternating bilinear form on `sl₂` factors through the Lie bracket.
-/

open Matrix
namespace Zpd.FZPDM2.TraceZeroOdd

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperDeg3
open Zpd.FZPDM2.M8 Zpd.FZPDM2.M9

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

variable {F : Type*} [Field F]

abbrev ML3 (F : Type*) [Field F] :=
  MultilinearMap (RingHom.id F) (fun _ : Fin 3 => M2 F) F

lemma update_trip3_zero' {X : Type*} (x y z w : X) :
    Function.update (trip3 x y z) 0 w = trip3 w y z := by
  funext i
  fin_cases i <;> rfl

lemma update_trip3_one' {X : Type*} (x y z w : X) :
    Function.update (trip3 x y z) 1 w = trip3 x w z := by
  funext i
  fin_cases i <;> rfl

lemma update_trip3_two' {X : Type*} (x y z w : X) :
    Function.update (trip3 x y z) 2 w = trip3 x y w := by
  funext i
  fin_cases i <;> rfl

lemma phi_add_zero (φ : ML3 F) (a a' b c : M2 F) :
    φ (trip3 (a + a') b c) = φ (trip3 a b c) + φ (trip3 a' b c) := by
  have h := φ.map_update_add (trip3 a b c) 0 a a'
  rw [update_trip3_zero', update_trip3_zero', update_trip3_zero'] at h
  exact h

lemma phi_add_one (φ : ML3 F) (a b b' c : M2 F) :
    φ (trip3 a (b + b') c) = φ (trip3 a b c) + φ (trip3 a b' c) := by
  have h := φ.map_update_add (trip3 a b c) 1 b b'
  rw [update_trip3_one', update_trip3_one', update_trip3_one'] at h
  exact h

lemma phi_add_two (φ : ML3 F) (a b c c' : M2 F) :
    φ (trip3 a b (c + c')) = φ (trip3 a b c) + φ (trip3 a b c') := by
  have h := φ.map_update_add (trip3 a b c) 2 c c'
  rw [update_trip3_two', update_trip3_two', update_trip3_two'] at h
  exact h

lemma phi_smul_zero (φ : ML3 F) (a b c : M2 F) (r : F) :
    φ (trip3 (r • a) b c) = r * φ (trip3 a b c) := by
  have h := φ.map_update_smul (trip3 a b c) 0 r a
  rw [update_trip3_zero', update_trip3_zero'] at h
  simpa only [RingHom.id_apply, smul_eq_mul] using h

lemma phi_smul_one (φ : ML3 F) (a b c : M2 F) (r : F) :
    φ (trip3 a (r • b) c) = r * φ (trip3 a b c) := by
  have h := φ.map_update_smul (trip3 a b c) 1 r b
  rw [update_trip3_one', update_trip3_one'] at h
  simpa only [RingHom.id_apply, smul_eq_mul] using h

lemma phi_smul_two (φ : ML3 F) (a b c : M2 F) (r : F) :
    φ (trip3 a b (r • c)) = r * φ (trip3 a b c) := by
  have h := φ.map_update_smul (trip3 a b c) 2 r c
  rw [update_trip3_two', update_trip3_two'] at h
  simpa only [RingHom.id_apply, smul_eq_mul] using h

/-- The scalar part of a matrix, so that `a = sp a • I + tp a`. -/
noncomputable def sp (a : M2 F) : F := (2 : F)⁻¹ * traceM a

/-- The traceless part of a matrix. -/
noncomputable def tp (h2 : (2 : F) ≠ 0) (a : M2 F) : Sl2 F :=
  ⟨a - sp a • (1 : M2 F), by
    change traceM (a - sp a • (1 : M2 F)) = 0
    simp only [traceM, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.reduceFinMk, Fin.reduceEq, ite_true, smul_eq_mul, sp]
    field_simp [h2]
    ring⟩

lemma eq_sp_tp (h2 : (2 : F) ≠ 0) (a : M2 F) :
    a = sp a • (1 : M2 F) + (tp h2 a : M2 F) := by
  change a = sp a • (1 : M2 F) + (a - sp a • (1 : M2 F))
  abel

/-- The trace identity, with the right side identified with `model`. -/
lemma eval_decomp (h2 : (2 : F) ≠ 0) (hchar : ¬ CharP F 2)
    (A B C D : F) (hα : traceZeroAlpha (F := F) A B C D ≠ 0)
    (a0 b0 c0 : F) (x y z : Sl2 F) :
    eval3 (traceZeroAlpha A B C D)
        (trip3 (a0 • (1 : M2 F) + x) (b0 • (1 : M2 F) + y)
          (c0 • (1 : M2 F) + z)) =
      (model (A - C + D) (-A + B + C) (-B - D) (A + C + D) (A + B + C)
        (B - D) a0 b0 c0 x y z).1 := by
  have H := paper_lem_trace_identity F hchar A B C D hα
    (a0 • (1 : M2 F) + x) (b0 • (1 : M2 F) + y) (c0 • (1 : M2 F) + z)
    a0 b0 c0 x y z rfl rfl rfl x.2 y.2 z.2
  dsimp only at H
  rw [vec3_eq_trip3'] at H
  rw [H.2.2]
  simp only [model, FcFn, Submodule.coe_add, Submodule.coe_smul, sl2g, br_coe h2]

lemma sl2g_zero_left (x : Sl2 F) : sl2g 0 x = 0 := by
  simp only [sl2g, Submodule.coe_zero, zero_mul, traceM, Matrix.zero_apply, add_zero]

lemma sl2g_zero_right (x : Sl2 F) : sl2g x 0 = 0 := by
  simp only [sl2g, Submodule.coe_zero, mul_zero, traceM, Matrix.zero_apply, add_zero]

lemma br_zero_left (h2 : (2 : F) ≠ 0) (x : Sl2 F) : br 0 x = 0 := by
  apply Subtype.ext
  change (br 0 x).1 = (0 : M2 F)
  rw [br_coe h2]
  simp only [Submodule.coe_zero, zero_mul, mul_zero, sub_self]

lemma br_zero_right (h2 : (2 : F) ≠ 0) (x : Sl2 F) : br x 0 = 0 := by
  apply Subtype.ext
  change (br x 0).1 = (0 : M2 F)
  rw [br_coe h2]
  simp only [Submodule.coe_zero, zero_mul, mul_zero, sub_self]

lemma model_one_left (h2 : (2 : F) ≠ 0) (c1 c2 c3 l1 l2 l3 : F) (y z : Sl2 F) :
    model c1 c2 c3 l1 l2 l3 1 0 0 0 y z = l1 • br y z := by
  simp only [model, FcFn, sl2g_zero_left, sl2g_zero_right, br_zero_left h2,
    br_zero_right h2, zero_mul, mul_zero, one_mul, zero_smul, smul_zero, one_smul,
    add_zero, zero_add]

lemma model_one_mid (h2 : (2 : F) ≠ 0) (c1 c2 c3 l1 l2 l3 : F) (x z : Sl2 F) :
    model c1 c2 c3 l1 l2 l3 0 1 0 x 0 z = l2 • br x z := by
  simp only [model, FcFn, sl2g_zero_left, sl2g_zero_right, br_zero_left h2,
    br_zero_right h2, zero_mul, mul_zero, one_mul, zero_smul, smul_zero, one_smul,
    add_zero, zero_add]

lemma model_one_right (h2 : (2 : F) ≠ 0) (c1 c2 c3 l1 l2 l3 : F) (x y : Sl2 F) :
    model c1 c2 c3 l1 l2 l3 0 0 1 x y 0 = l3 • br x y := by
  simp only [model, FcFn, sl2g_zero_left, sl2g_zero_right, br_zero_left h2,
    br_zero_right h2, zero_mul, mul_zero, one_mul, zero_smul, smul_zero, one_smul,
    add_zero, zero_add]

lemma eval_one_left (h2 : (2 : F) ≠ 0) (hchar : ¬ CharP F 2)
    (A B C D : F) (hα : traceZeroAlpha (F := F) A B C D ≠ 0) (y z : Sl2 F) :
    eval3 (traceZeroAlpha A B C D) (trip3 1 y z) =
      ((A + C + D) • br y z : Sl2 F).1 := by
  have h := eval_decomp h2 hchar A B C D hα 1 0 0 0 y z
  simpa only [one_smul, zero_smul, add_zero, zero_add, Submodule.coe_zero,
    model_one_left h2] using h

lemma eval_one_mid (h2 : (2 : F) ≠ 0) (hchar : ¬ CharP F 2)
    (A B C D : F) (hα : traceZeroAlpha (F := F) A B C D ≠ 0) (x z : Sl2 F) :
    eval3 (traceZeroAlpha A B C D) (trip3 x 1 z) =
      ((A + B + C) • br x z : Sl2 F).1 := by
  have h := eval_decomp h2 hchar A B C D hα 0 1 0 x 0 z
  simpa only [one_smul, zero_smul, add_zero, zero_add, Submodule.coe_zero,
    model_one_mid h2] using h

lemma eval_one_right (h2 : (2 : F) ≠ 0) (hchar : ¬ CharP F 2)
    (A B C D : F) (hα : traceZeroAlpha (F := F) A B C D ≠ 0) (x y : Sl2 F) :
    eval3 (traceZeroAlpha A B C D) (trip3 x y 1) =
      ((B - D) • br x y : Sl2 F).1 := by
  have h := eval_decomp h2 hchar A B C D hα 0 0 1 x y 0
  simpa only [one_smul, zero_smul, add_zero, zero_add, Submodule.coe_zero,
    model_one_right h2] using h

/-- The trace-zero evaluation vanishes when the first two inputs are `I`. -/
lemma eval_zero_00 (A B C D : F) (z : M2 F) :
    eval3 (traceZeroAlpha A B C D) (trip3 1 1 z) = 0 := by
  rw [eval3_traceZero_trip3]
  simp only [one_mul, mul_one]
  module

/-- The trace-zero evaluation vanishes when the outer two inputs are `I`. -/
lemma eval_zero_0mid (A B C D : F) (y : M2 F) :
    eval3 (traceZeroAlpha A B C D) (trip3 1 y 1) = 0 := by
  rw [eval3_traceZero_trip3]
  simp only [one_mul, mul_one]
  module

/-- The trace-zero evaluation vanishes when the last two inputs are `I`. -/
lemma eval_zero_mid0 (A B C D : F) (x : M2 F) :
    eval3 (traceZeroAlpha A B C D) (trip3 x 1 1) = 0 := by
  rw [eval3_traceZero_trip3]
  simp only [one_mul, mul_one]
  module

/-- The three mixed bilinear terms in the scalar/traceless expansion. -/
noncomputable def B1 (φ : ML3 F) : Sl2 F →ₗ[F] Sl2 F →ₗ[F] F :=
  LinearMap.mk₂ F (fun y z => φ (trip3 1 y z))
    (fun y y' z => phi_add_one φ 1 y y' z)
    (fun r y z => phi_smul_one φ 1 y z r)
    (fun y z z' => phi_add_two φ 1 y z z')
    (fun r y z => phi_smul_two φ 1 y z r)

noncomputable def B2 (φ : ML3 F) : Sl2 F →ₗ[F] Sl2 F →ₗ[F] F :=
  LinearMap.mk₂ F (fun x z => φ (trip3 x 1 z))
    (fun x x' z => phi_add_zero φ x x' 1 z)
    (fun r x z => phi_smul_zero φ x 1 z r)
    (fun x z z' => phi_add_two φ x 1 z z')
    (fun r x z => phi_smul_two φ x 1 z r)

noncomputable def B3 (φ : ML3 F) : Sl2 F →ₗ[F] Sl2 F →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => φ (trip3 x y 1))
    (fun x x' y => phi_add_zero φ x x' y 1)
    (fun r x y => phi_smul_zero φ x y 1 r)
    (fun x y y' => phi_add_one φ x y y' 1)
    (fun r x y => phi_smul_one φ x y 1 r)

@[simp] lemma B1_apply (φ : ML3 F) (y z : Sl2 F) :
    B1 φ y z = φ (trip3 1 y z) := rfl
@[simp] lemma B2_apply (φ : ML3 F) (x z : Sl2 F) :
    B2 φ x z = φ (trip3 x 1 z) := rfl
@[simp] lemma B3_apply (φ : ML3 F) (x y : Sl2 F) :
    B3 φ x y = φ (trip3 x y 1) := rfl

/-- Restriction of a scalar trilinear form to `sl₂`. -/
noncomputable def psi (φ : ML3 F) :
    MultilinearMap (RingHom.id F) (fun _ : Fin 3 => Sl2 F) F :=
  φ.compLinearMap (fun _ => Submodule.subtype (Sl2 F))

lemma psi_apply (φ : ML3 F) (x y z : Sl2 F) :
    psi φ ![x, y, z] = φ (trip3 x y z) := by
  rw [vec3_eq_trip3', psi, MultilinearMap.compLinearMap_apply]
  apply congrArg φ
  funext i
  fin_cases i <;> rfl

/-- The scalar/traceless expansion of `φ`. -/
lemma phi_decomp (A B C D : F) (φ : ML3 F)
    (hφ : ∀ v, eval3 (traceZeroAlpha A B C D) v = 0 → φ v = 0)
    (a0 b0 c0 : F) (x y z : Sl2 F) :
    φ (trip3 (a0 • (1 : M2 F) + x) (b0 • (1 : M2 F) + y)
        (c0 • (1 : M2 F) + z)) =
      a0 * B1 φ y z + b0 * B2 φ x z + c0 * B3 φ x y + psi φ ![x, y, z] := by
  have hII : ∀ w : M2 F, φ (trip3 1 1 w) = 0 := by
    intro w
    exact hφ _ (eval_zero_00 A B C D w)
  have hImI : ∀ w : M2 F, φ (trip3 1 w 1) = 0 := by
    intro w
    exact hφ _ (eval_zero_0mid A B C D w)
  have hmII : ∀ w : M2 F, φ (trip3 w 1 1) = 0 := by
    intro w
    exact hφ _ (eval_zero_mid0 A B C D w)
  simp only [phi_add_zero, phi_add_one, phi_add_two, phi_smul_zero, phi_smul_one,
    phi_smul_two, B1_apply, B2_apply, B3_apply, psi_apply, hII, hImI, hmII,
    mul_zero, zero_mul, add_zero, zero_add]
  ring

/-- Expansion of a bilinear form in the explicit `eb` basis. -/
lemma bilin_expand (h2 : (2 : F) ≠ 0) (B : Sl2 F →ₗ[F] Sl2 F →ₗ[F] F)
    (x y : Sl2 F) :
    B x y = ∑ i : Fin 3, ∑ j : Fin 3,
      coords x i * coords y j * B (eb i) (eb j) := by
  conv_lhs =>
    rw [← eq_linComb_coords h2 x, ← eq_linComb_coords h2 y]
  simp only [linComb, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    RingHom.id_apply, Fin.sum_univ_three, eb_zero, eb_one, eb_two, smul_eq_mul]
  ring

/-- The functional on brackets associated to an alternating bilinear form. -/
noncomputable def bracketTau (B : Sl2 F →ₗ[F] Sl2 F →ₗ[F] F) : Sl2 F →ₗ[F] F :=
  linFormFrom ![ -(B eb1 eb2) * (2 : F)⁻¹,
    (B eb0 eb2) * (2 : F)⁻¹, (B eb0 eb1) * (2 : F)⁻¹]

/-- An alternating bilinear form on `sl₂` factors through the bracket. -/
lemma bracketTau_apply (h2 : (2 : F) ≠ 0) (B : Sl2 F →ₗ[F] Sl2 F →ₗ[F] F)
    (halt : ∀ x, B x x = 0) (x y : Sl2 F) :
    B x y = bracketTau B (br x y) := by
  have hanti : ∀ u v : Sl2 F, B v u = - B u v := by
    intro u v
    have h := halt (u + v)
    simp only [map_add, LinearMap.add_apply] at h
    rw [halt u, halt v] at h
    linear_combination h
  have h00 := halt eb0
  have h11 := halt eb1
  have h22 := halt eb2
  have h10 := hanti eb0 eb1
  have h20 := hanti eb0 eb2
  have h21 := hanti eb1 eb2
  rw [bilin_expand h2, bracketTau, linFormFrom_apply]
  simp only [coords_br h2, Fin.sum_univ_three, eb_zero, eb_one, eb_two,
    h00, h11, h22, h10,
    h20, h21, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Fin.reduceFinMk, Fin.reduceEq]
  field_simp [h2]
  ring

end Zpd.FZPDM2.TraceZeroOdd

/-! ## Source: `OddMain.lean` -/

/-!
# `prop:trace-zero-odd`

The main theorem follows from the reduced zero-preservation theorem and the
scalar/traceless bridge in `OddBridge`.
-/

open Matrix
namespace Zpd.FZPDM2.TraceZeroOdd

open Zpd Zpd.FzpdM2 Zpd.FZPDM2 Zpd.FZPDM2.PaperDeg3
open Zpd.FZPDM2.M8 Zpd.FZPDM2.M9

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 12000

/-- Every nonzero form in the trace-zero plane is `f`-ZPD in characteristic
different from two. -/
theorem paper_prop_trace_zero_odd : Zpd.FzpdM2.Statement_trace_zero_odd := by
  classical
  intro F _ hchar α hT hα
  rcases hT with ⟨A, B, C, D, rfl⟩
  rw [Zpd.FZPDM2.M7.isFZPD3_iff_toML3]
  intro φ hφ
  have h2 : (2 : F) ≠ 0 := by
    intro hz
    exact hchar ((CharP.charP_iff_prime_eq_zero (R := F) Nat.prime_two).mpr hz)
  have hφ' : ∀ v, eval3 (traceZeroAlpha A B C D) v = 0 → φ v = 0 := by
    intro v hv
    apply hφ
    rw [eval3_eq_toML3]
    exact hv
  let c1 : F := A - C + D
  let c2 : F := -A + B + C
  let c3 : F := -B - D
  let l1 : F := A + C + D
  let l2 : F := A + B + C
  let l3 : F := B - D
  have hcsum : c1 + c2 + c3 = 0 := by
    dsimp only [c1, c2, c3]
    ring
  have hlsum : l1 - l2 + l3 = 0 := by
    dsimp only [l1, l2, l3]
    ring
  let τ1 : Sl2 F →ₗ[F] F := if l1 = 0 then 0 else bracketTau (B1 φ)
  let τ2 : Sl2 F →ₗ[F] F := if l2 = 0 then 0 else bracketTau (B2 φ)
  let τ3 : Sl2 F →ₗ[F] F := if l3 = 0 then 0 else bracketTau (B3 φ)
  have halt1 : ∀ y, B1 φ y y = 0 := by
    intro y
    change φ (trip3 1 y y) = 0
    apply hφ'
    rw [eval_one_left h2 hchar A B C D hα, br_self h2, smul_zero,
      Submodule.coe_zero]
  have halt2 : ∀ x, B2 φ x x = 0 := by
    intro x
    change φ (trip3 x 1 x) = 0
    apply hφ'
    rw [eval_one_mid h2 hchar A B C D hα, br_self h2, smul_zero,
      Submodule.coe_zero]
  have halt3 : ∀ x, B3 φ x x = 0 := by
    intro x
    change φ (trip3 x x 1) = 0
    apply hφ'
    rw [eval_one_right h2 hchar A B C D hα, br_self h2, smul_zero,
      Submodule.coe_zero]
  have hB1 : ∀ y z, B1 φ y z = τ1 (br y z) := by
    intro y z
    by_cases hl1 : l1 = 0
    · have hz : B1 φ y z = 0 := by
        change φ (trip3 1 y z) = 0
        apply hφ'
        rw [show l1 = A + C + D from rfl] at hl1
        rw [eval_one_left h2 hchar A B C D hα, hl1, zero_smul,
          Submodule.coe_zero]
      rw [hz]
      simp only [τ1, hl1, if_pos, LinearMap.zero_apply]
    · simp only [τ1, hl1, if_neg]
      exact bracketTau_apply h2 (B1 φ) halt1 y z
  have hB2 : ∀ x z, B2 φ x z = τ2 (br x z) := by
    intro x z
    by_cases hl2 : l2 = 0
    · have hz : B2 φ x z = 0 := by
        change φ (trip3 x 1 z) = 0
        apply hφ'
        rw [show l2 = A + B + C from rfl] at hl2
        rw [eval_one_mid h2 hchar A B C D hα, hl2, zero_smul,
          Submodule.coe_zero]
      rw [hz]
      simp only [τ2, hl2, if_pos, LinearMap.zero_apply]
    · simp only [τ2, hl2, if_neg]
      exact bracketTau_apply h2 (B2 φ) halt2 x z
  have hB3 : ∀ x y, B3 φ x y = τ3 (br x y) := by
    intro x y
    by_cases hl3 : l3 = 0
    · have hz : B3 φ x y = 0 := by
        change φ (trip3 x y 1) = 0
        apply hφ'
        rw [show l3 = B - D from rfl] at hl3
        rw [eval_one_right h2 hchar A B C D hα, hl3, zero_smul,
          Submodule.coe_zero]
      rw [hz]
      simp only [τ3, hl3, if_pos, LinearMap.zero_apply]
    · simp only [τ3, hl3, if_neg]
      exact bracketTau_apply h2 (B3 φ) halt3 x y
  have hz1 : l1 = 0 → τ1 = 0 := by
    intro hl1
    simp only [τ1, hl1, if_pos]
  have hz2 : l2 = 0 → τ2 = 0 := by
    intro hl2
    simp only [τ2, hl2, if_pos]
  have hz3 : l3 = 0 → τ3 = 0 := by
    intro hl3
    simp only [τ3, hl3, if_pos]
  have hz : Reduced c1 c2 c3 l1 l2 l3 (psi φ) τ1 τ2 τ3 := by
    intro a0 b0 c0 x y z hm
    have hev : eval3 (traceZeroAlpha A B C D)
        (trip3 (a0 • (1 : M2 F) + x) (b0 • (1 : M2 F) + y)
          (c0 • (1 : M2 F) + z)) = 0 := by
      rw [eval_decomp h2 hchar A B C D hα]
      change (model c1 c2 c3 l1 l2 l3 a0 b0 c0 x y z).1 = 0
      rw [hm, Submodule.coe_zero]
    have hp := hφ' _ hev
    have hd := phi_decomp A B C D φ hφ' a0 b0 c0 x y z
    have hd0 : a0 * B1 φ y z + b0 * B2 φ x z + c0 * B3 φ x y +
        psi φ ![x, y, z] = 0 := by
      rw [← hd]
      exact hp
    simpa only [hB1, hB2, hB3] using hd0
  obtain ⟨τ, hτ1, hτ2, hτ3, hψ⟩ :=
    exists_tau_of_reduced h2 hcsum hlsum hz hz1 hz2 hz3
  have hfactor : ∀ (a0 b0 c0 : F) (x y z : Sl2 F),
      φ (trip3 (a0 • (1 : M2 F) + x) (b0 • (1 : M2 F) + y)
        (c0 • (1 : M2 F) + z)) =
        τ (model c1 c2 c3 l1 l2 l3 a0 b0 c0 x y z) := by
    intro a0 b0 c0 x y z
    rw [phi_decomp A B C D φ hφ']
    simp only [hB1, hB2, hB3, hψ, hτ1, hτ2, hτ3, LinearMap.smul_apply,
      smul_eq_mul, model, map_add, map_smul]
    ring
  obtain ⟨τf, hτf⟩ := LinearMap.exists_extend τ
  refine ⟨τf, ?_⟩
  intro v
  have hv : v = trip3 (v 0) (v 1) (v 2) := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  calc
    φ (trip3 (v 0) (v 1) (v 2)) =
        φ (trip3 (sp (v 0) • (1 : M2 F) + tp h2 (v 0))
          (sp (v 1) • (1 : M2 F) + tp h2 (v 1))
          (sp (v 2) • (1 : M2 F) + tp h2 (v 2))) := by
            rw [← eq_sp_tp h2 (v 0), ← eq_sp_tp h2 (v 1), ← eq_sp_tp h2 (v 2)]
    _ = τ (model c1 c2 c3 l1 l2 l3 (sp (v 0)) (sp (v 1)) (sp (v 2))
          (tp h2 (v 0)) (tp h2 (v 1)) (tp h2 (v 2))) :=
      hfactor _ _ _ _ _ _
    _ = τf (model c1 c2 c3 l1 l2 l3 (sp (v 0)) (sp (v 1)) (sp (v 2))
          (tp h2 (v 0)) (tp h2 (v 1)) (tp h2 (v 2))) := by
      have h := congrArg (fun L : Sl2 F →ₗ[F] F =>
        L (model c1 c2 c3 l1 l2 l3 (sp (v 0)) (sp (v 1)) (sp (v 2))
          (tp h2 (v 0)) (tp h2 (v 1)) (tp h2 (v 2)))) hτf
      exact h.symm
    _ = τf (eval3 (traceZeroAlpha A B C D)
          (trip3 (sp (v 0) • (1 : M2 F) + tp h2 (v 0))
            (sp (v 1) • (1 : M2 F) + tp h2 (v 1))
            (sp (v 2) • (1 : M2 F) + tp h2 (v 2)))) := by
      rw [eval_decomp h2 hchar A B C D hα]
    _ = τf (eval3 (traceZeroAlpha A B C D) (trip3 (v 0) (v 1) (v 2))) := by
      rw [← eq_sp_tp h2 (v 0), ← eq_sp_tp h2 (v 1), ← eq_sp_tp h2 (v 2)]
    _ = τf (Zpd.FZPDM2.toML3 (Zpd.FzpdM2.coeffP3 (traceZeroAlpha A B C D))
          (trip3 (v 0) (v 1) (v 2))) := by
      rw [eval3_eq_toML3]

end Zpd.FZPDM2.TraceZeroOdd
