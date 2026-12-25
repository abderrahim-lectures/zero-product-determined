import Research.Zpd.Dim8NonSplit
import Research.Zpd.Dim8Models
import Research.Zpd.Dim8Derivation
import Research.Zpd.Dim8Quadratic

/-!
# Exact defects of `D₈` and `Q_D`

This file formalizes the exact rank, kernel and `W₀` dimensions of the two
eight-dimensional non-split-basic models of `papers/zpd-dim8-nonsplit.tex`:

* `D₈ = M₂(F[ε]/(ε²))` (Theorem `thm:d8`),
* `Q_D = M₂(D)` for a purely inseparable quadratic extension `D/F`
  in characteristic two (Theorem `thm:qd`).

The strategy is entirely explicit linear algebra over an arbitrary field `F`:

1. For any commutative `F`-algebra `R` with `finrank_F R = 2`, the commutator
   subspace of `M₂(R)` is the kernel of the matrix trace and has dimension six.
   Hence `rank T = 14` and `dim ker T = 50` for both models.
2. `dim W₀ ≤ 49` (resp. `≤ 48`) is proved by exhibiting a linear map of rank
   `15` (resp. `16`) that vanishes on `W₀`.
3. `dim W₀ ≥ 49` (resp. `≥ 48`) is proved by writing down explicit linearly
   independent two-sided zero-product tensors.  The certificate is organised
   in four blocks `M₂ ⊕ ε M₂` (resp. `M₂ ⊕ α M₂`), using nine explicit
   two-sided zero pairs in `M₂(F)` and a small triangular matrix of extra
   zero pairs.

No axioms, `sorry`, `admit`, `unsafe` or `native_decide` are used; every
finite computation is an explicit lemma over an arbitrary field.
-/

open scoped TensorProduct
open Matrix Zpd.Models

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.style.openClassical false

namespace Zpd
namespace Dim8Defects

noncomputable section

universe u

/-! ## Commutator subspace of `M₂(R)` for a two-dimensional commutative algebra -/

section Commutator

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R]

/-- The matrix trace as an `F`-linear map `M₂(R) → R`. -/
def traceLin : Matrix (Fin 2) (Fin 2) R →ₗ[F] R where
  toFun A := Matrix.trace A
  map_add' A B := by rw [Matrix.trace_add]
  map_smul' c A := by
    change Matrix.trace (c • A) = c • Matrix.trace A
    rw [Matrix.trace_smul]

@[simp] lemma traceLin_apply (A : Matrix (Fin 2) (Fin 2) R) :
    traceLin (F := F) A = Matrix.trace A := rfl

lemma traceLin_surjective : Function.Surjective (traceLin (F := F) (R := R)) := by
  intro r
  refine ⟨r • (Matrix.single (0 : Fin 2) 0 (1 : R)), ?_⟩
  simp [traceLin, Matrix.trace]

/-- Every commutator in `M₂(R)` has trace zero (cyclicity of the trace). -/
lemma trace_comm_eq_zero (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (A * B - B * A) = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- The commutator subspace of `M₂(R)` is contained in the kernel of the
matrix trace. -/
lemma commutator_le_ker_trace :
    ZpdPaper.commutatorSubspace F (Matrix (Fin 2) (Fin 2) R) ≤
      LinearMap.ker (traceLin (F := F) (R := R)) := by
  rw [ZpdPaper.commutatorSubspace, Submodule.span_le]
  rintro z ⟨A, B, rfl⟩
  change traceLin (A * B - B * A) = 0
  simpa [traceLin] using trace_comm_eq_zero A B

/-- The map `(a,b,d) ↦ a E₁₂ + b E₂₁ + d (E₁₁ - E₂₂)` from `R³` into `M₂(R)`. -/
def phi3 : (R × R × R) →ₗ[F] Matrix (Fin 2) (Fin 2) R where
  toFun p := p.1 • matE (0 : Fin 2) 1 (1 : R) + p.2.1 • matE 1 0 (1 : R)
    + p.2.2 • (matE 0 0 (1 : R) - matE 1 1 (1 : R))
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matE_apply, add_mul, mul_add, add_assoc, add_comm]
  map_smul' c p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matE_apply, smul_add, smul_sub, smul_smul]

lemma phi3_injective : Function.Injective (phi3 (F := F) (R := R)) := by
  intro p q hpq
  have h01 := congrFun (congrFun hpq 0) 1
  have h10 := congrFun (congrFun hpq 1) 0
  have h00 := congrFun (congrFun hpq 0) 0
  have e01 : p.1 = q.1 := by simpa [phi3, matE_apply] using h01
  have e10 : p.2.1 = q.2.1 := by simpa [phi3, matE_apply] using h10
  have e00 : p.2.2 = q.2.2 := by simpa [phi3, matE_apply] using h00
  ext <;> simp [e01, e10, e00]

/-- The range of `phi3` consists of commutators. -/
lemma phi3_range_le_comm :
    LinearMap.range (phi3 (F := F) (R := R)) ≤
      ZpdPaper.commutatorSubspace F (Matrix (Fin 2) (Fin 2) R) := by
  rintro M ⟨p, rfl⟩
  change p.1 • matE (0 : Fin 2) 1 (1 : R) + p.2.1 • matE 1 0 (1 : R)
    + p.2.2 • (matE 0 0 (1 : R) - matE 1 1 (1 : R)) ∈ _
  have h1 : p.1 • matE (0 : Fin 2) 1 (1 : R) =
      matE 0 0 p.1 * matE 0 1 1 - matE 0 1 1 * matE 0 0 p.1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matE_apply, matE_mul_matE]
  have h2 : p.2.1 • matE (1 : Fin 2) 0 (1 : R) =
      matE 1 0 p.2.1 * matE 0 0 1 - matE 0 0 1 * matE 1 0 p.2.1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matE_apply, matE_mul_matE]
  have h3 : p.2.2 • (matE (0 : Fin 2) 0 (1 : R) - matE 1 1 (1 : R)) =
      matE 0 1 p.2.2 * matE 1 0 1 - matE 1 0 1 * matE 0 1 p.2.2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matE_apply, matE_mul_matE]
  rw [h1, h2, h3]
  have hmem1 : matE 0 0 p.1 * matE 0 1 1 - matE 0 1 1 * matE 0 0 p.1 ∈
      ZpdPaper.commutatorSubspace F (Matrix (Fin 2) (Fin 2) R) :=
    Submodule.subset_span ⟨_, _, rfl⟩
  have hmem2 : matE 1 0 p.2.1 * matE 0 0 1 - matE 0 0 1 * matE 1 0 p.2.1 ∈
      ZpdPaper.commutatorSubspace F (Matrix (Fin 2) (Fin 2) R) :=
    Submodule.subset_span ⟨_, _, rfl⟩
  have hmem3 : matE 0 1 p.2.2 * matE 1 0 1 - matE 1 0 1 * matE 0 1 p.2.2 ∈
      ZpdPaper.commutatorSubspace F (Matrix (Fin 2) (Fin 2) R) :=
    Submodule.subset_span ⟨_, _, rfl⟩
  exact Submodule.add_mem _ (Submodule.add_mem _ hmem1 hmem2) hmem3

/-- For a finite-dimensional two-dimensional commutative `F`-algebra `R`, the
commutator subspace of `M₂(R)` has `F`-dimension six. -/
theorem finrank_commutator_matrix2 [Module.Finite F R] (hR : Module.finrank F R = 2) :
    Module.finrank F (ZpdPaper.commutatorSubspace F (Matrix (Fin 2) (Fin 2) R)) = 6 := by
  apply le_antisymm
  · have hle : Module.finrank F (ZpdPaper.commutatorSubspace F (Matrix (Fin 2) (Fin 2) R)) ≤
        Module.finrank F (LinearMap.ker (traceLin (F := F) (R := R))) :=
      Submodule.finrank_mono (commutator_le_ker_trace (F := F) (R := R))
    have hfin : Module.finrank F (Matrix (Fin 2) (Fin 2) R) = 8 := by
      rw [Module.finrank_matrix, hR]
      norm_num
    have hrange : LinearMap.range (traceLin (F := F) (R := R)) = ⊤ :=
      LinearMap.range_eq_top.mpr traceLin_surjective
    have hrn := LinearMap.finrank_range_add_finrank_ker (traceLin (F := F) (R := R))
    rw [hrange, finrank_top, hR, hfin] at hrn
    have hker : Module.finrank F (LinearMap.ker (traceLin (F := F) (R := R))) = 6 := by
      linarith
    exact hle.trans (le_of_eq hker)
  · have hinj := phi3_injective (F := F) (R := R)
    have hdom : Module.finrank F (R × R × R) = 6 := by
      rw [Module.finrank_prod, Module.finrank_prod, hR]
    have hrange : Module.finrank F (LinearMap.range (phi3 (F := F) (R := R))) = 6 := by
      rw [LinearMap.finrank_range_of_inj hinj]
      exact hdom
    have hle' : Module.finrank F (LinearMap.range (phi3 (F := F) (R := R))) ≤
        Module.finrank F (ZpdPaper.commutatorSubspace F (Matrix (Fin 2) (Fin 2) R)) :=
      Submodule.finrank_mono phi3_range_le_comm
    rw [hrange] at hle'
    exact hle'

end Commutator

/-! ## A general linear-independence lemma from dual functionals -/

section EvalLemma

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- If `f j (v i) = δ i j`, then the vectors `v i` are linearly independent. -/
lemma linearIndependent_of_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → V) (f : ι → V →ₗ[F] F)
    (h : ∀ i j, f j (v i) = if i = j then (1 : F) else 0) :
    LinearIndependent F v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have heval := congrArg (fun z => f i z) hg
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at heval
  have hsum : ∑ j : ι, g j * (if j = i then (1 : F) else 0) = g i := by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one]
    · intro j _ hij
      simp [hij]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [← hsum]
  have hrew : ∑ j : ι, g j * (if j = i then (1 : F) else 0)
      = ∑ j : ι, g j * f i (v j) :=
    Finset.sum_congr rfl (fun j _ => by rw [h j i])
  rw [hrew]
  exact heval

/-- Two-stage independence: if `u` is dual to `fu`, `fw` annihilates all `u`
and is dual to `w`, then the combined family is linearly independent. -/
lemma linearIndependent_of_split {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (u : α → V) (w : β → V)
    (fu : α → V →ₗ[F] F) (hu : ∀ i j, fu j (u i) = if i = j then (1 : F) else 0)
    (fw : β → V →ₗ[F] F) (hfw : ∀ j i, fw j (u i) = 0)
    (hww : ∀ i j, fw j (w i) = if i = j then (1 : F) else 0) :
    LinearIndependent F (Sum.elim u w) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ∑ a : α, g (Sum.inl a) • u a
      + ∑ b : β, g (Sum.inr b) • w b = 0 := by
    simpa [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hg
  have hcoeff_w : ∀ j, g (Sum.inr j) = 0 := by
    intro j
    have heval := congrArg (fun z => fw j z) hg'
    simp only [map_add, map_sum, map_smul, smul_eq_mul, map_zero] at heval
    have hleft : ∑ i : α, g (Sum.inl i) * fw j (u i) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _
      rw [hfw j i, mul_zero]
    have hright : ∑ i : β, g (Sum.inr i) * fw j (w i) = g (Sum.inr j) := by
      rw [Finset.sum_eq_single j]
      · simp only [hww j j, ↓reduceIte, mul_one]
      · intro i _ hji
        simp only [hww i j, if_neg hji, mul_zero]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    rw [hleft, zero_add, hright] at heval
    exact heval
  have hcoeff_u : ∀ i, g (Sum.inl i) = 0 := by
    intro i0
    have hg'' : ∑ i : α, g (Sum.inl i) • u i = 0 := by
      have hright : ∑ b : β, g (Sum.inr b) • w b = 0 := by
        refine Finset.sum_eq_zero ?_
        intro b _
        rw [hcoeff_w b, zero_smul]
      simpa [hright] using hg'
    have heval := congrArg (fun z => fu i0 z) hg''
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at heval
    have hsingle : ∑ j : α, g (Sum.inl j) * (if j = i0 then (1 : F) else 0)
        = g (Sum.inl i0) := by
      rw [Finset.sum_eq_single i0]
      · simp only [↓reduceIte, mul_one]
      · intro j _ hji
        simp only [if_neg hji, mul_zero]
      · intro hi
        exact (hi (Finset.mem_univ i0)).elim
    rw [← hsingle]
    have hrew : ∑ j : α, g (Sum.inl j) * (if j = i0 then (1 : F) else 0)
        = ∑ j : α, g (Sum.inl j) * fu i0 (u j) :=
      Finset.sum_congr rfl (fun j _ => by rw [hu j i0])
    rw [hrew]
    exact heval
  intro a
  cases a with
  | inl i => exact hcoeff_u i
  | inr j => exact hcoeff_w j

end EvalLemma

end

end Dim8Defects
end Zpd

namespace Zpd
namespace Dim8Defects

noncomputable section

/-! ## Coordinate systems for `M₂(F)` and `D₈` -/

section Coordinates

variable {F : Type*} [Field F]

/-- Coordinate equivalence `M₂(F) ≃ₗ (Fin 2 × Fin 2 → F)` reading entries. -/
noncomputable def m2Coord : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] (Fin 2 × Fin 2 → F) where
  toFun M p := M p.1 p.2
  map_add' A B := by funext p; rfl
  map_smul' c A := by funext p; rfl
  invFun f := Matrix.of fun i j => f (i, j)
  left_inv A := by ext i j; rfl
  right_inv f := by funext p; rcases p with ⟨i, j⟩; rfl

@[simp] lemma m2Coord_apply (M : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2) :
    m2Coord M (i, j) = M i j := rfl

@[simp] lemma m2Coord_apply_pair (M : Matrix (Fin 2) (Fin 2) F)
    (p : Fin 2 × Fin 2) : m2Coord M p = M p.1 p.2 := rfl

noncomputable def m2Basis : Module.Basis (Fin 2 × Fin 2) F (Matrix (Fin 2) (Fin 2) F) :=
  Module.Basis.ofEquivFun m2Coord

@[simp] lemma m2Basis_repr_apply (M : Matrix (Fin 2) (Fin 2) F) (p : Fin 2 × Fin 2) :
    m2Basis.repr M p = M p.1 p.2 := by
  simp [m2Basis, m2Coord]

noncomputable def m2TensorCoord :
    (Matrix (Fin 2) (Fin 2) F ⊗[F] Matrix (Fin 2) (Fin 2) F) ≃ₗ[F]
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2) → F) :=
  (m2Basis.tensorProduct m2Basis).equivFun

lemma m2TensorCoord_tmul (u v : Matrix (Fin 2) (Fin 2) F)
    (p q : Fin 2 × Fin 2) :
    m2TensorCoord (F := F) (u ⊗ₜ[F] v) (p, q) = v q.1 q.2 * u p.1 p.2 := by
  simp [m2TensorCoord, m2Basis, Module.Basis.equivFun_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, m2Coord]

/-! ### `D₈ = M₂(F[ε]/(ε²))` coordinates -/

abbrev D8Idx := Fin 2 × Fin 2 × Fin 2

noncomputable def d8CoordFun (X : ZpdPaper.D8 F) (p : D8Idx) : F :=
  if p.2.2 = 0 then TrivSqZeroExt.fst (X p.1 p.2.1)
  else TrivSqZeroExt.snd (X p.1 p.2.1)

noncomputable def d8CoordInv (f : D8Idx → F) : ZpdPaper.D8 F :=
  Matrix.of fun i j => TrivSqZeroExt.inl (f (i, j, 0)) + TrivSqZeroExt.inr (f (i, j, 1))

lemma d8CoordFun_inv (f : D8Idx → F) : d8CoordFun (d8CoordInv f) = f := by
  funext p
  obtain ⟨i, j, e⟩ := p
  fin_cases e
  · simp only [d8CoordFun, d8CoordInv, Matrix.of_apply, Pi.zero_apply,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      add_zero, zero_add]
    rfl
  · simp only [d8CoordFun, d8CoordInv, Matrix.of_apply, Pi.zero_apply,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      add_zero, zero_add]
    rfl

lemma d8CoordInv_fun (X : ZpdPaper.D8 F) : d8CoordInv (d8CoordFun X) = X := by
  ext i j
  · simp only [d8CoordInv, d8CoordFun, Matrix.of_apply, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_zero,
      TrivSqZeroExt.snd_zero]
    simp only [↓reduceIte, add_zero, zero_add]
  · simp only [d8CoordInv, d8CoordFun, Matrix.of_apply, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_zero,
      TrivSqZeroExt.snd_zero]
    simp only [Fin.reduceEq, ↓reduceIte, add_zero, zero_add]

lemma d8CoordFun_add (X Y : ZpdPaper.D8 F) :
    d8CoordFun (X + Y) = d8CoordFun X + d8CoordFun Y := by
  funext p
  obtain ⟨i, j, e⟩ := p
  fin_cases e <;>
    simp [d8CoordFun, Matrix.add_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]

lemma d8CoordFun_smul (c : F) (X : ZpdPaper.D8 F) :
    d8CoordFun (c • X) = c • d8CoordFun X := by
  funext p
  obtain ⟨i, j, e⟩ := p
  fin_cases e <;>
    simp [d8CoordFun, Matrix.smul_apply, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul]

noncomputable def d8Coord : ZpdPaper.D8 F ≃ₗ[F] (D8Idx → F) where
  toFun := d8CoordFun
  map_add' := d8CoordFun_add
  map_smul' := d8CoordFun_smul
  invFun := d8CoordInv
  left_inv := d8CoordInv_fun
  right_inv := d8CoordFun_inv

@[simp] lemma d8Coord_apply (X : ZpdPaper.D8 F) (p : D8Idx) :
    d8Coord X p = d8CoordFun X p := rfl

@[simp] lemma d8Coord_symm_apply (f : D8Idx → F) :
    d8Coord.symm f = d8CoordInv f := rfl

noncomputable def d8Basis : Module.Basis D8Idx F (ZpdPaper.D8 F) :=
  Module.Basis.ofEquivFun d8Coord

@[simp] lemma d8Basis_repr_apply (X : ZpdPaper.D8 F) (p : D8Idx) :
    d8Basis.repr X p = d8CoordFun X p := by
  simp [d8Basis, d8Coord]

noncomputable def d8TensorCoord :
    (ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F) ≃ₗ[F] (D8Idx × D8Idx → F) :=
  (d8Basis.tensorProduct d8Basis).equivFun

lemma d8TensorCoord_tmul (x y : ZpdPaper.D8 F) (p q : D8Idx) :
    d8TensorCoord (F := F) (x ⊗ₜ[F] y) (p, q) = d8CoordFun y q * d8CoordFun x p := by
  simp [d8TensorCoord, d8Basis, Module.Basis.equivFun_apply, d8Coord,
    Module.Basis.tensorProduct_repr_tmul_apply]

end Coordinates

end

end Dim8Defects
end Zpd

namespace Zpd
namespace Dim8Defects

noncomputable section

/-! ## The nine `M₂(F)` zero pairs and the pivot matrix -/

section M2ZeroPairs

variable {F : Type*} [Field F]

lemma matE_neg_coeff (i j : Fin 2) (r : F) :
    matE i j (-r) = - matE i j r := by
  ext a b
  by_cases h : i = a ∧ j = b <;> simp [matE_apply, h]

lemma matE_add_coeff (i j : Fin 2) (r s : F) :
    matE i j (r + s) = matE i j r + matE i j s := by
  ext a b
  by_cases h : i = a ∧ j = b <;> simp [matE_apply, h]

lemma matE_zero_coeff (i j : Fin 2) : matE i j (0 : F) = 0 := by
  ext a b; simp [matE_apply]

/-- The first factors `u_r` of nine two-sided zero pairs in `M₂(F)`. -/
noncomputable def m2U : Fin 9 → Matrix (Fin 2) (Fin 2) F :=
  ![ matE 0 0 (-1) + matE 0 1 (-1),
     matE 0 0 (-1),
     matE 1 1 (-1),
     matE 1 0 1 + matE 1 1 (-1),
     matE 1 0 1,
     matE 0 1 1,
     matE 0 1 1 + matE 1 1 1,
     matE 0 0 1 + matE 1 0 1,
     matE 0 0 1 + matE 0 1 1 + matE 1 0 1 + matE 1 1 1 ]

/-- The second factors `v_r` of nine two-sided zero pairs in `M₂(F)`. -/
noncomputable def m2V : Fin 9 → Matrix (Fin 2) (Fin 2) F :=
  ![ matE 0 1 (-1) + matE 1 1 1,
     matE 1 1 (-1),
     matE 0 0 1,
     matE 0 0 1 + matE 1 0 1,
     matE 1 0 1,
     matE 0 1 1,
     matE 0 0 1 + matE 0 1 (-1),
     matE 1 0 1 + matE 1 1 (-1),
     matE 0 0 1 + matE 0 1 (-1) + matE 1 0 (-1) + matE 1 1 1 ]

/-- The nine explicit zero pairs are indeed two-sided zero pairs. -/
lemma m2_pair_zero (r : Fin 9) :
    (m2U (F := F) r) * (m2V (F := F) r) = 0 ∧
      (m2V (F := F) r) * (m2U (F := F) r) = 0 := by
  fin_cases r <;>
    (constructor <;>
      simp only [m2U, m2V, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, add_mul, mul_add,
        matE_mul_matE, ite_true, ite_false, ↓reduceIte, Fin.reduceEq, one_mul,
        mul_one, mul_neg, neg_mul, mul_zero, zero_mul, add_zero, zero_add,
        neg_zero, add_neg_cancel, neg_add_cancel, sub_self, neg_add,
        smul_eq_mul, neg_one_mul, matE_neg_coeff, matE_add_coeff,
        matE_zero_coeff] <;> first | rfl | abel)

/-- The nine pivot coordinate pairs in `M₂(F) ⊗ M₂(F)`. -/
def pivotA : Fin 9 → Fin 2 × Fin 2 :=
  ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 1), (0, 1), (1, 0), (1, 0), (1, 1)]

def pivotB : Fin 9 → Fin 2 × Fin 2 :=
  ![(0, 0), (0, 1), (1, 0), (1, 1), (0, 0), (0, 1), (0, 0), (1, 0), (0, 0)]

/-- Value of the `j`-th pivot coordinate on the `r`-th zero pair tensor. -/
def pivotEval (r j : Fin 9) : F :=
  m2Coord (m2V r) (pivotB j) * m2Coord (m2U r) (pivotA j)

/-- The integer `9 × 9` pivot matrix `P`, whose `(r,j)` entry is the `j`-th
pivot coordinate of the `r`-th zero pair tensor. -/
def Pmat : Matrix (Fin 9) (Fin 9) F := !![
  0, 1, 0, -1, 0, 1, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, -1;
  0, 0, 0, 0, 0, 0, 1, 1, -1;
  0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 1, -1, 0, 0, 1;
  0, 0, 1, -1, 0, 0, 0, 1, 0;
  1, -1, -1, 1, 1, -1, 1, -1, 1]

/-- The inverse `B` of the pivot matrix `P`. -/
def Bmat : Matrix (Fin 9) (Fin 9) F := !![
  1, 1, 1, -1, 1, -1, -1, 1, 1;
  1, 1, 0, 0, 0, -1, 0, 0, 0;
  0, 1, 0, 0, -1, 0, 0, 1, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 1, 1, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, -1, 1, -1, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, -1, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 2000000 in
lemma pivotEval_eq_P (r j : Fin 9) : pivotEval (F := F) r j = Pmat r j := by
  fin_cases r <;> fin_cases j <;>
    simp [pivotEval, pivotA, pivotB, m2U, m2V, Pmat, m2Coord, matE_apply]

set_option maxHeartbeats 2000000 in
lemma Bmat_mul_Pmat : Bmat (F := F) * Pmat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bmat, Pmat, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

/-- The nine elements of `M₂(F) ⊗ M₂(F)` obtained by applying the inverse pivot
matrix `B` to the nine zero-pair tensors. -/
def bVec (i : Fin 9) : Matrix (Fin 2) (Fin 2) F ⊗[F] Matrix (Fin 2) (Fin 2) F :=
  ∑ r : Fin 9, Bmat (F := F) i r • (m2U (F := F) r ⊗ₜ[F] m2V (F := F) r)

lemma bVec_mem_W0 (i : Fin 9) :
    bVec (F := F) i ∈ ZpdPaper.W0 F (Matrix (Fin 2) (Fin 2) F) := by
  unfold bVec
  refine Submodule.sum_mem _ ?_
  intro r _
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨hxy, hyx⟩ := m2_pair_zero (F := F) r
  exact Submodule.subset_span ⟨m2U r, m2V r, hxy, hyx, rfl⟩

lemma sum_BP (i j : Fin 9) :
    (∑ r : Fin 9, Bmat (F := F) i r *
        (m2Coord (m2V (F := F) r) (pivotB j) *
          m2Coord (m2U (F := F) r) (pivotA j))) =
      if i = j then (1 : F) else 0 := by
  have h : (∑ r : Fin 9, Bmat (F := F) i r *
        (m2Coord (m2V (F := F) r) (pivotB j) *
          m2Coord (m2U (F := F) r) (pivotA j)))
      = (Bmat (F := F) * Pmat (F := F)) i j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun r _ => by
      change Bmat i r * pivotEval r j = Bmat i r * Pmat r j
      rw [pivotEval_eq_P])
  rw [h, Bmat_mul_Pmat (F := F), Matrix.one_apply]

lemma bVec_tensorCoord_pivot (i j : Fin 9) :
    m2TensorCoord (bVec (F := F) i) (pivotA j, pivotB j) =
      if i = j then (1 : F) else 0 := by
  have hcoord : m2TensorCoord (bVec (F := F) i) (pivotA j, pivotB j) =
      ∑ r : Fin 9, Bmat (F := F) i r *
        (m2Coord (m2V (F := F) r) (pivotB j) *
          m2Coord (m2U (F := F) r) (pivotA j)) := by
    simp only [bVec, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      m2TensorCoord_tmul, m2Coord_apply_pair]
  rw [hcoord]
  exact sum_BP i j

/-- The nine vectors `bVec i` are linearly independent. -/
lemma bVec_linearIndependent :
    LinearIndependent F (bVec (F := F)) := by
  let f : Fin 9 → (Matrix (Fin 2) (Fin 2) F ⊗[F] Matrix (Fin 2) (Fin 2) F) →ₗ[F] F :=
    fun j => (LinearMap.proj (pivotA j, pivotB j)).comp (m2TensorCoord (F := F)).toLinearMap
  apply linearIndependent_of_eval (bVec (F := F)) f
  intro i j
  exact bVec_tensorCoord_pivot i j

end M2ZeroPairs

end

end Dim8Defects
end Zpd

namespace Zpd
namespace Dim8Defects

noncomputable section

/-! ## The `D₈` block vectors and their linear independence -/

section D8Blocks

variable {F : Type*} [Field F]

/-- The constant part `TrivSqZeroExt.inl a` of a dual number. -/
def d8Const (a : F) : DualNumber F := TrivSqZeroExt.inl a

/-- The `ε`-part `TrivSqZeroExt.inr a` of a dual number. -/
def d8Eps (a : F) : DualNumber F := TrivSqZeroExt.inr a

/-- A matrix over the dual numbers written as `A + ε B`. -/
def d8Of (A B : Matrix (Fin 2) (Fin 2) F) : ZpdPaper.D8 F :=
  Matrix.of fun i j => d8Const (A i j) + d8Eps (B i j)

lemma d8CoordFun_d8Of (A B : Matrix (Fin 2) (Fin 2) F) (p : D8Idx) :
    d8CoordFun (d8Of A B) p =
      if p.2.2 = 0 then A p.1 p.2.1 else B p.1 p.2.1 := by
  obtain ⟨i, j, e⟩ := p
  fin_cases e <;>
    simp [d8CoordFun, d8Of, d8Const, d8Eps, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]

lemma d8Of_mul (A B C D : Matrix (Fin 2) (Fin 2) F) :
    d8Of A B * d8Of C D = d8Of (A * C) (A * D + B * C) := by
  ext i j
  · simp only [d8Of, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply,
      Finset.sum_apply, Pi.add_apply, d8Const, d8Eps, map_add,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_sum,
      TrivSqZeroExt.snd_sum, Finset.sum_add_distrib]
    ring_nf
  · simp only [d8Of, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply,
      Finset.sum_apply, Pi.add_apply, d8Const, d8Eps, map_add,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_sum,
      TrivSqZeroExt.snd_sum, Finset.sum_add_distrib, op_smul_eq_mul, smul_eq_mul,
      add_zero, zero_add, mul_comm, Finset.sum_comm]

lemma d8Of_zero_iff (A B : Matrix (Fin 2) (Fin 2) F) :
    d8Of A B = 0 ↔ A = 0 ∧ B = 0 := by
  constructor
  · intro h
    constructor
    · ext i j
      have h' := congrFun (congrFun h i) j
      have hf := congrArg TrivSqZeroExt.fst h'
      simpa [d8Of, d8Const, d8Eps, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_zero] using hf
    · ext i j
      have h' := congrFun (congrFun h i) j
      have hs := congrArg TrivSqZeroExt.snd h'
      simpa [d8Of, d8Const, d8Eps, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] using hs
  · rintro ⟨rfl, rfl⟩
    ext i j
    · simp [d8Of, d8Const, d8Eps, Matrix.zero_apply]
    · simp [d8Of, d8Const, d8Eps, Matrix.zero_apply]

@[simp] lemma d8Of_zero : (d8Of (0 : Matrix (Fin 2) (Fin 2) F) 0) = 0 :=
  (d8Of_zero_iff _ _).mpr ⟨rfl, rfl⟩

/-- The lift `A ↦ A` of `M₂(F)` into `D₈`. -/
def lift0 : Matrix (Fin 2) (Fin 2) F →ₗ[F] ZpdPaper.D8 F where
  toFun A := d8Of A 0
  map_add' A B := by
    ext i j
    · simp [d8Of, d8Const, d8Eps, Matrix.add_apply, TrivSqZeroExt.inl_add]
    · simp [d8Of, d8Const, d8Eps, Matrix.add_apply]
  map_smul' c A := by
    ext i j
    · simp [d8Of, d8Const, d8Eps, TrivSqZeroExt.inl_smul, Matrix.smul_apply, smul_eq_mul]
    · simp [d8Of, d8Const, d8Eps, Matrix.smul_apply]

/-- The lift `A ↦ ε A` of `M₂(F)` into `D₈`. -/
def lift1 : Matrix (Fin 2) (Fin 2) F →ₗ[F] ZpdPaper.D8 F where
  toFun A := d8Of 0 A
  map_add' A B := by
    ext i j
    · simp [d8Of, d8Const, d8Eps, Matrix.add_apply]
    · simp [d8Of, d8Const, d8Eps, Matrix.add_apply, TrivSqZeroExt.inr_add]
  map_smul' c A := by
    ext i j
    · simp [d8Of, d8Const, d8Eps, Matrix.smul_apply]
    · simp [d8Of, d8Const, d8Eps, TrivSqZeroExt.inr_smul, Matrix.smul_apply, smul_eq_mul]

@[simp] lemma lift0_apply (A : Matrix (Fin 2) (Fin 2) F) :
    lift0 (F := F) A = d8Of A 0 := rfl

@[simp] lemma lift1_apply (A : Matrix (Fin 2) (Fin 2) F) :
    lift1 (F := F) A = d8Of 0 A := rfl

@[simp] lemma lift0_zero : lift0 (F := F) 0 = 0 := by
  simp [lift0_apply]

@[simp] lemma lift1_zero : lift1 (F := F) 0 = 0 := by
  simp [lift1_apply]

/-- `lift0 A` has only `e = 0` coordinates, equal to the entries of `A`. -/
lemma d8CoordFun_lift0 (A : Matrix (Fin 2) (Fin 2) F) (p : D8Idx) :
    d8CoordFun (lift0 A) p = if p.2.2 = 0 then A p.1 p.2.1 else 0 := by
  obtain ⟨i, j, e⟩ := p
  simp [lift0_apply, d8CoordFun_d8Of, Matrix.zero_apply]

/-- `lift1 A` has only `e = 1` coordinates, equal to the entries of `A`. -/
lemma d8CoordFun_lift1 (A : Matrix (Fin 2) (Fin 2) F) (p : D8Idx) :
    d8CoordFun (lift1 A) p = if p.2.2 = 0 then 0 else A p.1 p.2.1 := by
  obtain ⟨i, j, e⟩ := p
  simp [lift1_apply, d8CoordFun_d8Of, Matrix.zero_apply]

/-- The lift indexed by `e : Fin 2`: `e = 0` is `lift0`, `e = 1` is `lift1`. -/
def liftE (e : Fin 2) : Matrix (Fin 2) (Fin 2) F →ₗ[F] ZpdPaper.D8 F :=
  if e = 0 then lift0 else lift1

@[simp] lemma liftE_zero (A : Matrix (Fin 2) (Fin 2) F) : liftE 0 A = lift0 A := by
  simp [liftE]

@[simp] lemma liftE_one (A : Matrix (Fin 2) (Fin 2) F) : liftE 1 A = lift1 A := by
  have h : (1 : Fin 2) ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by norm_num)
  simp [liftE, h]

lemma d8CoordFun_liftE (e : Fin 2) (A : Matrix (Fin 2) (Fin 2) F) (p : D8Idx) :
    d8CoordFun (liftE e A) p = if p.2.2 = e then A p.1 p.2.1 else 0 := by
  obtain ⟨r, c, e'⟩ := p
  by_cases he : e = 0
  · subst he
    rw [liftE_zero, d8CoordFun_lift0]
  · have he1 : e = 1 := by
      fin_cases e
      · exact absurd rfl he
      · rfl
    subst he1
    rw [liftE_one, d8CoordFun_lift1]
    fin_cases e' <;> simp

lemma lift0_mul_lift0 (A B : Matrix (Fin 2) (Fin 2) F) :
    lift0 A * lift0 B = lift0 (A * B) := by
  rw [lift0_apply, lift0_apply, d8Of_mul]
  simp only [lift0_apply, lift1_apply, mul_zero, zero_mul, zero_add, add_zero, smul_zero]

lemma lift0_mul_lift1 (A B : Matrix (Fin 2) (Fin 2) F) :
    lift0 A * lift1 B = lift1 (A * B) := by
  rw [lift0_apply, lift1_apply, d8Of_mul]
  simp only [lift0_apply, lift1_apply, mul_zero, zero_mul, zero_add, add_zero, smul_zero]

lemma lift1_mul_lift0 (A B : Matrix (Fin 2) (Fin 2) F) :
    lift1 A * lift0 B = lift1 (A * B) := by
  rw [lift0_apply, lift1_apply, d8Of_mul]
  simp only [lift0_apply, lift1_apply, mul_zero, zero_mul, zero_add, add_zero, smul_zero]

lemma lift1_mul_lift1 (A B : Matrix (Fin 2) (Fin 2) F) :
    lift1 A * lift1 B = 0 := by
  rw [lift1_apply, lift1_apply, d8Of_mul]
  simp only [mul_zero, zero_mul, zero_add, add_zero, d8Of_zero]

/-- If `u v = v u = 0` in `M₂(F)`, then the lifted pairs in the four blocks
of `D₈ = M₂ ⊕ ε M₂` are two-sided zero pairs. -/
lemma liftE_mul_zero (a b : Fin 2) {u v : Matrix (Fin 2) (Fin 2) F}
    (huv : u * v = 0) (hvu : v * u = 0) :
    (liftE a u) * (liftE b v) = 0 ∧ (liftE b v) * (liftE a u) = 0 := by
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp only [liftE_zero, lift0_mul_lift0, huv, hvu, lift0_zero, and_self]
  · simp only [liftE_zero, liftE_one, lift0_mul_lift1, lift1_mul_lift0, huv, hvu, lift0_zero, lift1_zero, and_self]
  · simp only [liftE_zero, liftE_one, lift0_mul_lift1, lift1_mul_lift0, huv, hvu, lift0_zero, lift1_zero, and_self]
  · simp only [liftE_one, lift1_mul_lift1, lift1_zero, and_self]

/-- The `(a,b)` block vector: the nine `M₂` zero-pair tensors multiplied by
the inverse pivot matrix `B` and lifted into block `(a,b)`. -/
def blockVec (a b : Fin 2) (i : Fin 9) :
    ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F :=
  ∑ r : Fin 9, Bmat (F := F) i r •
    (liftE a (m2U (F := F) r) ⊗ₜ[F] liftE b (m2V (F := F) r))

/-- Block vectors lie in `W₀(D₈)`. -/
lemma blockVec_mem_W0 (a b : Fin 2) (i : Fin 9) :
    blockVec (F := F) a b i ∈ ZpdPaper.W0 F (ZpdPaper.D8 F) := by
  unfold blockVec
  refine Submodule.sum_mem _ ?_
  intro r _
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨huv, hvu⟩ := m2_pair_zero (F := F) r
  obtain ⟨h1, h2⟩ := liftE_mul_zero a b huv hvu
  exact Submodule.subset_span ⟨liftE a (m2U r), liftE b (m2V r), h1, h2, rfl⟩

/-- The `D₈` tensor-coordinate functional at `(p,q)`. -/
def tensorCoordFun (p q : D8Idx) :
    (ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F) →ₗ[F] F :=
  (LinearMap.proj (p, q)).comp (d8TensorCoord (F := F)).toLinearMap

@[simp] lemma tensorCoordFun_tmul (p q : D8Idx) (x y : ZpdPaper.D8 F) :
    tensorCoordFun p q (x ⊗ₜ[F] y) = d8CoordFun y q * d8CoordFun x p := by
  simp [tensorCoordFun, d8TensorCoord_tmul]

/-- Coordinates of a block vector at an arbitrary pair `(p,q)` of `D₈`
coordinates. -/
lemma tensorCoordFun_blockVec (a b : Fin 2) (i : Fin 9) (p q : D8Idx) :
    tensorCoordFun p q (blockVec (F := F) a b i) =
      if p.2.2 = a ∧ q.2.2 = b then
        ∑ r : Fin 9, Bmat (F := F) i r *
          (m2Coord (m2V (F := F) r) ((q.1, q.2.1)) *
            m2Coord (m2U (F := F) r) ((p.1, p.2.1)))
      else 0 := by
  unfold blockVec
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    tensorCoordFun_tmul, d8CoordFun_liftE, m2Coord_apply_pair]
  by_cases h : p.2.2 = a ∧ q.2.2 = b
  · rw [if_pos h]
    refine Finset.sum_congr rfl ?_
    intro r _
    simp [h.1, h.2]
  · rw [if_neg h]
    refine Finset.sum_eq_zero ?_
    intro r _
    have h' : ¬ (p.2.2 = a ∧ q.2.2 = b) := h
    by_cases hp : p.2.2 = a
    · have hq : q.2.2 ≠ b := fun hq => h' ⟨hp, hq⟩
      simp [hp, hq]
    · simp [hp]

/-- The block vector evaluated on its own pivot coordinate functional. -/
lemma blockVec_pivot_coord (a b : Fin 2) (i j : Fin 9) :
    tensorCoordFun ((pivotA j).1, (pivotA j).2, a)
      ((pivotB j).1, (pivotB j).2, b) (blockVec a b i) =
      if i = j then (1 : F) else 0 := by
  rw [tensorCoordFun_blockVec]
  rw [if_pos ⟨rfl, rfl⟩]
  simpa [m2Coord_apply_pair] using sum_BP (F := F) i j

/-- The sixteen `ε ⊗ ε` block basis tensors. -/
def b11Vec (p q : Fin 2 × Fin 2) :
    ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F :=
  lift1 (matE p.1 p.2 (1 : F)) ⊗ₜ[F] lift1 (matE q.1 q.2 (1 : F))

lemma b11Vec_mem_W0 (p q : Fin 2 × Fin 2) :
    b11Vec (F := F) p q ∈ ZpdPaper.W0 F (ZpdPaper.D8 F) := by
  have h1 : (lift1 (matE p.1 p.2 (1 : F))) * (lift1 (matE q.1 q.2 (1 : F))) = 0 :=
    lift1_mul_lift1 _ _
  have h2 : (lift1 (matE q.1 q.2 (1 : F))) * (lift1 (matE p.1 p.2 (1 : F))) = 0 :=
    lift1_mul_lift1 _ _
  exact Submodule.subset_span ⟨_, _, h1, h2, rfl⟩

lemma d8CoordFun_lift1_matE (p p' : Fin 2 × Fin 2) :
    d8CoordFun (lift1 (matE p.1 p.2 (1 : F))) (p'.1, p'.2, 1) =
      if p = p' then (1 : F) else 0 := by
  rw [d8CoordFun_lift1]
  have hne : ((p'.1, p'.2, (1 : Fin 2))).2.2 ≠ 0 := by
    intro h
    exact absurd (congrArg Fin.val h) (by norm_num)
  rw [if_neg hne]
  rw [matE_apply]
  by_cases h : p = p'
  · subst h; simp
  · have h' : ¬ (p.1 = p'.1 ∧ p.2 = p'.2) := fun hc => h (Prod.ext hc.1 hc.2)
    simp [h, h']

lemma tensorCoordFun_b11Vec (p q p' q' : Fin 2 × Fin 2) :
    tensorCoordFun (p'.1, p'.2, 1) (q'.1, q'.2, 1) (b11Vec (F := F) p q) =
      if p = p' ∧ q = q' then (1 : F) else 0 := by
  rw [b11Vec, tensorCoordFun_tmul, d8CoordFun_lift1_matE, d8CoordFun_lift1_matE]
  by_cases hp : p = p' <;> by_cases hq : q = q' <;> simp [hp, hq]

/-- The three block types `(0,0)`, `(0,1)`, `(1,0)` (each with nine pivot
coordinates). -/
def blockTag : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 0)]

lemma blockTag_ne_of_ne {t t' : Fin 3} (h : t ≠ t') :
    (blockTag t).1 ≠ (blockTag t').1 ∨ (blockTag t).2 ≠ (blockTag t').2 := by
  fin_cases t <;> fin_cases t' <;> simp_all [blockTag]

lemma blockTag_ne_one (t : Fin 3) :
    (blockTag t).1 ≠ 1 ∨ (blockTag t).2 ≠ 1 := by
  fin_cases t <;> simp [blockTag]

lemma tensorCoordFun_blockVec_of_tag_ne {a b a' b' : Fin 2}
    (h : a ≠ a' ∨ b ≠ b') (i : Fin 9) (p q : D8Idx)
    (hp : p.2.2 = a') (hq : q.2.2 = b') :
    tensorCoordFun (F := F) p q (blockVec (F := F) a b i) = 0 := by
  rw [tensorCoordFun_blockVec (F := F)]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  rcases h with h | h
  · exact h (h1.symm.trans hp)
  · exact h (h2.symm.trans hq)

lemma tensorCoordFun_b11Vec_of_ne_left {p p' : Fin 2 × Fin 2} {p0 q0 : D8Idx}
    (hp : p0.2.2 ≠ 1) :
    tensorCoordFun (F := F) p0 q0 (b11Vec (F := F) p p') = 0 := by
  simp only [b11Vec, tensorCoordFun_tmul, d8CoordFun_lift1]
  rcases p0 with ⟨i, j, e⟩
  have h0 : e = 0 := by
    fin_cases e
    · rfl
    · exact absurd rfl hp
  simp [h0]

lemma tensorCoordFun_b11Vec_of_ne_right {p' q' : Fin 2 × Fin 2} {p0 q0 : D8Idx}
    (hq : q0.2.2 ≠ 1) :
    tensorCoordFun (F := F) p0 q0 (b11Vec (F := F) p' q') = 0 := by
  simp only [b11Vec, tensorCoordFun_tmul, d8CoordFun_lift1]
  rcases q0 with ⟨i, j, e⟩
  have h0 : e = 0 := by
    fin_cases e
    · rfl
    · exact absurd rfl hq
  simp [h0]

/-- Index type of the forty-three block vectors. -/
abbrev Block43Idx := (Fin 3 × Fin 9) ⊕ ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))

/-- The forty-three block vectors in `D₈ ⊗ D₈`. -/
def u43 : Block43Idx → ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F
  | Sum.inl ti => blockVec (blockTag ti.1).1 (blockTag ti.1).2 ti.2
  | Sum.inr pq => b11Vec pq.1 pq.2

lemma u43_mem_W0 (s : Block43Idx) :
    u43 (F := F) s ∈ ZpdPaper.W0 F (ZpdPaper.D8 F) := by
  rcases s with ⟨t, i⟩ | ⟨p, q⟩
  · exact blockVec_mem_W0 (blockTag t).1 (blockTag t).2 i
  · exact b11Vec_mem_W0 p q

/-- The forty-three coordinate functionals dual to the block vectors. -/
def f43 : Block43Idx → (ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F) →ₗ[F] F
  | Sum.inl tj =>
      tensorCoordFun ((pivotA tj.2).1, (pivotA tj.2).2, (blockTag tj.1).1)
        ((pivotB tj.2).1, (pivotB tj.2).2, (blockTag tj.1).2)
  | Sum.inr pq => tensorCoordFun (pq.1.1, pq.1.2, 1) (pq.2.1, pq.2.2, 1)

lemma f43_u43 (i j : Block43Idx) :
    f43 j (u43 (F := F) i) = if i = j then (1 : F) else 0 := by
  rcases i with ⟨ti, ii⟩ | ⟨pi, qi⟩ <;> rcases j with ⟨tj, jj⟩ | ⟨pj, qj⟩
  · -- both in the nine-dimensional blocks
    simp only [u43, f43]
    by_cases ht : ti = tj
    · subst ht
      by_cases hi : ii = jj
      · subst hi
        rw [if_pos rfl, blockVec_pivot_coord, if_pos rfl]
      · have hsum : ¬ ((Sum.inl (ti, ii) : Block43Idx) = Sum.inl (ti, jj)) := by
          intro h
          exact hi (Prod.mk.inj (Sum.inl_injective h)).2
        rw [if_neg hsum, blockVec_pivot_coord, if_neg hi]
    · have hsum : ¬ ((Sum.inl (ti, ii) : Block43Idx) = Sum.inl (tj, jj)) := by
        intro h
        exact ht (Prod.mk.inj (Sum.inl_injective h)).1
      rw [if_neg hsum]
      exact tensorCoordFun_blockVec_of_tag_ne (blockTag_ne_of_ne ht) ii _ _ rfl rfl
  · -- left vector, right functional: the block tag is not `(1,1)`
    simp only [u43, f43]
    have hsum : ¬ ((Sum.inl (ti, ii) : Block43Idx) = Sum.inr (pj, qj)) := by
      intro h; cases h
    rw [if_neg hsum]
    exact tensorCoordFun_blockVec_of_tag_ne (blockTag_ne_one ti) ii _ _ rfl rfl
  · -- right vector, left functional: the block tag is not `(1,1)`
    simp only [u43, f43]
    have hsum : ¬ ((Sum.inr (pi, qi) : Block43Idx) = Sum.inl (tj, jj)) := by
      intro h; cases h
    rw [if_neg hsum]
    rcases blockTag_ne_one tj with h | h
    · exact tensorCoordFun_b11Vec_of_ne_left (p := pi) (p' := qi)
        (p0 := ((pivotA jj).1, (pivotA jj).2, (blockTag tj).1))
        (q0 := ((pivotB jj).1, (pivotB jj).2, (blockTag tj).2))
        (by simpa using h)
    · exact tensorCoordFun_b11Vec_of_ne_right (p' := pi) (q' := qi)
        (p0 := ((pivotA jj).1, (pivotA jj).2, (blockTag tj).1))
        (q0 := ((pivotB jj).1, (pivotB jj).2, (blockTag tj).2))
        (by simpa using h)
  · -- both right: coordinate identity
    simp only [u43, f43]
    rw [tensorCoordFun_b11Vec (F := F) (p := pi) (q := qi) (p' := pj) (q' := qj)]
    by_cases hpq : pi = pj ∧ qi = qj
    · have hsum : ((Sum.inr (pi, qi) : Block43Idx) = Sum.inr (pj, qj)) := by
        rw [hpq.1, hpq.2]
      rw [if_pos hsum, if_pos hpq]
    · have hsum : ¬ ((Sum.inr (pi, qi) : Block43Idx) = Sum.inr (pj, qj)) := by
        intro h
        have h' := Sum.inr_injective h
        exact hpq (Prod.ext_iff.mp h')
      rw [if_neg hsum, if_neg]
      intro hc
      exact hpq hc

end D8Blocks

end

end Dim8Defects
end Zpd

namespace Zpd
namespace Dim8Defects

noncomputable section

/-! ## The six extra zero pairs in `D₈` and the final dimension -/

section D8Extras

variable {F : Type*} [Field F]

/-- Constant parts `X₀` of the six extra `D₈` zero pairs. -/
def extraX0 : Fin 6 → Matrix (Fin 2) (Fin 2) F :=
  ![ matE 0 0 (-1),
     matE 0 0 (-1),
     matE 0 1 (-1),
     matE 1 0 (-1),
     matE 0 0 (-1) + matE 0 1 (-1),
     matE 0 0 (-1) + matE 1 0 (-1) ]

/-- `ε`-parts `X₁` of the six extra `D₈` zero pairs. -/
def extraX1 : Fin 6 → Matrix (Fin 2) (Fin 2) F :=
  ![ matE 0 1 (-1),
     matE 1 0 (-1),
     matE 1 1 (-1),
     matE 1 1 (-1),
     matE 1 0 (-1) + matE 1 1 (-1),
     matE 0 1 (-1) + matE 1 1 (-1) ]

/-- Constant parts `Y₀` of the six extra `D₈` zero pairs. -/
def extraY0 : Fin 6 → Matrix (Fin 2) (Fin 2) F :=
  ![ matE 1 1 (-1),
     matE 1 1 (-1),
     matE 0 1 (-1),
     matE 1 0 (-1),
     matE 0 1 (-1) + matE 1 1 1,
     matE 1 0 (-1) + matE 1 1 1 ]

/-- `ε`-parts `Y₁` of the six extra `D₈` zero pairs. -/
def extraY1 : Fin 6 → Matrix (Fin 2) (Fin 2) F :=
  ![ matE 0 1 1,
     matE 1 0 1,
     matE 0 0 1,
     matE 0 0 1,
     matE 0 0 1 + matE 1 0 (-1),
     matE 0 0 1 + matE 0 1 (-1) ]

/-- The first factors in `D₈` of the six extra zero pairs. -/
def extraU (r : Fin 6) : ZpdPaper.D8 F := d8Of (extraX0 r) (extraX1 r)

/-- The second factors in `D₈` of the six extra zero pairs. -/
def extraV (r : Fin 6) : ZpdPaper.D8 F := d8Of (extraY0 r) (extraY1 r)

/-- The six extra zero-pair tensors. -/
def extraTensor (r : Fin 6) : ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F :=
  extraU r ⊗ₜ[F] extraV r

set_option maxHeartbeats 1000000 in
lemma extra_zero (r : Fin 6) :
    extraU (F := F) r * extraV (F := F) r = 0 ∧
      extraV (F := F) r * extraU (F := F) r = 0 := by
  fin_cases r <;>
    (constructor <;>
      (rw [extraU, extraV, d8Of_mul, d8Of_zero_iff]
       constructor
       all_goals
         ext i j
         fin_cases i <;> fin_cases j <;>
           simp only [extraX0, extraX1, extraY0, extraY1, Fin.zero_eta, Fin.mk_one,
             Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
             Matrix.cons_val_succ, Matrix.cons_val, Matrix.mul_apply,
             Matrix.add_apply, Matrix.zero_apply, Fin.sum_univ_two, matE_apply,
             if_true, if_false, ↓reduceIte, Fin.reduceEq, one_mul, mul_one,
             mul_zero, zero_mul, add_zero, zero_add, neg_zero, mul_neg, neg_mul,
             add_neg_cancel, and_self, true_and, and_true, and_false, false_and,
             zero_pow, sub_self] <;>
           first | rfl | ring))

lemma extraTensor_mem_W0 (r : Fin 6) :
    extraTensor (F := F) r ∈ ZpdPaper.W0 F (ZpdPaper.D8 F) := by
  obtain ⟨h1, h2⟩ := extra_zero (F := F) r
  exact Submodule.subset_span ⟨extraU r, extraV r, h1, h2, rfl⟩

/-- First row index of the extra evaluation functionals. -/
def aP1 : Fin 6 → Fin 2 × Fin 2 :=
  ![(0, 0), (0, 0), (0, 1), (1, 0), (0, 0), (0, 0)]
def aQ1 : Fin 6 → Fin 2 × Fin 2 :=
  ![(0, 1), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
def aP2 : Fin 6 → Fin 2 × Fin 2 :=
  ![(0, 1), (1, 0), (1, 1), (1, 1), (0, 1), (1, 0)]
def aQ2 : Fin 6 → Fin 2 × Fin 2 :=
  ![(1, 1), (1, 1), (0, 1), (1, 0), (1, 0), (0, 1)]

/-- A coordinate functional in the `(0,1)` block of `D₈ ⊗ D₈`. -/
def coord01 (p q : Fin 2 × Fin 2) :
    (ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F) →ₗ[F] F :=
  tensorCoordFun (p.1, p.2, 0) (q.1, q.2, 1)

/-- The six block-`(0,1)` annihilator functionals used to separate the extra
zero pairs. -/
def fExtra (j : Fin 6) : (ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F) →ₗ[F] F :=
  coord01 (aP1 j) (aQ1 j) + coord01 (aP2 j) (aQ2 j)

/-- Evaluation of the annihilator forms on the nine `M₂` zero pairs. -/
def aeval (j : Fin 6) (r : Fin 9) : F :=
  m2Coord (m2V r) (aQ1 j) * m2Coord (m2U r) (aP1 j) +
    m2Coord (m2V r) (aQ2 j) * m2Coord (m2U r) (aP2 j)

set_option maxHeartbeats 1000000 in
lemma aeval_zero (j : Fin 6) (r : Fin 9) : aeval (F := F) j r = 0 := by
  fin_cases j <;> fin_cases r <;>
    simp only [aeval, aP1, aQ1, aP2, aQ2, m2U, m2V, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, Matrix.cons_val, Matrix.add_apply, matE_apply,
      m2Coord_apply_pair, Prod.mk.injEq, if_true, if_false, ↓reduceIte, Fin.reduceEq,
      mul_one, mul_zero, zero_mul, one_mul, add_zero, zero_add, neg_zero, mul_neg,
      neg_mul, add_neg_cancel, and_self, true_and, and_true, and_false, false_and] <;>
    first | rfl | ring

/-- The six extra functionals vanish on the nine block-`(0,1)` vectors. -/
lemma fExtra_block01 (j : Fin 6) (i : Fin 9) :
    fExtra (F := F) j (blockVec (F := F) (0 : Fin 2) 1 i) = 0 := by
  simp only [fExtra, LinearMap.add_apply, coord01]
  rw [tensorCoordFun_blockVec (F := F) (a := 0) (b := 1),
    tensorCoordFun_blockVec (F := F) (a := 0) (b := 1)]
  rw [if_pos (by constructor <;> rfl), if_pos (by constructor <;> rfl)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero ?_
  intro r _
  have h := aeval_zero (F := F) j r
  simp only [aeval] at h
  rw [← mul_add, h, mul_zero]

/-- The six extra functionals vanish on all forty-three block vectors. -/
lemma fExtra_u43_zero (j : Fin 6) (s : Block43Idx) :
    fExtra (F := F) j (u43 (F := F) s) = 0 := by
  rcases s with ⟨t, i⟩ | ⟨p, q⟩
  have h01 : (0 : Fin 2) ≠ 1 := fun h => absurd (congrArg Fin.val h) (by norm_num)
  have h10 : (1 : Fin 2) ≠ 0 := fun h => absurd (congrArg Fin.val h) (by norm_num)
  · -- left vectors: blocks `(0,0)`, `(0,1)`, `(1,0)`
    fin_cases t
    · -- block `(0,0)`: `q`-coordinate `e = 1` incompatible with block `b = 0`
      simp only [u43, blockTag, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons, fExtra, LinearMap.add_apply, coord01]
      rw [tensorCoordFun_blockVec_of_tag_ne (a := 0) (b := 0) (a' := 0) (b' := 1)
        (by right; exact h01) i _ _ rfl rfl,
        tensorCoordFun_blockVec_of_tag_ne (a := 0) (b := 0) (a' := 0) (b' := 1)
        (by right; exact h01) i _ _ rfl rfl]
      simp only [add_zero]
    · -- block `(0,1)`: reduces to the annihilator computation
      simp only [u43, blockTag, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons]
      exact fExtra_block01 j i
    · -- block `(1,0)`: `p`-coordinate `e = 0` incompatible with block `a = 1`
      simp only [u43, blockTag, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
        Matrix.head_cons, Matrix.tail_cons, fExtra, LinearMap.add_apply, coord01]
      rw [tensorCoordFun_blockVec_of_tag_ne (a := 1) (b := 0) (a' := 0) (b' := 1)
        (by left; exact h10) i _ _ rfl rfl,
        tensorCoordFun_blockVec_of_tag_ne (a := 1) (b := 0) (a' := 0) (b' := 1)
        (by left; exact fun h => absurd (congrArg Fin.val h) (by norm_num)) i _ _ rfl rfl]
      simp only [add_zero]
  · -- right vectors: `ε ⊗ ε` block; `e = 0` on the first factor is incompatible
    simp only [u43, fExtra, LinearMap.add_apply, coord01]
    have hne : ((0 : Fin 2) ≠ 1) := fun h => absurd (congrArg Fin.val h) (by norm_num)
    rw [tensorCoordFun_b11Vec_of_ne_left (F := F) (p := p) (p' := q)
      (p0 := ((aP1 j).1, (aP1 j).2, 0)) (q0 := ((aQ1 j).1, (aQ1 j).2, 1)) hne,
      tensorCoordFun_b11Vec_of_ne_left (F := F) (p := p) (p' := q)
      (p0 := ((aP2 j).1, (aP2 j).2, 0)) (q0 := ((aQ2 j).1, (aQ2 j).2, 1)) hne]
    simp only [add_zero]

end D8Extras

end

end Dim8Defects
end Zpd


namespace Zpd
namespace Dim8Defects

noncomputable section

section D8Extras2

variable {F : Type*} [Field F]

lemma coord01_extraTensor (p q : Fin 2 × Fin 2) (r : Fin 6) :
    coord01 (F := F) p q (extraTensor r) =
      extraX0 r p.1 p.2 * extraY1 r q.1 q.2 := by
  rw [extraTensor, coord01, tensorCoordFun_tmul, extraU, extraV,
    d8CoordFun_d8Of, d8CoordFun_d8Of]
  have hq : ¬ ((1 : Fin 2) = 0) := by
    intro h; exact absurd (congrArg Fin.val h) (by norm_num)
  simp [hq, mul_comm]

/-- The evaluation matrix of the six extra functionals on the six extra
zero-pair tensors. -/
def M6 : Matrix (Fin 6) (Fin 6) F := !![
  -1, 0, 0, 0, 0, 0;
  0, -1, 0, 0, 0, 0;
  0, 0, -1, 0, 0, 0;
  0, 0, 0, -1, 0, 0;
  0, 1, -1, 0, 0, -1;
  1, 0, 0, -1, -1, 0]

/-- The inverse of `M6`, used to form the six modified extra vectors. -/
def Amat : Matrix (Fin 6) (Fin 6) F := !![
  -1, 0, 0, 0, 0, 0;
  0, -1, 0, 0, 0, 0;
  0, 0, -1, 0, 0, 0;
  0, 0, 0, -1, 0, 0;
  -1, 0, 0, 1, 0, -1;
  0, -1, 1, 0, -1, 0]

set_option maxHeartbeats 1000000 in
lemma Amat_mul_M6 : Amat (F := F) * M6 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Amat, M6, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 1000000 in
lemma fExtra_extraTensor (r j : Fin 6) :
    fExtra (F := F) j (extraTensor r) = M6 r j := by
  simp only [fExtra, LinearMap.add_apply, coord01_extraTensor]
  fin_cases r <;> fin_cases j <;>
    simp only [aP1, aQ1, aP2, aQ2, extraX0, extraX1, extraY0, extraY1, M6,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, Matrix.of_apply, Matrix.add_apply, matE_apply, Prod.mk.injEq,
      if_true, if_false, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_mul, one_mul,
      add_zero, zero_add, neg_zero, mul_neg, neg_mul, add_neg_cancel, and_self,
      true_and, and_true, and_false, false_and] <;>
    first | rfl | ring

/-- The six modified extra vectors `wᵢ = ∑_r A_{ir} (easytensor_r)`. -/
def wVec (i : Fin 6) : ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F :=
  ∑ r : Fin 6, Amat (F := F) i r • extraTensor r

lemma wVec_mem_W0 (i : Fin 6) :
    wVec (F := F) i ∈ ZpdPaper.W0 F (ZpdPaper.D8 F) := by
  unfold wVec
  refine Submodule.sum_mem _ ?_
  intro r _
  exact Submodule.smul_mem _ _ (extraTensor_mem_W0 r)

lemma fExtra_wVec (i j : Fin 6) :
    fExtra (F := F) j (wVec i) = if i = j then (1 : F) else 0 := by
  have hsum : fExtra (F := F) j (wVec i) =
      ∑ r : Fin 6, Amat (F := F) i r * fExtra j (extraTensor r) := by
    simp only [wVec, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  have h : (∑ r : Fin 6, Amat (F := F) i r * fExtra j (extraTensor r)) =
      (Amat (F := F) * M6 (F := F)) i j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun r _ => by rw [fExtra_extraTensor])
  rw [h, Amat_mul_M6 (F := F), Matrix.one_apply]

/-- The forty-nine vectors in `D₈ ⊗ D₈` are linearly independent. -/
lemma u43_wVec_linearIndependent :
    LinearIndependent F (Sum.elim (u43 (F := F)) (wVec (F := F))) := by
  apply linearIndependent_of_split (u := u43 (F := F)) (w := wVec (F := F))
    (fu := f43 (F := F)) (fw := fExtra (F := F))
  · intro i j; exact f43_u43 i j
  · intro j i; exact fExtra_u43_zero j i
  · intro i j; exact fExtra_wVec i j

end D8Extras2

end

end Dim8Defects
end Zpd

namespace Zpd
namespace Dim8Defects

noncomputable section

/-! ## Assembly of Theorem `thm:d8` -/

section D8Assembly

variable {F : Type*} [Field F]

lemma finrank_D8 : Module.finrank F (ZpdPaper.D8 F) = 8 := by
  rw [d8Coord.finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp [D8Idx]

lemma finrank_dualNumber : Module.finrank F (DualNumber F) = 2 := by
  change Module.finrank F (F × F) = 2
  rw [Module.finrank_prod]
  norm_num

lemma finrank_commutator_D8 :
    Module.finrank F (ZpdPaper.commutatorSubspace F (ZpdPaper.D8 F)) = 6 := by
  haveI : Module.Finite F (DualNumber F) := by
    change Module.Finite F (F × F)
    infer_instance
  exact finrank_commutator_matrix2 (F := F) (R := DualNumber F) finrank_dualNumber

lemma rank_TA_D8 :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F (ZpdPaper.D8 F))) = 14 ∧
      Module.finrank F (LinearMap.ker (ZpdPaper.TA F (ZpdPaper.D8 F))) = 50 := by
  haveI : FiniteDimensional F (ZpdPaper.D8 F) :=
    Module.finite_of_finrank_pos (by rw [finrank_D8]; norm_num)
  have h := ZpdPaper.lem_rank_identity (F := F) (A := ZpdPaper.D8 F)
  dsimp only at h
  rw [finrank_D8, finrank_commutator_D8] at h
  exact h

/-- Bundling the forty-nine independent vectors into `W₀(D₈)`. -/
def v49 : Sum Block43Idx (Fin 6) → ZpdPaper.W0 F (ZpdPaper.D8 F)
  | Sum.inl a => ⟨u43 a, u43_mem_W0 a⟩
  | Sum.inr r => ⟨wVec r, wVec_mem_W0 r⟩

lemma v49_linearIndependent : LinearIndependent F (v49 (F := F)) := by
  apply LinearIndependent.of_comp (ZpdPaper.W0 F (ZpdPaper.D8 F)).subtype
  have hfun : ((ZpdPaper.W0 F (ZpdPaper.D8 F)).subtype ∘ v49 (F := F))
      = Sum.elim (u43 (F := F)) (wVec (F := F)) := by
    funext s
    cases s <;> rfl
  rw [hfun]
  exact u43_wVec_linearIndependent (F := F)

lemma finrank_tensor_D8 :
    Module.finrank F (ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F) = 64 := by
  rw [Module.finrank_tensorProduct, finrank_D8]

lemma finite_tensor_D8 : Module.Finite F (ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F) :=
  Module.finite_of_finrank_pos (by rw [finrank_tensor_D8]; norm_num)

lemma finrank_W0_D8_ge :
    49 ≤ Module.finrank F (ZpdPaper.W0 F (ZpdPaper.D8 F)) := by
  haveI : Module.Finite F (ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F) := finite_tensor_D8
  have h := (v49_linearIndependent (F := F)).fintype_card_le_finrank
  have hcard : Fintype.card (Sum Block43Idx (Fin 6)) = 49 := by
    simp [Block43Idx, Fintype.card_sum, Fintype.card_prod]
  rwa [hcard] at h

/-- The witness tensor `t_D = E₁₁ ⊗ ε E₁₁ - ε E₁₁ ⊗ E₁₁`. -/
def tDWitness : ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F :=
  matE 0 0 (1 : DualNumber F) ⊗ₜ[F] matE 0 0 (DualNumber.eps : DualNumber F) -
    matE 0 0 (DualNumber.eps : DualNumber F) ⊗ₜ[F] matE 0 0 (1 : DualNumber F)

lemma tDWitness_ker :
    ZpdPaper.TA F (ZpdPaper.D8 F) tDWitness = 0 := by
  have h := (Models.D8_witness_ker_not_W0 F).1
  simpa [tDWitness, ZpdPaper.TA, Models.matE] using h

lemma tDWitness_val : Models.d8TensorForm F tDWitness = 1 := by
  have h1 : Models.d8Form F (matE 0 0 (1 : DualNumber F))
      (matE 0 0 (DualNumber.eps : DualNumber F)) = 1 := by
    simp [Models.d8Form_apply, Models.d8Fst, Models.d8Snd, matE_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, DualNumber,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one,
      TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, DualNumber.fst_eps,
      DualNumber.snd_eps]
  have h2 : Models.d8Form F (matE 0 0 (DualNumber.eps : DualNumber F))
      (matE 0 0 (1 : DualNumber F)) = 0 := by
    simp [Models.d8Form_apply, Models.d8Fst, Models.d8Snd, matE_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, DualNumber,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one,
      TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, DualNumber.fst_eps,
      DualNumber.snd_eps]
  simp [tDWitness, map_sub, Models.d8TensorForm_tmul, h1, h2]

lemma d8TensorForm_eq_zero_of_mem_W0 {z : ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F}
    (hz : z ∈ ZpdPaper.W0 F (ZpdPaper.D8 F)) :
    Models.d8TensorForm F z = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro t ⟨x, y, hxy, hyx, rfl⟩
    change Models.d8TensorForm F (x ⊗ₜ[F] y) = 0
    rw [Models.d8TensorForm_tmul]
    exact Models.d8Form_eq_zero_of_twoSidedZero F hxy hyx
  · simp only [map_zero]
  · intro a b _ _ ha hb
    simp [map_add, ha, hb]
  · intro c a _ ha
    simp [map_smul, ha]

/-- The map `z ↦ (T z, Φ_D z)`. -/
def upperMap : (ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F) →ₗ[F]
    ((ZpdPaper.D8 F × ZpdPaper.D8 F) × F) :=
  (ZpdPaper.TA F (ZpdPaper.D8 F)).prod (Models.d8TensorForm F)

lemma range_upperMap_eq :
    LinearMap.range (upperMap (F := F)) =
      (LinearMap.range (ZpdPaper.TA F (ZpdPaper.D8 F))).prod ⊤ := by
  apply le_antisymm
  · rintro ⟨⟨u1, u2⟩, c⟩ ⟨z, hz⟩
    rw [← hz]
    exact Submodule.mem_prod.mpr ⟨⟨z, rfl⟩, trivial⟩
  · rintro ⟨⟨u1, u2⟩, c⟩ hmem
    rw [Submodule.mem_prod] at hmem
    rcases hmem with ⟨⟨z0, hz0⟩, _⟩
    refine ⟨z0 + (c - Models.d8TensorForm F z0) • tDWitness, ?_⟩
    have h1 : ZpdPaper.TA F (ZpdPaper.D8 F)
        (z0 + (c - Models.d8TensorForm F z0) • tDWitness) = (u1, u2) := by
      rw [map_add, map_smul, tDWitness_ker, smul_zero, add_zero, hz0]
    have h2 : Models.d8TensorForm F
        (z0 + (c - Models.d8TensorForm F z0) • tDWitness) = c := by
      rw [map_add, map_smul, tDWitness_val, smul_eq_mul, mul_one]
      ring
    change (ZpdPaper.TA F (ZpdPaper.D8 F)
        (z0 + (c - Models.d8TensorForm F z0) • tDWitness),
      Models.d8TensorForm F (z0 + (c - Models.d8TensorForm F z0) • tDWitness)) =
      ((u1, u2), c)
    rw [h1, h2]

lemma finrank_range_upperMap :
    Module.finrank F (LinearMap.range (upperMap (F := F))) = 15 := by
  haveI : Module.Finite F (ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F) := finite_tensor_D8
  rw [range_upperMap_eq]
  have e := Submodule.prodEquiv (LinearMap.range (ZpdPaper.TA F (ZpdPaper.D8 F)))
    (⊤ : Submodule F F)
  rw [e.finrank_eq, Module.finrank_prod]
  have hTA := (rank_TA_D8 (F := F)).1
  rw [hTA]
  simp only [finrank_top, Module.finrank_self]

lemma finrank_ker_upperMap :
    Module.finrank F (LinearMap.ker (upperMap (F := F))) = 49 := by
  haveI : Module.Finite F (ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F) := finite_tensor_D8
  have hrn := LinearMap.finrank_range_add_finrank_ker (upperMap (F := F))
  rw [finrank_range_upperMap, finrank_tensor_D8] at hrn
  linarith

lemma W0_le_ker_upperMap :
    ZpdPaper.W0 F (ZpdPaper.D8 F) ≤ LinearMap.ker (upperMap (F := F)) := by
  intro z hz
  rw [LinearMap.mem_ker]
  change (ZpdPaper.TA F (ZpdPaper.D8 F) z, Models.d8TensorForm F z) = (0, 0)
  apply Prod.ext
  · exact LinearMap.mem_ker.mp (Z2TwoSided_le_ker_twoSidedMulMap hz)
  · exact d8TensorForm_eq_zero_of_mem_W0 hz

lemma finrank_W0_D8_le :
    Module.finrank F (ZpdPaper.W0 F (ZpdPaper.D8 F)) ≤ 49 := by
  haveI : Module.Finite F (ZpdPaper.D8 F ⊗[F] ZpdPaper.D8 F) := finite_tensor_D8
  have hle := Submodule.finrank_mono (W0_le_ker_upperMap (F := F))
  have hfin : Module.finrank F (LinearMap.ker (upperMap (F := F))) = 49 :=
    finrank_ker_upperMap
  rwa [hfin] at hle

theorem finrank_W0_D8 :
    Module.finrank F (ZpdPaper.W0 F (ZpdPaper.D8 F)) = 49 :=
  le_antisymm (finrank_W0_D8_le) (finrank_W0_D8_ge)

/-- **Theorem `thm:d8`**: exact rank, kernel, `W₀` dimension and defect of
`D₈ = M₂(F[ε]/(ε²))` over every field `F`. -/
theorem thm_d8_data :
    Module.finrank F (LinearMap.range (ZpdPaper.TA F (ZpdPaper.D8 F))) = 14 ∧
      Module.finrank F (LinearMap.ker (ZpdPaper.TA F (ZpdPaper.D8 F))) = 50 ∧
      Module.finrank F (ZpdPaper.W0 F (ZpdPaper.D8 F)) = 49 ∧
      ZpdPaper.delta F (ZpdPaper.D8 F) = 1 := by
  obtain ⟨hrank, hker⟩ := rank_TA_D8 (F := F)
  refine ⟨hrank, hker, finrank_W0_D8, ?_⟩
  unfold ZpdPaper.delta
  rw [hker, finrank_W0_D8]

end D8Assembly

end

end Dim8Defects
end Zpd
