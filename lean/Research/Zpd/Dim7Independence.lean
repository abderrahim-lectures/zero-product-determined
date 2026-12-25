import Research.Zpd.Dim7Indep
import Research.Zpd.Dim7Bridge
import Research.Zpd.Dim7LeftRight
import Research.Zpd.Dim7Kernels

/-!
# Intrinsicness of the multiplication kernel slice (`prop:independence`)

This module formalises Proposition `prop:independence` of
`papers/zpd-affine-rank-dim7.tex` for the canonical fixed-basis model
`Zpd.Dim7.Alg7 K` over an arbitrary field `K`.

For an algebra `A` and a decomposition `A = X₁ ⊕ X₀ = Y₁ ⊕ Y₀` as in
Definition 1.1, together with bases of `X₁` and `Y₁`, the paper forms the
`3 × 3` kernel slice `𝒦_β = ker β`.  We show:

* `mAlg_eq_mA_kernelSlice`: the intrinsic rank-avoidance number `m(A)`
  equals `mA` of the kernel slice for *every* choice of decomposition and
  bases;
* `mA_kernelSlice_independent`: the value `mA` of the kernel slice is
  independent of the decomposition and bases;
* `kernelSlice_normal_form_independent` and
  `kernelSlice_normal_form_unique`: the left-right equivalence class of
  the kernel slice (and hence which of `K_A, K_{A'}, K_B, K_C, K_{A''}`
  it is equivalent to) does not depend on the choices;
* `mAlg_independent_of_kernelSlice`: if any choice yields a left-right
  representative `N` with `mA N = n`, then every choice has `m(A) = n`.

The decomposition-change computation itself is provided by the shared
module `Research.Zpd.Dim7Indep` (`decomp_kernel_leftRightEquiv`,
`kernelSub_normal_form_independent`); the new content here is the
canonical-`AnnL`/`AnnR` interface, the construction of adapted linear
equivalences from arbitrary decompositions and bases, the comparison of
their `Dim7Bridge.betaMat` kernels with the paper's `kernelSub`, and the
resulting transport to `mAlg` via `Dim7Bridge.mAlg_eq_mA_betaMat`.
-/

open Matrix
open scoped Matrix BigOperators

namespace ZpdDim7Independence

open Zpd.Dim7

variable {K : Type*} [Field K]

/-! ## Indices and elementary identifications -/

/-- The standard embedding of `Fin 3` into `Fin 7` used by
`ZpdDim7Bridge.topVec`. -/
def topIdx (i : Fin 3) : Fin 7 := Fin.castLE (by norm_num : 3 ≤ 7) i

lemma topVec_eq_bvec (i : Fin 3) :
    ZpdDim7Bridge.topVec (K := K) i = bvec (topIdx i) := rfl

lemma finSumFinEquiv_symm_castLE (i : Fin 3) :
    (finSumFinEquiv (m := 3) (n := 4)).symm (topIdx i) = Sum.inl i := by
  have h : finSumFinEquiv (m := 3) (n := 4) (Sum.inl i) = topIdx i := by
    rw [finSumFinEquiv_apply_left]
    ext
    rfl
  rw [← h, Equiv.symm_apply_apply]

/-! ## Adapted bases and equivalences of `V₇` -/

/-- A basis of a four-dimensional submodule of `V₇`. -/
noncomputable def zeroBasis (U0 : Submodule K (V7 K))
    (h0 : Module.finrank K U0 = 4) : Module.Basis (Fin 4) K U0 :=
  Module.finBasisOfFinrankEq K U0 h0

/-- A basis of `V₇` whose first three vectors are `b` and whose last four
vectors lie in `U0`, for a complementary decomposition `V₇ = U1 ⊕ U0`. -/
noncomputable def combinedBasis (U1 U0 : Submodule K (V7 K))
    (h : IsCompl U1 U0) (h0 : Module.finrank K U0 = 4)
    (b : Module.Basis (Fin 3) K U1) : Module.Basis (Fin 7) K (V7 K) :=
  let e : (U1 × U0) ≃ₗ[K] V7 K := Submodule.prodEquivOfIsCompl U1 U0 h
  (((b.prod (zeroBasis U0 h0)).map e).reindex (finSumFinEquiv (m := 3) (n := 4)))

lemma combinedBasis_apply (U1 U0 : Submodule K (V7 K))
    (h : IsCompl U1 U0) (h0 : Module.finrank K U0 = 4)
    (b : Module.Basis (Fin 3) K U1) (i : Fin 7) :
    combinedBasis U1 U0 h h0 b i =
      Submodule.prodEquivOfIsCompl U1 U0 h
        ((b.prod (zeroBasis U0 h0))
          ((finSumFinEquiv (m := 3) (n := 4)).symm i)) := by
  simp only [combinedBasis, Module.Basis.reindex_apply, Module.Basis.map_apply]

lemma combinedBasis_top (U1 U0 : Submodule K (V7 K))
    (h : IsCompl U1 U0) (h0 : Module.finrank K U0 = 4)
    (b : Module.Basis (Fin 3) K U1) (i : Fin 3) :
    combinedBasis U1 U0 h h0 b (topIdx i) = ((b i : U1) : V7 K) := by
  rw [combinedBasis_apply, finSumFinEquiv_symm_castLE, Submodule.coe_prodEquivOfIsCompl',
    Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd]
  simp only [Submodule.coe_zero, add_zero]

lemma combinedBasis_bottom_mem (U1 U0 : Submodule K (V7 K))
    (h : IsCompl U1 U0) (h0 : Module.finrank K U0 = 4)
    (b : Module.Basis (Fin 3) K U1) (i : Fin 7) (hi : 3 ≤ i.val) :
    combinedBasis U1 U0 h h0 b i ∈ U0 := by
  rw [combinedBasis_apply]
  rcases hsym : (finSumFinEquiv (m := 3) (n := 4)).symm i with j | k
  · exfalso
    have hfi : finSumFinEquiv (m := 3) (n := 4) (Sum.inl j) = i := by
      rw [← hsym, Equiv.apply_symm_apply]
    have hv : j.val = i.val := by
      have hv' := congrArg Fin.val hfi
      rw [finSumFinEquiv_apply_left] at hv'
      simpa only [Fin.val_castAdd] using hv'
    have hi3 : i.val < 3 := hv ▸ j.isLt
    exact absurd hi3 (Nat.not_lt.mpr hi)
  · rw [Submodule.coe_prodEquivOfIsCompl', Module.Basis.prod_apply_inr_fst,
      Module.Basis.prod_apply_inr_snd]
    simpa only [Submodule.coe_zero, zero_add] using (zeroBasis U0 h0 k).2

/-- The linear equivalence `V₇ ≃ V₇` sending the first three standard basis
vectors to `b` and the last four into `U0`. -/
noncomputable def adaptedEquiv (U1 U0 : Submodule K (V7 K))
    (h : IsCompl U1 U0) (h0 : Module.finrank K U0 = 4)
    (b : Module.Basis (Fin 3) K U1) : V7 K ≃ₗ[K] V7 K :=
  (Pi.basisFun K (Fin 7)).equiv (combinedBasis U1 U0 h h0 b) (Equiv.refl (Fin 7))

lemma adaptedEquiv_bvec (U1 U0 : Submodule K (V7 K))
    (h : IsCompl U1 U0) (h0 : Module.finrank K U0 = 4)
    (b : Module.Basis (Fin 3) K U1) (i : Fin 7) :
    adaptedEquiv U1 U0 h h0 b (bvec i) = combinedBasis U1 U0 h h0 b i := by
  have hb := Module.Basis.equiv_apply (Pi.basisFun K (Fin 7)) i
    (combinedBasis U1 U0 h h0 b) (Equiv.refl (Fin 7))
  simpa only [adaptedEquiv, bvec, Pi.basisFun_apply, Equiv.refl_apply] using hb

lemma adaptedEquiv_top (U1 U0 : Submodule K (V7 K))
    (h : IsCompl U1 U0) (h0 : Module.finrank K U0 = 4)
    (b : Module.Basis (Fin 3) K U1) (i : Fin 3) :
    adaptedEquiv U1 U0 h h0 b (ZpdDim7Bridge.topVec (K := K) i) = ((b i : U1) : V7 K) := by
  rw [topVec_eq_bvec, adaptedEquiv_bvec, combinedBasis_top]

lemma adaptedEquiv_bottom_mem (U1 U0 : Submodule K (V7 K))
    (h : IsCompl U1 U0) (h0 : Module.finrank K U0 = 4)
    (b : Module.Basis (Fin 3) K U1) (i : Fin 7) (hi : 3 ≤ i.val) :
    adaptedEquiv U1 U0 h h0 b (bvec i) ∈ U0 := by
  rw [adaptedEquiv_bvec]
  exact combinedBasis_bottom_mem U1 U0 h h0 b i hi

/-! ## Adapters for the two factors of a paper decomposition -/

/-- The adapted equivalence attached to the left factor `X₁` and a basis of
it. -/
noncomputable def adaptedX (A : Alg7 K) (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) : V7 K ≃ₗ[K] V7 K :=
  adaptedEquiv D.X1 D.X0 D.hX (Zpd.Dim7.Indep.Decomp.finrank_X0 A D) bX

/-- The adapted equivalence attached to the right factor `Y₁` and a basis of
it. -/
noncomputable def adaptedY (A : Alg7 K) (D : Zpd.Dim7.Indep.Decomp A)
    (bY : Module.Basis (Fin 3) K D.Y1) : V7 K ≃ₗ[K] V7 K :=
  adaptedEquiv D.Y1 D.Y0 D.hY (Zpd.Dim7.Indep.Decomp.finrank_Y0 A D) bY

lemma adaptedX_top (A : Alg7 K) (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (i : Fin 3) :
    adaptedX A D bX (ZpdDim7Bridge.topVec (K := K) i) = ((bX i : D.X1) : V7 K) :=
  adaptedEquiv_top D.X1 D.X0 D.hX (Zpd.Dim7.Indep.Decomp.finrank_X0 A D) bX i

lemma adaptedY_top (A : Alg7 K) (D : Zpd.Dim7.Indep.Decomp A)
    (bY : Module.Basis (Fin 3) K D.Y1) (i : Fin 3) :
    adaptedY A D bY (ZpdDim7Bridge.topVec (K := K) i) = ((bY i : D.Y1) : V7 K) :=
  adaptedEquiv_top D.Y1 D.Y0 D.hY (Zpd.Dim7.Indep.Decomp.finrank_Y0 A D) bY i

lemma adaptedX_annL_bottom (A : Alg7 K) (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (i : Fin 7) (hi : 3 ≤ i.val) :
    adaptedX A D bX (bvec i) ∈ AnnL A := by
  unfold adaptedX
  exact D.hX0 (adaptedEquiv_bottom_mem D.X1 D.X0 D.hX
    (Zpd.Dim7.Indep.Decomp.finrank_X0 A D) bX i hi)

lemma adaptedY_annR_bottom (A : Alg7 K) (D : Zpd.Dim7.Indep.Decomp A)
    (bY : Module.Basis (Fin 3) K D.Y1) (i : Fin 7) (hi : 3 ≤ i.val) :
    adaptedY A D bY (bvec i) ∈ AnnR A := by
  unfold adaptedY
  exact D.hY0 (adaptedEquiv_bottom_mem D.Y1 D.Y0 D.hY
    (Zpd.Dim7.Indep.Decomp.finrank_Y0 A D) bY i hi)

/-! ## The bridge Jacobian equals the paper's kernel slice -/

/-- In the adapted bases coming from a decomposition, `Dim7Bridge.betaMat`
is exactly `Zpd.Dim7.Indep.betaMat`. -/
lemma betaMat_eq_indep (A : Alg7 K) (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    ZpdDim7Bridge.betaMat A (adaptedX A D bX) (adaptedY A D bY) =
      Zpd.Dim7.Indep.betaMat A D bX bY := by
  apply LinearMap.ext
  intro M
  rw [Zpd.Dim7.Indep.betaMat_apply]
  change (∑ i : Fin 3, ∑ j : Fin 3,
      M i j • A.mul ((adaptedX A D bX) (ZpdDim7Bridge.topVec (K := K) i))
        ((adaptedY A D bY) (ZpdDim7Bridge.topVec (K := K) j))) =
    ∑ i : Fin 3, ∑ j : Fin 3,
      M i j • A.mul ((bX i : D.X1) : V7 K) ((bY j : D.Y1) : V7 K)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [adaptedX_top, adaptedY_top]

lemma ker_betaMat_eq_kernelSub (A : Alg7 K) (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    LinearMap.ker (ZpdDim7Bridge.betaMat A (adaptedX A D bX) (adaptedY A D bY)) =
      Zpd.Dim7.Indep.kernelSub A D bX bY := by
  rw [betaMat_eq_indep]
  rfl

/-- **Bridge to `mAlg`:** for every decomposition and every pair of bases of
its `X₁`, `Y₁`, the intrinsic number `m(A)` equals `mA` of the corresponding
kernel slice. -/
theorem mAlg_eq_mA_kernelSub (A : Alg7 K) (D : Zpd.Dim7.Indep.Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    mAlg A = ZpdDim7Exact.mA (Zpd.Dim7.Indep.kernelSub A D bX bY) := by
  have hbridge := ZpdDim7Bridge.mAlg_eq_mA_betaMat A
    (adaptedX A D bX) (adaptedY A D bY)
    (adaptedX_annL_bottom A D bX) (adaptedY_annR_bottom A D bY)
  rw [hbridge, ker_betaMat_eq_kernelSub]

/-! ## Canonical decomposition data and transport of the results -/

/-- A decomposition `A = X₁ ⊕ X₀ = Y₁ ⊕ Y₀` as in Definition 1.1, phrased
with the canonical annihilators `AnnL`, `AnnR`. -/
structure Decomp (A : Alg7 K) where
  X1 : Submodule K (V7 K)
  X0 : Submodule K (V7 K)
  Y1 : Submodule K (V7 K)
  Y0 : Submodule K (V7 K)
  hX : IsCompl X1 X0
  hY : IsCompl Y1 Y0
  hX0 : X0 ≤ AnnL A
  hY0 : Y0 ≤ AnnR A
  hX1 : Module.finrank K X1 = 3
  hY1 : Module.finrank K Y1 = 3

/-- Forget the canonical annihilator phrasing to the shared `Dim7Indep`
decomposition structure (the two annihilator definitions are definitionally
equal). -/
def Decomp.toIndep (A : Alg7 K) (D : Decomp A) : Zpd.Dim7.Indep.Decomp A where
  X1 := D.X1
  X0 := D.X0
  Y1 := D.Y1
  Y0 := D.Y0
  hX := D.hX
  hY := D.hY
  hX0 := D.hX0
  hY0 := D.hY0
  hX1 := D.hX1
  hY1 := D.hY1

lemma Indep_annL_eq (A : Alg7 K) : Zpd.Dim7.Indep.annL A = AnnL A := rfl
lemma Indep_annR_eq (A : Alg7 K) : Zpd.Dim7.Indep.annR A = AnnR A := rfl

/-- The canonical square `A²` agrees with the square used in
`Dim7Indep`. -/
lemma Indep_A2_eq (A : Alg7 K) : Zpd.Dim7.Indep.A2 A = A2 A := by
  unfold Zpd.Dim7.Indep.A2 Zpd.Dim7.A2 apow powStep
  congr 1
  ext z
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    exact ⟨x, trivial, y, h.symm⟩
  · rintro ⟨x, -, y, h⟩
    exact ⟨⟨x, y⟩, h.symm⟩

lemma Decomp.finrank_X0 (A : Alg7 K) (D : Decomp A) :
    Module.finrank K D.X0 = 4 :=
  Zpd.Dim7.Indep.Decomp.finrank_X0 A D.toIndep

lemma Decomp.finrank_Y0 (A : Alg7 K) (D : Decomp A) :
    Module.finrank K D.Y0 = 4 :=
  Zpd.Dim7.Indep.Decomp.finrank_Y0 A D.toIndep

/-- Membership in the decomposition class yields a canonical decomposition
witness. -/
lemma nonempty_decomp_of_inDecompClass (A : Alg7 K) (h : InDecompClass A) :
    Nonempty (Decomp A) := by
  rcases h.2 with ⟨X1, X0, Y1, Y0, hX, hY, hX0, hY0, hX1, hY1⟩
  exact ⟨⟨X1, X0, Y1, Y0, hX, hY, hX0, hY0, hX1, hY1⟩⟩

/-- A chosen canonical decomposition witness from membership in the
decomposition class. -/
noncomputable def decompOfInDecompClass (A : Alg7 K) (h : InDecompClass A) :
    Decomp A :=
  Classical.choice (nonempty_decomp_of_inDecompClass A h)

lemma inDecompClass_iff_finrank_A2_and_decomp (A : Alg7 K) :
    InDecompClass A ↔ Module.finrank K (A2 A) = 5 ∧ Nonempty (Decomp A) := by
  constructor
  · intro h
    exact ⟨h.1, nonempty_decomp_of_inDecompClass A h⟩
  · rintro ⟨hA2, ⟨D⟩⟩
    exact ⟨hA2, D.X1, D.X0, D.Y1, D.Y0, D.hX, D.hY, D.hX0, D.hY0, D.hX1, D.hY1⟩

/-- The kernel slice associated with a canonical decomposition and bases of
its `X₁`, `Y₁`. -/
noncomputable def kernelSlice (A : Alg7 K) (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    Submodule K (ZpdPaper.Mat3 K) :=
  Zpd.Dim7.Indep.kernelSub A D.toIndep bX bY

/-- `m(A)` equals `mA` of the kernel slice for every canonical decomposition
and every pair of bases. -/
theorem mAlg_eq_mA_kernelSlice (A : Alg7 K) (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    mAlg A = ZpdDim7Exact.mA (kernelSlice A D bX bY) :=
  mAlg_eq_mA_kernelSub A D.toIndep bX bY

/-- **Independence of `mA` of the kernel slice** from the choice of
decomposition and bases (Proposition `prop:independence`, numerical part). -/
theorem mA_kernelSlice_independent (A : Alg7 K) (D D' : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (bX' : Module.Basis (Fin 3) K D'.X1) (bY' : Module.Basis (Fin 3) K D'.Y1) :
    ZpdDim7Exact.mA (kernelSlice A D bX bY) =
      ZpdDim7Exact.mA (kernelSlice A D' bX' bY') := by
  have h := Zpd.Dim7.Indep.decomp_kernel_leftRightEquiv A D.toIndep D'.toIndep
    bX bY bX' bY'
  exact (ZpdDim7Exact.mA_of_leftRightEquiv h).symm

/-- **Independence of the left-right equivalence class of the kernel
slice** from the choice of decomposition and bases (the structural part of
Proposition `prop:independence`). -/
theorem kernelSlice_normal_form_independent (A : Alg7 K) (D D' : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (bX' : Module.Basis (Fin 3) K D'.X1) (bY' : Module.Basis (Fin 3) K D'.Y1)
    (N : Submodule K (ZpdPaper.Mat3 K)) :
    ZpdDim7.LeftRightEquiv N (kernelSlice A D bX bY) ↔
      ZpdDim7.LeftRightEquiv N (kernelSlice A D' bX' bY') :=
  Zpd.Dim7.Indep.kernelSub_normal_form_independent A D.toIndep D'.toIndep
    bX bY bX' bY' N

/-- Two normal forms obtained from two choices of decomposition and bases
are left-right equivalent to each other. -/
theorem kernelSlice_normal_form_unique (A : Alg7 K) (D D' : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (bX' : Module.Basis (Fin 3) K D'.X1) (bY' : Module.Basis (Fin 3) K D'.Y1)
    (N N' : Submodule K (ZpdPaper.Mat3 K))
    (hN : ZpdDim7.LeftRightEquiv N (kernelSlice A D bX bY))
    (hN' : ZpdDim7.LeftRightEquiv N' (kernelSlice A D' bX' bY')) :
    ZpdDim7.LeftRightEquiv N N' := by
  have h1 : ZpdDim7.LeftRightEquiv N (kernelSlice A D' bX' bY') :=
    (kernelSlice_normal_form_independent A D D' bX bY bX' bY' N).mp hN
  have h2 : ZpdDim7.LeftRightEquiv (kernelSlice A D' bX' bY') N' :=
    Zpd.Dim7.Indep.leftRightEquiv_symm hN'
  exact Zpd.Dim7.Indep.leftRightEquiv_trans h1 h2

/-- **Value of `m(A)` from any left-right normal form:** if for one choice
of decomposition and bases the kernel slice is left-right equivalent to a
subspace `N` with `mA N = n`, then `m(A) = n`. -/
theorem mAlg_eq_of_leftRightEquiv_normalForm (A : Alg7 K) (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (N : Submodule K (ZpdPaper.Mat3 K))
    (hN : ZpdDim7.LeftRightEquiv N (kernelSlice A D bX bY)) {n : ℕ}
    (hn : ZpdDim7Exact.mA N = n) :
    mAlg A = n := by
  rw [mAlg_eq_mA_kernelSlice A D bX bY]
  have hval : ZpdDim7Exact.mA (kernelSlice A D bX bY) = ZpdDim7Exact.mA N :=
    (ZpdDim7Exact.mA_of_leftRightEquiv hN).symm
  rw [hval, hn]

/-- **Full numerical independence over the decomposition class:** for any
two decompositions and bases of an algebra in the decomposition class, the
common value of `mA` of the kernel slice equals `mAlg A`, and in particular
does not depend on the choices. -/
theorem mAlg_independent_of_decomposition_class (A : Alg7 K)
    (_hA : InDecompClass A) (D D' : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (bX' : Module.Basis (Fin 3) K D'.X1) (bY' : Module.Basis (Fin 3) K D'.Y1) :
    mAlg A = ZpdDim7Exact.mA (kernelSlice A D bX bY) ∧
      ZpdDim7Exact.mA (kernelSlice A D bX bY) =
        ZpdDim7Exact.mA (kernelSlice A D' bX' bY') :=
  ⟨mAlg_eq_mA_kernelSlice A D bX bY,
    mA_kernelSlice_independent A D D' bX bY bX' bY'⟩

/-- For an algebra in the decomposition class, the kernel slice has
dimension `4`. -/
theorem finrank_kernelSlice_of_decompClass (A : Alg7 K) (hA : InDecompClass A)
    (D : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1) :
    Module.finrank K (kernelSlice A D bX bY) = 4 := by
  apply Zpd.Dim7.Indep.finrank_kernelSub A D.toIndep bX bY
  rw [Indep_A2_eq]
  exact hA.1

/-- Restatement of `mAlg_eq_mA_kernelSub` for a decomposition drawn from an
`InDecompClass` witness. -/
theorem mAlg_eq_mA_kernelSlice_of_decompClass (A : Alg7 K) (hA : InDecompClass A) :
    ∃ (D : Decomp A) (bX : Module.Basis (Fin 3) K D.X1)
      (bY : Module.Basis (Fin 3) K D.Y1),
        mAlg A = ZpdDim7Exact.mA (kernelSlice A D bX bY) := by
  let D : Decomp A := decompOfInDecompClass A hA
  let bX : Module.Basis (Fin 3) K D.X1 := Module.finBasisOfFinrankEq K D.X1 D.hX1
  let bY : Module.Basis (Fin 3) K D.Y1 := Module.finBasisOfFinrankEq K D.Y1 D.hY1
  refine ⟨D, bX, bY, ?_⟩
  exact mAlg_eq_mA_kernelSlice A D bX bY

/-- **Proposition `prop:independence`** in consolidated form: over an
arbitrary field, for an algebra in the decomposition class, every choice of
decomposition and bases gives the same `mAlg A` value, the same `mA` value,
the same left-right equivalence class of kernel slice, and kernel dimension
`4`. -/
theorem prop_independence (A : Alg7 K) (hA : InDecompClass A)
    (D D' : Decomp A)
    (bX : Module.Basis (Fin 3) K D.X1) (bY : Module.Basis (Fin 3) K D.Y1)
    (bX' : Module.Basis (Fin 3) K D'.X1) (bY' : Module.Basis (Fin 3) K D'.Y1) :
    mAlg A = ZpdDim7Exact.mA (kernelSlice A D bX bY) ∧
    mAlg A = ZpdDim7Exact.mA (kernelSlice A D' bX' bY') ∧
    (∀ N : Submodule K (ZpdPaper.Mat3 K),
      ZpdDim7.LeftRightEquiv N (kernelSlice A D bX bY) ↔
        ZpdDim7.LeftRightEquiv N (kernelSlice A D' bX' bY')) ∧
    Module.finrank K (kernelSlice A D bX bY) = 4 := by
  refine ⟨mAlg_eq_mA_kernelSlice A D bX bY,
    mAlg_eq_mA_kernelSlice A D' bX' bY', ?_,
    finrank_kernelSlice_of_decompClass A hA D bX bY⟩
  intro N
  exact kernelSlice_normal_form_independent A D D' bX bY bX' bY' N

end ZpdDim7Independence
