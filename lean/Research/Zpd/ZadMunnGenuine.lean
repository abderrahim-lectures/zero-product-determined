import Research.Zpd.ZadMunn
import Research.Zpd.MunnSemisimple
import Research.Zpd.MinimalNonunitalExamples

/-!
# Genuine Munn algebra model for `cor:munn-example`

The paper's `cor:munn-example` concerns the actual nonunital algebra
`A = M₂(B)`, `B = F[ε]/(ε²)`, with product `X * Y = X P Y` (`P = E₁₁`),
its regular left module, and the two-dimensional module `B` inflated along
`X ↦ X₀₀`.
-/

open scoped TensorProduct
open LinearMap
open Research.Zpd
open Zpd.Zad
open Zpd.ZadConcrete.Gen
open Zpd.ZadMunn

set_option linter.unusedSectionVars false

namespace Zpd
namespace ZadMunnGenuine

attribute [simp] MunnPaperM.MunnAlg.toMat_ofMat MunnPaperM.MunnAlg.toMat_add
  MunnPaperM.MunnAlg.toMat_smul MunnPaperM.MunnAlg.toMat_zero

@[simp] lemma finTwoEquiv_zero : finTwoEquiv (0 : Fin 2) = false := rfl
@[simp] lemma finTwoEquiv_one : finTwoEquiv (1 : Fin 2) = true := rfl

/-- The `(a,b)` coordinates of a dual number as a function on `Bool`
(`false ↦ a`, `true ↦ b`). -/
def dualFstSnd {K : Type*} [Field K] (x : DualNumber K) (b : Bool) : K :=
  if b then TrivSqZeroExt.snd x else TrivSqZeroExt.fst x

/-- Constructor for dual numbers from their two coordinates. -/
def mkDual {K : Type*} (a b : K) : DualNumber K := (a, b)

@[simp] lemma fst_mkDual {K : Type*} (a b : K) :
    TrivSqZeroExt.fst (mkDual a b) = a := rfl

@[simp] lemma snd_mkDual {K : Type*} (a b : K) :
    TrivSqZeroExt.snd (mkDual a b) = b := rfl

@[simp] lemma mkDual_fst_snd {K : Type*} (x : DualNumber K) :
    mkDual (TrivSqZeroExt.fst x) (TrivSqZeroExt.snd x) = x := rfl

/-- The linear equivalence `K[ε]/(ε²) ≃ K^Bool`, `a + bε ↦ (a,b)`. -/
noncomputable def dualEquivBool (K : Type*) [Field K] :
    DualNumber K ≃ₗ[K] (Bool → K) where
  toFun x b := dualFstSnd x b
  invFun v := mkDual (v false) (v true)
  left_inv x := by
    ext <;> simp [dualFstSnd, mkDual]
  right_inv v := by
    funext b
    cases b <;> simp [dualFstSnd]
  map_add' x y := by
    funext b
    cases b <;> simp [dualFstSnd, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
  map_smul' c x := by
    funext b
    cases b <;> simp [dualFstSnd, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul]

/-- The `2 × 2` sandwich matrix `P = E₀₀` (zero-based `E₁₁`). -/
def P11 (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) (DualNumber K) :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- The genuine Munn algebra `M₂(K[ε]/(ε²))` with product `X * Y = X P Y`. -/
abbrev MunnAlg2 (K : Type*) [Field K] : Type _ :=
  MunnPaperM.MunnAlg K (DualNumber K) 2 (P11 K)

namespace MunnAlg2

/-- Underlying matrix of an element of the genuine Munn algebra. -/
abbrev mat {K : Type*} [Field K] : MunnAlg2 K → Matrix (Fin 2) (Fin 2) (DualNumber K) :=
  MunnPaperM.MunnAlg.toMat

/-- Entry `(i,j)` of an element of the genuine Munn algebra. -/
def entry {K : Type*} [Field K] (X : MunnAlg2 K) (i j : Fin 2) : DualNumber K :=
  MunnPaperM.MunnAlg.toMat X i j

@[simp]
lemma mat_mul {K : Type*} [Field K] (X Y : MunnAlg2 K) :
    MunnPaperM.MunnAlg.toMat (X * Y) =
      MunnPaperM.MunnAlg.toMat X * P11 K * MunnPaperM.MunnAlg.toMat Y := by
  rw [MunnPaperM.MunnAlg.mul_toMat]

end MunnAlg2

/-- The algebra basis index `inl(i,e) ↦ E_{i,0}ε^e`, `inr(i,e) ↦ E_{i,1}ε^e`
as a cell `(row,column,ε-exponent)`. -/
def idxToCell : Idx → Fin 2 × Fin 2 × Bool
  | Sum.inl (i, e) => (finTwoEquiv.symm i, 0, e)
  | Sum.inr (i, e) => (finTwoEquiv.symm i, 1, e)

/-- Inverse of `idxToCell`. -/
def cellToIdx (p : Fin 2 × Fin 2 × Bool) : Idx :=
  if finTwoEquiv p.2.1 then Sum.inr (finTwoEquiv p.1, p.2.2)
  else Sum.inl (finTwoEquiv p.1, p.2.2)

/-- The algebra basis index set `Idx` is equivalent to the set of matrix cells. -/
def idxCellEquiv : Idx ≃ Fin 2 × Fin 2 × Bool where
  toFun := idxToCell
  invFun := cellToIdx
  left_inv := by
    rintro (⟨i, e⟩ | ⟨i, e⟩) <;>
      simp only [idxToCell, cellToIdx, finTwoEquiv.apply_symm_apply]
    · rfl
    · rfl
  right_inv := by
    rintro ⟨i, j, e⟩
    fin_cases i <;> fin_cases j <;> cases e <;>
      simp [idxToCell, cellToIdx, finTwoEquiv]

/-- The module input basis `inl(l,f) ↦ E_{0,l}ε^f`, `inr(l,f) ↦ E_{1,l}ε^f`
as a cell `(row,column,ε-exponent)`. -/
def idxToModCell : Idx → Fin 2 × Fin 2 × Bool
  | Sum.inl (l, f) => (0, finTwoEquiv.symm l, f)
  | Sum.inr (l, f) => (1, finTwoEquiv.symm l, f)

/-- Inverse of `idxToModCell`. -/
def modCellToIdx (p : Fin 2 × Fin 2 × Bool) : Idx :=
  if finTwoEquiv p.1 then Sum.inr (finTwoEquiv p.2.1, p.2.2)
  else Sum.inl (finTwoEquiv p.2.1, p.2.2)

/-- The module basis index set `Idx` is equivalent to the set of matrix cells. -/
def idxModCellEquiv : Idx ≃ Fin 2 × Fin 2 × Bool where
  toFun := idxToModCell
  invFun := modCellToIdx
  left_inv := by
    rintro (⟨l, f⟩ | ⟨l, f⟩) <;>
      simp only [idxToModCell, modCellToIdx, finTwoEquiv.apply_symm_apply]
    · rfl
    · rfl
  right_inv := by
    rintro ⟨i, j, e⟩
    fin_cases i <;> fin_cases j <;> cases e <;>
      simp [idxToModCell, modCellToIdx, finTwoEquiv]

/-- Coordinate equivalence `MunnAlg2 K ≃ (Fin 2 × Fin 2 × Bool → K)`. -/
noncomputable def munnCoordEquiv (K : Type*) [Field K] :
    MunnAlg2 K ≃ₗ[K] (Fin 2 × Fin 2 × Bool → K) where
  toFun X p := dualFstSnd (MunnAlg2.entry X p.1 p.2.1) p.2.2
  invFun f := MunnPaperM.MunnAlg.ofMat
    (Matrix.of fun i j => mkDual (f (i, j, false)) (f (i, j, true)))
  left_inv X := by
    apply MunnPaperM.MunnAlg.toMat_injective
    ext i j
    all_goals rfl
  right_inv f := by
    funext p
    rcases p with ⟨i, j, e⟩
    cases e <;> rfl
  map_add' X Y := by
    funext p
    rcases p with ⟨i, j, e⟩
    cases e <;> simp [dualFstSnd, MunnAlg2.entry]
  map_smul' c X := by
    funext p
    rcases p with ⟨i, j, e⟩
    cases e <;> simp [dualFstSnd, MunnAlg2.entry]

@[simp] lemma munnCoordEquiv_symm_toMat (K : Type*) [Field K]
    (f : Fin 2 × Fin 2 × Bool → K) (i j : Fin 2) :
    MunnPaperM.MunnAlg.toMat ((munnCoordEquiv K).symm f) i j =
      mkDual (f (i, j, false)) (f (i, j, true)) := rfl

lemma funCongrLeft_symm_apply {K : Type*} [Field K] {m n : Type*} (e : m ≃ n)
    (u : m → K) (c : n) :
    (LinearEquiv.funCongrLeft K K e).symm u c = u (e.symm c) := by
  rw [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply]
  rfl

/-- Algebra-space equivalence `(Idx → K) ≃ₗ MunnAlg2 K` in the matrix-unit
basis `inl(i,e) = E_{i,0}ε^e`, `inr(i,e) = E_{i,1}ε^e`. -/
noncomputable def eAlg (K : Type*) [Field K] :
    (Idx → K) ≃ₗ[K] MunnAlg2 K :=
  (LinearEquiv.funCongrLeft K K idxCellEquiv).symm.trans (munnCoordEquiv K).symm

/-- Module-space equivalence `(Idx → K) ≃ₗ MunnAlg2 K` in the row-major basis
`inl(l,f) = E_{0,l}ε^f`, `inr(l,f) = E_{1,l}ε^f`. -/
noncomputable def eModIn (K : Type*) [Field K] :
    (Idx → K) ≃ₗ[K] MunnAlg2 K :=
  (LinearEquiv.funCongrLeft K K idxModCellEquiv).symm.trans (munnCoordEquiv K).symm

/-- Module-space equivalence `(Bool → K) ≃ₗ K[ε]/(ε²)`,
`false ↦ 1`, `true ↦ ε`. -/
noncomputable def eDual (K : Type*) [Field K] :
    (Bool → K) ≃ₗ[K] DualNumber K :=
  (dualEquivBool K).symm


/-! ## Transfer of the tensor invariants across changes of basis -/

section Transport

variable {K A V A' V' : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup V] [Module K V]
  [AddCommGroup A'] [Module K A'] [AddCommGroup V'] [Module K V']

/-- Compatibility of `actTensor` under linear equivalences of the algebra and
module spaces, allowing a separate linear equivalence on the output space. -/
lemma actTensor_congr_apply (act : A →ₗ[K] V →ₗ[K] V) (act' : A' →ₗ[K] V' →ₗ[K] V')
    (eA : A ≃ₗ[K] A') (eV : V ≃ₗ[K] V') (eW : V ≃ₗ[K] V')
    (h : ∀ a v, eW (act a v) = act' (eA a) (eV v)) (t : A ⊗[K] V) :
    actTensor act' (TensorProduct.congr eA eV t) = eW (actTensor act t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a v =>
      rw [TensorProduct.congr_tmul, actTensor_tmul, actTensor_tmul]
      exact (h a v).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Equality of `dim K(A,V)` under compatible linear equivalences. -/
lemma finrank_zadK_eq_of_equiv (act : A →ₗ[K] V →ₗ[K] V) (act' : A' →ₗ[K] V' →ₗ[K] V')
    (eA : A ≃ₗ[K] A') (eV : V ≃ₗ[K] V') (eW : V ≃ₗ[K] V')
    (h : ∀ a v, eW (act a v) = act' (eA a) (eV v)) :
    Module.finrank K (zadK act) = Module.finrank K (zadK act') := by
  let eT : A ⊗[K] V ≃ₗ[K] A' ⊗[K] V' := TensorProduct.congr eA eV
  have hmap : (zadK act).map eT.toLinearMap = zadK act' := by
    apply le_antisymm
    · intro s hs
      rw [Submodule.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩
      have ht' : actTensor act t = 0 := by
        simpa only [zadK, LinearMap.mem_ker] using ht
      apply LinearMap.mem_ker.mpr
      change actTensor act' (TensorProduct.congr eA eV t) = 0
      rw [actTensor_congr_apply act act' eA eV eW h t, ht', map_zero]
    · intro s hs
      refine ⟨eT.symm s, ?_, eT.apply_symm_apply s⟩
      have hs' : actTensor act' s = 0 := by
        simpa only [zadK, LinearMap.mem_ker] using hs
      apply LinearMap.mem_ker.mpr
      have hc := actTensor_congr_apply act act' eA eV eW h (eT.symm s)
      have he : TensorProduct.congr eA eV (eT.symm s) = s := by
        change eT (eT.symm s) = s
        exact eT.apply_symm_apply s
      rw [he, hs'] at hc
      exact eW.map_eq_zero_iff.mp hc.symm
  calc Module.finrank K (zadK act)
      = Module.finrank K ((zadK act).map eT.toLinearMap) :=
          (LinearEquiv.finrank_map_eq eT (zadK act)).symm
    _ = Module.finrank K (zadK act') := by rw [hmap]

/-- Equality of `dim Z(A,V)` under compatible linear equivalences. -/
lemma finrank_zadZ_eq_of_equiv (act : A →ₗ[K] V →ₗ[K] V) (act' : A' →ₗ[K] V' →ₗ[K] V')
    (eA : A ≃ₗ[K] A') (eV : V ≃ₗ[K] V') (eW : V ≃ₗ[K] V')
    (h : ∀ a v, eW (act a v) = act' (eA a) (eV v)) :
    Module.finrank K (zadZ act) = Module.finrank K (zadZ act') := by
  let eT : A ⊗[K] V ≃ₗ[K] A' ⊗[K] V' := TensorProduct.congr eA eV
  have hmap : (zadZ act).map eT.toLinearMap = zadZ act' := by
    apply le_antisymm
    · rw [zadZ, Submodule.map_span, Submodule.span_le]
      rintro s ⟨t, ht, rfl⟩
      rcases ht with ⟨a, v, hav, rfl⟩
      change (TensorProduct.congr eA eV) (a ⊗ₜ[K] v) ∈ zadZ act'
      have hz : act' (eA a) (eV v) = 0 := by rw [← h a v, hav, map_zero]
      have hmem : eA a ⊗ₜ[K] eV v ∈ zadZ act' := tmul_mem_zadZ act' hz
      simpa only [TensorProduct.congr_tmul] using hmem
    · rw [zadZ, Submodule.span_le]
      rintro s ⟨a', v', hav, rfl⟩
      refine ⟨eA.symm a' ⊗ₜ[K] eV.symm v', ?_, ?_⟩
      · apply tmul_mem_zadZ
        have hh := h (eA.symm a') (eV.symm v')
        rw [eA.apply_symm_apply, eV.apply_symm_apply, hav] at hh
        exact eW.map_eq_zero_iff.mp hh
      · change TensorProduct.congr eA eV (eA.symm a' ⊗ₜ[K] eV.symm v') =
          a' ⊗ₜ[K] v'
        rw [TensorProduct.congr_tmul, eA.apply_symm_apply, eV.apply_symm_apply]
  calc Module.finrank K (zadZ act)
      = Module.finrank K ((zadZ act).map eT.toLinearMap) :=
          (LinearEquiv.finrank_map_eq eT (zadZ act)).symm
    _ = Module.finrank K (zadZ act') := by rw [hmap]

/-- Equality of the defect under compatible linear equivalences. -/
lemma zadDefect_eq_of_equiv [FiniteDimensional K A] [FiniteDimensional K V]
    [FiniteDimensional K A'] [FiniteDimensional K V']
    (act : A →ₗ[K] V →ₗ[K] V) (act' : A' →ₗ[K] V' →ₗ[K] V')
    (eA : A ≃ₗ[K] A') (eV : V ≃ₗ[K] V') (eW : V ≃ₗ[K] V')
    (h : ∀ a v, eW (act a v) = act' (eA a) (eV v)) :
    zadDefect act = zadDefect act' := by
  unfold zadDefect
  rw [finrank_zadK_eq_of_equiv act act' eA eV eW h,
    finrank_zadZ_eq_of_equiv act act' eA eV eW h]

/-- Preservation of the zero action determined property under compatible linear
equivalences. -/
lemma isZAD_iff_of_equiv [FiniteDimensional K A] [FiniteDimensional K V]
    [FiniteDimensional K A'] [FiniteDimensional K V']
    (act : A →ₗ[K] V →ₗ[K] V) (act' : A' →ₗ[K] V' →ₗ[K] V')
    (eA : A ≃ₗ[K] A') (eV : V ≃ₗ[K] V') (eW : V ≃ₗ[K] V')
    (h : ∀ a v, eW (act a v) = act' (eA a) (eV v)) :
    IsZAD act ↔ IsZAD act' := by
  rw [← zadDefect_eq_zero_iff act, ← zadDefect_eq_zero_iff act',
    zadDefect_eq_of_equiv act act' eA eV eW h]

end Transport


/-! ## Genuine actions of the Munn algebra -/

/-- The `(0,0)` entry map `X ↦ X₀₀` as a linear map. -/
noncomputable def entry00Lin (K : Type*) [Field K] :
    MunnAlg2 K →ₗ[K] DualNumber K where
  toFun X := MunnPaperM.MunnAlg.toMat X 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The `(0,0)` entry of an element of the Munn algebra. -/
def entry00 {K : Type*} [Field K] (X : MunnAlg2 K) : DualNumber K :=
  MunnPaperM.MunnAlg.toMat X 0 0

@[simp] lemma entry00Lin_apply {K : Type*} [Field K] (X : MunnAlg2 K) :
    entry00Lin K X = entry00 X := rfl

/-- Entry formula for the Munn product: `(X * Y)_{ij} = X_{i0} Y_{0j}`. -/
lemma entry_mul {K : Type*} [Field K] (X Y : MunnAlg2 K) (i j : Fin 2) :
    MunnPaperM.MunnAlg.toMat (X * Y) i j =
      MunnPaperM.MunnAlg.toMat X i 0 * MunnPaperM.MunnAlg.toMat Y 0 j := by
  rw [MunnPaperM.MunnAlg.mul_toMat, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : (MunnPaperM.MunnAlg.toMat X * P11 K) i 0 =
      MunnPaperM.MunnAlg.toMat X i 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [P11]
  have h1 : (MunnPaperM.MunnAlg.toMat X * P11 K) i 1 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [P11]
  rw [h0, h1, zero_mul, add_zero]

/-- The multiplication-entry formula for the quotient action: the `(0,0)`
entry is multiplicative. -/
lemma entry00_mul {K : Type*} [Field K] (X Y : MunnAlg2 K) :
    entry00 (X * Y) = entry00 X * entry00 Y := by
  rw [entry00, entry_mul, entry00, entry00]

/-- The genuine left regular action `X, Y ↦ X * Y` as a `K`-bilinear map. -/
noncomputable def regAct (K : Type*) [Field K] :
    MunnAlg2 K →ₗ[K] MunnAlg2 K →ₗ[K] MunnAlg2 K :=
  LinearMap.mk₂ K (fun X Y => X * Y)
    (by intro X₁ X₂ Y; exact add_mul X₁ X₂ Y)
    (by intro c X Y; exact smul_mul_assoc c X Y)
    (by intro X Y₁ Y₂; exact mul_add X Y₁ Y₂)
    (by intro c X Y; exact mul_smul_comm c X Y)

@[simp] lemma regAct_apply {K : Type*} [Field K] (X Y : MunnAlg2 K) :
    regAct K X Y = X * Y := by
  rw [regAct, LinearMap.mk₂_apply]

/-- Associativity law for the genuine left regular action. -/
lemma regAct_mul {K : Type*} [Field K] (X Y Z : MunnAlg2 K) :
    regAct K (X * Y) Z = regAct K X (regAct K Y Z) := by
  simp only [regAct_apply]
  exact mul_assoc X Y Z

/-- The genuine two-dimensional quotient action `(X,b) ↦ X₀₀ * b` of
`MunnAlg2 K` on `K[ε]/(ε²)`. -/
noncomputable def quotAct (K : Type*) [Field K] :
    MunnAlg2 K →ₗ[K] DualNumber K →ₗ[K] DualNumber K :=
  LinearMap.mk₂ K (fun X b => entry00 X * b)
    (by intro X₁ X₂ b; simp only [entry00]; exact add_mul _ _ _)
    (by intro c X b; simp only [entry00]; exact smul_mul_assoc c _ b)
    (by intro X b₁ b₂; simp only [entry00]; exact mul_add _ _ _)
    (by intro c X b; simp only [entry00]; exact mul_smul_comm c _ b)

@[simp] lemma quotAct_apply {K : Type*} [Field K] (X : MunnAlg2 K) (b : DualNumber K) :
    quotAct K X b = entry00 X * b := by
  rw [quotAct, LinearMap.mk₂_apply]

/-- Associativity law for the genuine quotient action. -/
lemma quotAct_mul {K : Type*} [Field K] (X Y : MunnAlg2 K) (b : DualNumber K) :
    quotAct K (X * Y) b = quotAct K X (quotAct K Y b) := by
  simp only [quotAct_apply, entry00_mul, mul_assoc]

/-! ## Coordinate formulas for the equivalences -/

@[simp] lemma idxCellEquiv_symm_pair (i j : Fin 2) (e : Bool) :
    idxCellEquiv.symm (i, j, e) = outIdx (finTwoEquiv i) (finTwoEquiv j) e := by
  fin_cases i <;> fin_cases j <;> cases e <;>
    simp [idxCellEquiv, cellToIdx, outIdx]

@[simp] lemma idxModCellEquiv_symm_pair (i j : Fin 2) (e : Bool) :
    idxModCellEquiv.symm (i, j, e) = outIdx (finTwoEquiv j) (finTwoEquiv i) e := by
  fin_cases i <;> fin_cases j <;> cases e <;>
    simp [idxModCellEquiv, modCellToIdx, outIdx]

/-- Matrix entries of `eAlg`. -/
lemma eAlg_toMat_apply (K : Type*) [Field K] (u : Idx → K) (i j : Fin 2) :
    MunnPaperM.MunnAlg.toMat (eAlg K u) i j =
      mkDual (u (outIdx (finTwoEquiv i) (finTwoEquiv j) false))
        (u (outIdx (finTwoEquiv i) (finTwoEquiv j) true)) := by
  change MunnPaperM.MunnAlg.toMat
    ((munnCoordEquiv K).symm ((LinearEquiv.funCongrLeft K K idxCellEquiv).symm u)) i j = _
  rw [munnCoordEquiv_symm_toMat]
  simp only [funCongrLeft_symm_apply, idxCellEquiv_symm_pair]

/-- Matrix entries of `eModIn`. -/
lemma eModIn_toMat_apply (K : Type*) [Field K] (v : Idx → K) (i j : Fin 2) :
    MunnPaperM.MunnAlg.toMat (eModIn K v) i j =
      mkDual (v (outIdx (finTwoEquiv j) (finTwoEquiv i) false))
        (v (outIdx (finTwoEquiv j) (finTwoEquiv i) true)) := by
  change MunnPaperM.MunnAlg.toMat
    ((munnCoordEquiv K).symm ((LinearEquiv.funCongrLeft K K idxModCellEquiv).symm v)) i j = _
  rw [munnCoordEquiv_symm_toMat]
  simp only [funCongrLeft_symm_apply, idxModCellEquiv_symm_pair]

@[simp] lemma eDual_apply (K : Type*) [Field K] (v : Bool → K) :
    eDual K v = mkDual (v false) (v true) := rfl

/-- Compatibility of the regular action under the chosen linear equivalences. -/
lemma reg_compat (K : Type*) [Field K] (a v : Idx → K) :
    eAlg K ((Mreg K).actVec a v) = regAct K (eAlg K a) (eModIn K v) := by
  apply MunnPaperM.MunnAlg.toMat_injective
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · simp only [fst_mkDual, eAlg_toMat_apply, eModIn_toMat_apply,
      regAct_apply, entry_mul, TrivSqZeroExt.fst_mul]
    rw [actVec_reg_out]
    simp only [finTwoEquiv_zero, outIdx]
  · simp only [snd_mkDual, eAlg_toMat_apply, eModIn_toMat_apply,
      regAct_apply, entry_mul, DualNumber.snd_mul, fst_mkDual]
    rw [actVec_reg_out]
    simp only [finTwoEquiv_zero, outIdx]

/-- Compatibility of the quotient action under the chosen linear equivalences. -/
lemma quot_compat (K : Type*) [Field K] (a : Idx → K) (v : Bool → K) :
    eDual K ((Mquot K).actVec a v) = quotAct K (eAlg K a) (eDual K v) := by
  apply TrivSqZeroExt.ext
  · simp only [fst_mkDual, eDual_apply, quotAct_apply, entry00,
      eAlg_toMat_apply, finTwoEquiv_zero, outIdx,
      actVec_quot_false, TrivSqZeroExt.fst_mul]
  · simp only [snd_mkDual, eDual_apply, quotAct_apply, entry00,
      eAlg_toMat_apply, finTwoEquiv_zero, outIdx,
      actVec_quot_true, DualNumber.snd_mul, fst_mkDual]



/-! ## Finite-dimensionality and exact invariants of the genuine modules -/

noncomputable instance finiteDimensionalDualNumber (K : Type*) [Field K] :
    FiniteDimensional K (DualNumber K) :=
  LinearEquiv.finiteDimensional (dualEquivBool K).symm

noncomputable instance finiteDimensionalMunnAlg2 (K : Type*) [Field K] :
    FiniteDimensional K (MunnAlg2 K) :=
  LinearEquiv.finiteDimensional (munnCoordEquiv K).symm

/-- Compatibility of the regular coordinate table `Mreg` with the genuine
regular action, stated for `actBilin`. -/
lemma reg_compat_bilin (K : Type*) [Field K] (a v : Idx → K) :
    eAlg K ((Mreg K).actBilin a v) = regAct K (eAlg K a) (eModIn K v) := by
  change eAlg K ((Mreg K).actVec a v) = regAct K (eAlg K a) (eModIn K v)
  exact reg_compat K a v

/-- Compatibility of the quotient coordinate table `Mquot` with the genuine
quotient action, stated for `actBilin`. -/
lemma quot_compat_bilin (K : Type*) [Field K] (a : Idx → K) (v : Bool → K) :
    eDual K ((Mquot K).actBilin a v) = quotAct K (eAlg K a) (eDual K v) := by
  change eDual K ((Mquot K).actVec a v) = quotAct K (eAlg K a) (eDual K v)
  exact quot_compat K a v

/-- The genuine regular module of `M₂(K[ε]/ε²)` has `dim K(A,A) = 56`. -/
theorem munn_genuine_regular_finrank_K (K : Type*) [Field K] :
    Module.finrank K ↥(zadK (regAct K)) = 56 := by
  have h := finrank_zadK_eq_of_equiv (Mreg K).actBilin (regAct K)
    (eAlg K) (eModIn K) (eAlg K) (reg_compat_bilin K)
  rw [← h]
  exact ZadMunn.munn_regular_finrank_K (K := K)

/-- The genuine regular module of `M₂(K[ε]/ε²)` has `dim Z(A,A) = 52`. -/
theorem munn_genuine_regular_finrank_Z (K : Type*) [Field K] :
    Module.finrank K ↥(zadZ (regAct K)) = 52 := by
  have h := finrank_zadZ_eq_of_equiv (Mreg K).actBilin (regAct K)
    (eAlg K) (eModIn K) (eAlg K) (reg_compat_bilin K)
  rw [← h]
  exact ZadMunn.munn_regular_finrank_Z (K := K)

/-- The genuine regular module of `M₂(K[ε]/ε²)` has defect `4`. -/
theorem munn_genuine_regular_defect (K : Type*) [Field K] :
    zadDefect (regAct K) = 4 := by
  have h := zadDefect_eq_of_equiv (Mreg K).actBilin (regAct K)
    (eAlg K) (eModIn K) (eAlg K) (reg_compat_bilin K)
  rw [← h]
  exact ZadMunn.munn_regular_defect (K := K)

/-- The genuine regular module of `M₂(K[ε]/ε²)` is not zero action determined. -/
theorem munn_genuine_regular_not_zad (K : Type*) [Field K] :
    ¬ IsZAD (regAct K) := by
  intro h
  have h' : IsZAD (Mreg K).actBilin :=
    (isZAD_iff_of_equiv (Mreg K).actBilin (regAct K)
      (eAlg K) (eModIn K) (eAlg K) (reg_compat_bilin K)).mpr h
  exact ZadMunn.munn_regular_not_zad (K := K) h'

/-- The genuine two-dimensional module `K[ε]/ε²` has `dim K = 14`. -/
theorem munn_genuine_quotient_finrank_K (K : Type*) [Field K] :
    Module.finrank K ↥(zadK (quotAct K)) = 14 := by
  have h := finrank_zadK_eq_of_equiv (Mquot K).actBilin (quotAct K)
    (eAlg K) (eDual K) (eDual K) (quot_compat_bilin K)
  rw [← h]
  exact ZadMunn.munn_quotient_finrank_K (K := K)

/-- The genuine two-dimensional module `K[ε]/ε²` has `dim Z = 13`. -/
theorem munn_genuine_quotient_finrank_Z (K : Type*) [Field K] :
    Module.finrank K ↥(zadZ (quotAct K)) = 13 := by
  have h := finrank_zadZ_eq_of_equiv (Mquot K).actBilin (quotAct K)
    (eAlg K) (eDual K) (eDual K) (quot_compat_bilin K)
  rw [← h]
  exact ZadMunn.munn_quotient_finrank_Z (K := K)

/-- The genuine two-dimensional module `K[ε]/ε²` has defect `1`. -/
theorem munn_genuine_quotient_defect (K : Type*) [Field K] :
    zadDefect (quotAct K) = 1 := by
  have h := zadDefect_eq_of_equiv (Mquot K).actBilin (quotAct K)
    (eAlg K) (eDual K) (eDual K) (quot_compat_bilin K)
  rw [← h]
  exact ZadMunn.munn_quotient_defect (K := K)

/-- The genuine two-dimensional module `K[ε]/ε²` is not zero action determined. -/
theorem munn_genuine_quotient_not_zad (K : Type*) [Field K] :
    ¬ IsZAD (quotAct K) := by
  intro h
  have h' : IsZAD (Mquot K).actBilin :=
    (isZAD_iff_of_equiv (Mquot K).actBilin (quotAct K)
      (eAlg K) (eDual K) (eDual K) (quot_compat_bilin K)).mpr h
  exact ZadMunn.munn_quotient_not_zad (K := K) h'

/-- `cor:munn-example` with the genuine algebra `M₂(K[ε]/ε²)` and its genuine
regular module and two-dimensional module: the module laws hold, the
two-dimensional module fails (dimension `2`, defect `1`), and the regular
module has `(dim K, dim Z, defect) = (56, 52, 4)`. -/
theorem munn_genuine_example (K : Type*) [Field K] :
    Module.finrank K (DualNumber K) = 2 ∧
    ¬ IsZAD (quotAct K) ∧
    Module.finrank K ↥(zadK (regAct K)) = 56 ∧
    Module.finrank K ↥(zadZ (regAct K)) = 52 ∧
    zadDefect (regAct K) = 4 ∧
    (∀ X Y Z : MunnAlg2 K, (X * Y) * Z = X * (Y * Z)) ∧
    (∀ X Y Z : MunnAlg2 K, regAct K (X * Y) Z = regAct K X (regAct K Y Z)) ∧
    (∀ (X Y : MunnAlg2 K) (b : DualNumber K),
      quotAct K (X * Y) b = quotAct K X (quotAct K Y b)) :=
  ⟨PaperMinimalNonunital.dual_finrank_two K, munn_genuine_quotient_not_zad K,
    munn_genuine_regular_finrank_K K, munn_genuine_regular_finrank_Z K,
    munn_genuine_regular_defect K, fun _ _ _ => mul_assoc _ _ _,
    fun X Y Z => regAct_mul X Y Z, fun X Y b => quotAct_mul X Y b⟩

end ZadMunnGenuine
end Zpd

namespace Zpd
namespace PaperZadModules

/-- Paper wrapper: the genuine Munn algebra `M₂(F[ε]/ε²)` with product
`X E₁₁ Y`, its genuine regular module, and the genuine two-dimensional module
`F[ε]/ε²` (paper `cor:munn-example`). -/
theorem paper_cor_munn_example_genuine {K : Type*} [Field K] :
    Module.finrank K (DualNumber K) = 2 ∧
    ¬ Zad.IsZAD (ZadMunnGenuine.quotAct K) ∧
    Module.finrank K ↥(Zad.zadK (ZadMunnGenuine.regAct K)) = 56 ∧
    Module.finrank K ↥(Zad.zadZ (ZadMunnGenuine.regAct K)) = 52 ∧
    Zad.zadDefect (ZadMunnGenuine.regAct K) = 4 := by
  refine ⟨ZadMunnGenuine.munn_genuine_example K |>.1, ?_, ?_, ?_, ?_⟩
  · exact (ZadMunnGenuine.munn_genuine_example K).2.1
  · exact (ZadMunnGenuine.munn_genuine_example K).2.2.1
  · exact (ZadMunnGenuine.munn_genuine_example K).2.2.2.1
  · exact (ZadMunnGenuine.munn_genuine_example K).2.2.2.2.1

/-- Paper wrapper: the regular module of the genuine Munn algebra has defect
`4`. -/
theorem paper_cor_munn_example_genuine_regular_defect {K : Type*} [Field K] :
    Zad.zadDefect (ZadMunnGenuine.regAct K) = 4 :=
  ZadMunnGenuine.munn_genuine_regular_defect K

/-- Paper wrapper: the two-dimensional module of the genuine Munn algebra is
not zero action determined. -/
theorem paper_cor_munn_example_genuine_quotient_not_zad {K : Type*} [Field K] :
    ¬ Zad.IsZAD (ZadMunnGenuine.quotAct K) :=
  ZadMunnGenuine.munn_genuine_quotient_not_zad K

end PaperZadModules
end Zpd
