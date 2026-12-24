import Research.Zpd.MultilinearNullstellensatzM2Deg4

/-!
# Verified computation and rank-criterion tooling for low-degree `f`-zpd forms on `M₂(F)`

This module implements the proof-engineering layer for formalizing
`papers/zpd-fzpd-m2.tex`:

* the functional reformulation `U_f`, `ann_f`, `r_f` of the paper's rank criterion
  (`lem:rank-criterion`) and its finite-dimensional/tensor form with `E_f`;
* certificate lemmas: a positive certificate is an explicit list of zeros together
  with an invertible pairing matrix against multilinear functionals, and a negative
  certificate is an explicit zero-preserving functional outside `U_f`;
* executable finite-field evaluation (`zerosFinset`, `zerosP3`, `zerosP4`);
* coefficient-vector encodings for the paper's degree-three forms `α(t)`,
  `α(a,b)` and the trace-zero plane `T`.
-/

open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

namespace Zpd.FZPDM2

/-! ## Basic objects -/

abbrev M2 (F : Type*) [Field F] := Matrix (Fin 2) (Fin 2) F

/-- The space of `m`-linear functionals on `M₂(F)`. -/
abbrev FuncSpace (F : Type*) [Field F] (m : ℕ) :=
  MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) F

/-- The space of `m`-linear self-maps of `M₂(F)` (multilinear polynomials). -/
abbrev PolySpace (F : Type*) [Field F] (m : ℕ) :=
  MultilinearMap (RingHom.id F) (fun _ : Fin m => M2 F) (M2 F)

variable {F : Type*} [Field F]

/-- The linear map `τ ↦ τ ∘ f` from the dual of `M₂(F)` to `m`-linear functionals. -/
def compMap {m : ℕ} (f : PolySpace F m) :
    (M2 F →ₗ[F] F) →ₗ[F] FuncSpace F m where
  toFun τ := τ.compMultilinearMap f
  map_add' τ σ := by
    ext x
    simp
  map_smul' c τ := by
    ext x
    simp

@[simp] lemma compMap_apply {m : ℕ} (f : PolySpace F m) (τ : M2 F →ₗ[F] F) :
    compMap f τ = τ.compMultilinearMap f := rfl

@[simp] lemma compMap_apply_apply {m : ℕ} (f : PolySpace F m) (τ : M2 F →ₗ[F] F)
    (x : Fin m → M2 F) : compMap f τ x = τ (f x) := by
  rw [compMap_apply, LinearMap.compMultilinearMap_apply]

/-- `U_f = {τ ∘ f : τ ∈ A*}`, a subspace of the space of `m`-linear functionals. -/
def UF {m : ℕ} (f : PolySpace F m) : Submodule F (FuncSpace F m) :=
  LinearMap.range (compMap f)

@[simp] lemma mem_UF {m : ℕ} {f : PolySpace F m} {φ : FuncSpace F m} :
    φ ∈ UF f ↔ ∃ τ : M2 F →ₗ[F] F, τ.compMultilinearMap f = φ := by
  rw [UF, LinearMap.mem_range]
  rfl

/-- The subspace of `m`-linear functionals vanishing on every zero of `f`. -/
def ann {m : ℕ} (f : PolySpace F m) : Submodule F (FuncSpace F m) where
  carrier := {φ | ∀ x : Fin m → M2 F, f x = 0 → φ x = 0}
  zero_mem' := by
    intro x _
    simp
  add_mem' := by
    intro φ ψ hφ hψ x hx
    simp [hφ x hx, hψ x hx]
  smul_mem' := by
    intro c φ hφ x hx
    simp [hφ x hx]

lemma mem_ann {m : ℕ} {f : PolySpace F m} {φ : FuncSpace F m} :
    φ ∈ ann f ↔ ∀ x : Fin m → M2 F, f x = 0 → φ x = 0 := Iff.rfl

/-- `r_f = dim_F U_f`. -/
noncomputable def rf {m : ℕ} (f : PolySpace F m) : ℕ :=
  Module.finrank F (UF f)

/-! ## The rank criterion in functional form -/

lemma UF_le_ann {m : ℕ} (f : PolySpace F m) : UF f ≤ ann f := by
  intro φ hφ x hx
  rw [mem_UF] at hφ
  obtain ⟨τ, rfl⟩ := hφ
  rw [LinearMap.compMultilinearMap_apply, hx, map_zero]

/-- `lem:rank-criterion`, functional form: `f` is `f`-zpd iff every functional
vanishing on the zeros of `f` is of the form `τ ∘ f`. -/
theorem isFZPD_iff_ann_eq_UF {m : ℕ} (f : PolySpace F m) :
    Zpd.IsFZPD m f ↔ ann f = UF f := by
  constructor
  · intro h
    refine le_antisymm ?_ (UF_le_ann f)
    intro φ hφ
    obtain ⟨τ, hτ⟩ := h φ (fun x hx => hφ x hx)
    rw [mem_UF]
    refine ⟨τ, ?_⟩
    apply MultilinearMap.ext
    intro x
    rw [LinearMap.compMultilinearMap_apply]
    exact (hτ x).symm
  · intro h φ hφ
    have hmem : φ ∈ UF f := by
      rw [← h]
      exact hφ
    rw [mem_UF] at hmem
    obtain ⟨τ, rfl⟩ := hmem
    exact ⟨τ, fun x => rfl⟩

lemma isFZPD_iff_finrank_ann_eq_rf {m : ℕ} (f : PolySpace F m) :
    Zpd.IsFZPD m f ↔ Module.finrank F (ann f) = rf f := by
  rw [isFZPD_iff_ann_eq_UF f]
  constructor
  · intro h
    rw [h]
    simp [rf]
  · intro h
    exact (Submodule.eq_of_le_of_finrank_eq (UF_le_ann f) h.symm).symm

/-! ## Dimension formulas -/

lemma finrank_M2 : Module.finrank F (M2 F) = 4 := by
  simp [M2, Module.finrank_matrix]

lemma finrank_FuncSpace (m : ℕ) : Module.finrank F (FuncSpace F m) = 4 ^ m := by
  let bM : Module.Basis (Fin 4) F (M2 F) :=
    Module.finBasisOfFinrankEq F (M2 F) (by simpa using finrank_M2 (F := F))
  let bF : Module.Basis (Fin 1) F F := Module.finBasisOfFinrankEq F F (by simp)
  let b := Basis.multilinearMap (fun _ : Fin m => bM) bF
  rw [Module.finrank_eq_card_basis b]
  simp [Fintype.card_prod, Fintype.card_fin]

lemma rf_le_four {m : ℕ} (f : PolySpace F m) : rf f ≤ 4 := by
  calc rf f = Module.finrank F (LinearMap.range (compMap f)) := rfl
    _ ≤ Module.finrank F (M2 F →ₗ[F] F) := LinearMap.finrank_range_le (compMap f)
    _ = Module.finrank F (Module.Dual F (M2 F)) := rfl
    _ = Module.finrank F (M2 F) := Subspace.dual_finrank_eq
    _ = 4 := finrank_M2

/-- The image span `span_F (range f)` of `f`. -/
def imSpan {m : ℕ} (f : PolySpace F m) : Submodule F (M2 F) :=
  Submodule.span F (Set.range f)

lemma ker_compMap {m : ℕ} (f : PolySpace F m) :
    LinearMap.ker (compMap f) = (imSpan f).dualAnnihilator := by
  ext τ
  rw [LinearMap.mem_ker, Submodule.mem_dualAnnihilator]
  constructor
  · intro h w hw
    have hτ : ∀ x : Fin m → M2 F, τ (f x) = 0 := by
      intro x
      have hx := DFunLike.congr_fun h x
      rw [compMap_apply_apply] at hx
      simpa using hx
    have hle : imSpan f ≤ LinearMap.ker τ := by
      rw [imSpan, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      exact hτ x
    exact hle hw
  · intro h
    apply MultilinearMap.ext
    intro x
    have hx := h (f x) (Submodule.subset_span ⟨x, rfl⟩)
    rw [compMap_apply_apply]
    exact hx

/-- The paper's formula `r_f = dim_F span_F im f`. -/
theorem rf_eq_finrank_span_range {m : ℕ} (f : PolySpace F m) :
    rf f = Module.finrank F (imSpan f) := by
  have h := LinearMap.finrank_range_add_finrank_ker (compMap f)
  rw [ker_compMap] at h
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (imSpan f)
  have hd : Module.finrank F (M2 F →ₗ[F] F) = Module.finrank F (M2 F) :=
    Subspace.dual_finrank_eq
  have hL : Module.finrank F (imSpan f) +
      Module.finrank F ((imSpan f).dualAnnihilator) = Module.finrank F (M2 F) := h2
  have hR : Module.finrank F (LinearMap.range (compMap f)) +
      Module.finrank F ((imSpan f).dualAnnihilator) = Module.finrank F (M2 F) := by
    rw [h, hd]
  have himg : Module.finrank F (imSpan f) =
      Module.finrank F (LinearMap.range (compMap f)) :=
    Nat.add_right_cancel (hL.trans hR.symm)
  rw [rf]
  exact himg.symm

/-! ## Certificate lemmas

The evaluation map at a finite family of points `z : Fin N → A^m`. -/

def evalAt {m N : ℕ} (z : Fin N → (Fin m → M2 F)) :
    FuncSpace F m →ₗ[F] (Fin N → F) where
  toFun φ i := φ (z i)
  map_add' φ ψ := by
    ext i
    simp
  map_smul' c φ := by
    ext i
    simp

/-- If `N` points and `N` multilinear functionals have an invertible pairing
matrix, then the evaluation map at the points has kernel of dimension
`dim FuncSpace - N`. -/
lemma finrank_ker_evalAt_add {m N : ℕ}
    (z : Fin N → (Fin m → M2 F)) (Φ : Fin N → FuncSpace F m)
    (hdet : Matrix.det (Matrix.of fun i j : Fin N => Φ j (z i)) ≠ 0) :
    Module.finrank F (LinearMap.ker (evalAt (F := F) (m := m) z)) + N =
      Module.finrank F (FuncSpace F m) := by
  classical
  let s : (Fin N → F) →ₗ[F] FuncSpace F m :=
    { toFun := fun c => ∑ j : Fin N, c j • Φ j
      map_add' := by
        intro c d
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        simp [Finset.smul_sum, smul_smul] }
  let T : (Fin N → F) →ₗ[F] (Fin N → F) :=
    (evalAt (F := F) (m := m) z).comp s
  let M : Matrix (Fin N) (Fin N) F := Matrix.of fun i j : Fin N => Φ j (z i)
  have hT : ∀ c : Fin N → F, T c = M.mulVec c := by
    intro c
    ext i
    simp [T, s, evalAt, M, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hinj : Function.Injective T := by
    intro c d hcd
    have hzero : M.mulVec (c - d) = 0 := by
      rw [← hT, map_sub, hcd, sub_self]
    have hsub : c - d = 0 := by
      by_contra hne
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c - d, hne, hzero⟩)
    exact sub_eq_zero.mp hsub
  have hrangeT : Module.finrank F (LinearMap.range T) = N := by
    rw [LinearMap.finrank_range_of_inj hinj]
    simp [Module.finrank_fintype_fun_eq_card]
  have hle : LinearMap.range T ≤ LinearMap.range (evalAt (F := F) (m := m) z) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨s c, rfl⟩
  have hrange_le : Module.finrank F (LinearMap.range (evalAt (F := F) (m := m) z)) ≤ N := by
    calc Module.finrank F (LinearMap.range (evalAt (F := F) (m := m) z))
        ≤ Module.finrank F (Fin N → F) := Submodule.finrank_le _
      _ = N := by simp [Module.finrank_fintype_fun_eq_card]
  have hrange_ge : N ≤ Module.finrank F (LinearMap.range (evalAt (F := F) (m := m) z)) := by
    calc N = Module.finrank F (LinearMap.range T) := hrangeT.symm
      _ ≤ Module.finrank F (LinearMap.range (evalAt (F := F) (m := m) z)) :=
        Submodule.finrank_mono hle
  have hrange_eq : Module.finrank F (LinearMap.range (evalAt (F := F) (m := m) z)) = N :=
    le_antisymm hrange_le hrange_ge
  have hrn := LinearMap.finrank_range_add_finrank_ker (evalAt (F := F) (m := m) z)
  rw [hrange_eq] at hrn
  omega

/-- Positive certificate: if `N = 4^m - r_f` zeros of `f` together with `N`
multilinear functionals have invertible pairing matrix, then `f` is `f`-zpd. -/
theorem isFZPD_of_positive_certificate {m : ℕ} (f : PolySpace F m)
    {N : ℕ} (z : Fin N → (Fin m → M2 F)) (hz : ∀ i, f (z i) = 0)
    (Φ : Fin N → FuncSpace F m)
    (hdet : Matrix.det (Matrix.of fun i j : Fin N => Φ j (z i)) ≠ 0)
    (hN : rf f + N = 4 ^ m) :
    Zpd.IsFZPD m f := by
  classical
  have hker := finrank_ker_evalAt_add (F := F) (m := m) z Φ hdet
  have hdimV : Module.finrank F (FuncSpace F m) = 4 ^ m := finrank_FuncSpace m
  have hkerN : Module.finrank F (LinearMap.ker (evalAt (F := F) (m := m) z)) = rf f := by
    omega
  have hle1 : UF f ≤ ann f := UF_le_ann f
  have hle2 : ann f ≤ LinearMap.ker (evalAt (F := F) (m := m) z) := by
    intro φ hφ
    ext i
    exact hφ (z i) (hz i)
  have hannfin : Module.finrank F (ann f) = rf f := by
    apply le_antisymm
    · calc Module.finrank F (ann f)
          ≤ Module.finrank F (LinearMap.ker (evalAt (F := F) (m := m) z)) :=
            Submodule.finrank_mono hle2
        _ = rf f := hkerN
    · calc rf f = Module.finrank F (UF f) := rfl
        _ ≤ Module.finrank F (ann f) := Submodule.finrank_mono hle1
  exact (isFZPD_iff_ann_eq_UF f).mpr
    (Submodule.eq_of_le_of_finrank_eq hle1 (by rw [hannfin]; simp [rf])).symm

/-- Negative certificate: an explicit zero-preserving functional outside `U_f`
proves that `f` is not `f`-zpd. -/
theorem not_isFZPD_of_witness {m : ℕ} (f : PolySpace F m) (φ : FuncSpace F m)
    (hzero : ∀ x : Fin m → M2 F, f x = 0 → φ x = 0)
    (hnotUF : φ ∉ UF f) : ¬ Zpd.IsFZPD m f := by
  intro h
  exact hnotUF ((isFZPD_iff_ann_eq_UF f).mp h ▸ hzero)

/-! ## The tensor space `E_f` and the full rank criterion -/

/-- The `m`-fold tensor power of `M₂(F)`. -/
abbrev TensorSpace (F : Type*) [Field F] (m : ℕ) :=
  PiTensorProduct F (fun _ : Fin m => M2 F)

/-- `E_f = span {a₁ ⊗ ⋯ ⊗ a_m : f(a₁,...,a_m) = 0}`. -/
def Ef {m : ℕ} (f : PolySpace F m) : Submodule F (TensorSpace F m) :=
  Submodule.span F
    {t | ∃ x : Fin m → M2 F, f x = 0 ∧ PiTensorProduct.tprod F x = t}

noncomputable def dualEquiv (m : ℕ) :
    FuncSpace F m ≃ₗ[F] (TensorSpace F m →ₗ[F] F) :=
  PiTensorProduct.lift (R := F) (S := F) (σ := RingHom.id F) (E := F)

lemma dualEquiv_apply {m : ℕ} (φ : FuncSpace F m) :
    dualEquiv m φ = (PiTensorProduct.lift φ : TensorSpace F m →ₗ[F] F) := rfl

lemma dualEquiv_tprod {m : ℕ} (φ : FuncSpace F m) (x : Fin m → M2 F) :
    dualEquiv m φ (PiTensorProduct.tprod F x) = φ x := by
  simp [dualEquiv]

lemma dualEquiv_ann_mem {m : ℕ} (f : PolySpace F m) (φ : FuncSpace F m) :
    dualEquiv m φ ∈ (Ef f).dualAnnihilator ↔ φ ∈ ann f := by
  constructor
  · intro h x hx
    have hmem : PiTensorProduct.tprod F x ∈ Ef f := by
      apply Submodule.subset_span
      exact ⟨x, hx, rfl⟩
    have := (Submodule.mem_dualAnnihilator _).mp h _ hmem
    simpa [dualEquiv_tprod] using this
  · intro hφ
    rw [Submodule.mem_dualAnnihilator]
    have hle : Ef f ≤ LinearMap.ker ((dualEquiv m φ : TensorSpace F m →ₗ[F] F)) := by
      rw [Ef, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      simp [dualEquiv_tprod, hφ x hx]
    intro t ht
    exact hle ht

noncomputable def annEquivDualAnn {m : ℕ} (f : PolySpace F m) :
    ↥(ann f) ≃ₗ[F] ↥((Ef f).dualAnnihilator) where
  toFun φ := ⟨dualEquiv m φ.1, (dualEquiv_ann_mem f φ.1).mpr φ.2⟩
  invFun ψ :=
    ⟨(dualEquiv m).symm ψ.1,
      (dualEquiv_ann_mem f ((dualEquiv m).symm ψ.1)).mp (by
        have h : dualEquiv m ((dualEquiv m).symm ψ.1) = ψ.1 :=
          (dualEquiv m).apply_symm_apply ψ.1
        rw [h]
        exact ψ.2)⟩
  map_add' φ ψ := by
    apply Subtype.ext
    simp
  map_smul' c φ := by
    apply Subtype.ext
    simp
  left_inv := by
    intro φ
    apply Subtype.ext
    exact (dualEquiv m).symm_apply_apply φ.1
  right_inv := by
    intro ψ
    apply Subtype.ext
    exact (dualEquiv m).apply_symm_apply ψ.1

lemma finrank_ann_eq_finrank_dualAnn {m : ℕ} (f : PolySpace F m) :
    Module.finrank F (ann f) = Module.finrank F ((Ef f).dualAnnihilator) :=
  (annEquivDualAnn f).finrank_eq

lemma finrank_TensorSpace (m : ℕ) : Module.finrank F (TensorSpace F m) = 4 ^ m := by
  let bM : Module.Basis (Fin 4) F (M2 F) :=
    Module.finBasisOfFinrankEq F (M2 F) (by simpa using finrank_M2 (F := F))
  let b := Basis.piTensorProduct (fun _ : Fin m => bM)
  rw [Module.finrank_eq_card_basis b]
  simp [Fintype.card_fun, Fintype.card_fin]

/-- `dim E_f + dim ann_f = 4^m`, hence `dim E_f = 4^m - r_f` is equivalent to
`ann_f = U_f`, i.e. to `f` being `f`-zpd. -/
theorem finrank_Ef_add_finrank_ann {m : ℕ} (f : PolySpace F m) :
    Module.finrank F (Ef f) + Module.finrank F (ann f) = 4 ^ m := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (Ef f)
  rw [← finrank_ann_eq_finrank_dualAnn] at h
  rw [h, finrank_TensorSpace]

/-- `lem:rank-criterion` in the paper's dimension form:
`f` is `f`-zpd iff `dim_F E_f = 4^m - r_f`. -/
theorem isFZPD_iff_finrank_Ef_add_rf {m : ℕ} (f : PolySpace F m) :
    Zpd.IsFZPD m f ↔ Module.finrank F (Ef f) + rf f = 4 ^ m := by
  rw [isFZPD_iff_finrank_ann_eq_rf]
  have h := finrank_Ef_add_finrank_ann f
  constructor
  · intro ha
    omega
  · intro hE
    omega

/-! ## Executable finite-field evaluation -/

section FiniteField

variable [Fintype F] [DecidableEq F]

/-- The finite set of zeros of a computable multilinear evaluation function. -/
def zerosFinset {m : ℕ} (g : (Fin m → M2 F) → M2 F) : Finset (Fin m → M2 F) :=
  Finset.univ.filter (fun x => g x = 0)

@[simp] lemma mem_zerosFinset {m : ℕ} (g : (Fin m → M2 F) → M2 F)
    (x : Fin m → M2 F) : x ∈ zerosFinset g ↔ g x = 0 := by
  simp [zerosFinset]

lemma zerosFinset_card {m : ℕ} (g : (Fin m → M2 F) → M2 F) :
    (zerosFinset g).card = Fintype.card {x : Fin m → M2 F // g x = 0} := by
  classical
  exact (Fintype.card_subtype (fun x : Fin m → M2 F => g x = 0)).symm

def zerosP3 (f : Zpd.P3 F) : Finset (Fin 3 → M2 F) :=
  zerosFinset (evalP3 f)

@[simp] lemma mem_zerosP3 (f : Zpd.P3 F) (x : Fin 3 → M2 F) :
    x ∈ zerosP3 f ↔ evalP3 f x = 0 := by
  simp [zerosP3]

def zerosP4 (f : Zpd.M2Deg4.P4 F) : Finset (Fin 4 → M2 F) :=
  zerosFinset (Zpd.M2Deg4.evalP4 f)

@[simp] lemma mem_zerosP4 (f : Zpd.M2Deg4.P4 F) (x : Fin 4 → M2 F) :
    x ∈ zerosP4 f ↔ Zpd.M2Deg4.evalP4 f x = 0 := by
  simp [zerosP4]

end FiniteField

/-! ## Coefficient-vector encodings in degree three -/

/-- Coefficient vector in the paper's lexicographic word order
`(123, 132, 213, 231, 312, 321)` on `S₃`. -/
def coeff3 (c0 c1 c2 c3 c4 c5 : F) (σ : Equiv.Perm (Fin 3)) : F :=
  if σ 0 = 0 then (if σ 1 = 1 then c0 else c1)
  else if σ 0 = 1 then (if σ 1 = 0 then c2 else c3)
  else (if σ 1 = 0 then c4 else c5)

/-- The characteristic-two family `α(t) = (1,t,1+t,t,1+t,1)` of the paper. -/
def alphaT (t : F) : Zpd.P3 F :=
  coeff3 1 t (1 + t) t (1 + t) 1

/-- The reparametrized family `α'(t) = (1,1+t,t,1+t,t,1)` matching the paper's
displayed expansion of `f_t` (obtained from `α(t)` by `t ↦ 1+t`). -/
def alphaTSwap (t : F) : Zpd.P3 F :=
  coeff3 1 (1 + t) t (1 + t) t 1

/-- The Lie plane `L`: coefficient vector `α(a,b) = (a,b,a+b,b,a+b,a)`. -/
def alphaLie (a b : F) : Zpd.P3 F :=
  coeff3 a b (a + b) b (a + b) a

/-- The trace-zero plane `T`: coefficient vector
`(A,B,C,D,-A-D,-B-C)`. -/
def alphaTraceZero (A B C D : F) : Zpd.P3 F :=
  coeff3 A B C D (-A - D) (-B - C)

/-- In characteristic two, `α(t)` and `α'(t)` agree after `t ↦ 1+t`. -/
lemma alphaT_swap_eq [CharP F 2] (t : F) : alphaT (1 + t) = alphaTSwap t := by
  have h11 : (1 : F) + 1 = 0 := by
    have h2 : (2 : F) = 0 := by
      simpa using (CharP.cast_eq_zero F 2)
    simpa [one_add_one_eq_two] using h2
  funext σ
  unfold alphaT alphaTSwap coeff3
  have h1 : 1 + (1 + t) = t := by
    calc 1 + (1 + t) = (1 + 1) + t := by ring
      _ = 0 + t := by rw [h11]
      _ = t := by ring
  simp only [h1]

end Zpd.FZPDM2
