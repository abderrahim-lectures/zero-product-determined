import Research.Zpd.MultilinearNullstellensatzM2Deg4

open scoped TensorProduct BigOperators
open Matrix PiTensorProduct

set_option linter.unusedSectionVars false

namespace Zpd.M2Paper

noncomputable section

variable (F L : Type*) [Field F] [Field L]

/-- The algebra `M_2(F)`. -/
abbrev A2 (F : Type*) [Field F] := Matrix (Fin 2) (Fin 2) F

/-- The degree-`m` tensor power of `M_2(F)`. -/
abbrev TP (m : ℕ) (F : Type*) [Field F] :=
  PiTensorProduct F (fun _ : Fin m => A2 F)

/-- Scalar-valued `m`-linear functionals on `M_2(F)^m`. -/
abbrev MultiSc (m : ℕ) (F : Type*) [Field F] :=
  MultilinearMap (RingHom.id F) (fun _ : Fin m => A2 F) F

/-- `M_2(F)`-valued `m`-linear forms on `M_2(F)^m`. -/
abbrev MultiMat (m : ℕ) (F : Type*) [Field F] :=
  MultilinearMap (RingHom.id F) (fun _ : Fin m => A2 F) (A2 F)

/-! ### A basis of `M_2(F)` -/

def matToFun4 {F : Type*} [Field F] (a : A2 F) : Fin 4 → F :=
  ![a 0 0, a 0 1, a 1 0, a 1 1]

def fun4ToMat {F : Type*} [Field F] (v : Fin 4 → F) : A2 F :=
  fun i j => if i = 0 then (if j = 0 then v 0 else v 1) else (if j = 0 then v 2 else v 3)

lemma matToFun4_fun4ToMat {F : Type*} [Field F] (v : Fin 4 → F) :
    matToFun4 (fun4ToMat v) = v := by
  ext k
  fin_cases k <;> simp [matToFun4, fun4ToMat]

lemma fun4ToMat_matToFun4 {F : Type*} [Field F] (a : A2 F) :
    fun4ToMat (matToFun4 a) = a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matToFun4, fun4ToMat]

def matEquiv4 (F : Type*) [Field F] : A2 F ≃ₗ[F] (Fin 4 → F) where
  toFun := matToFun4
  map_add' a b := by
    ext k
    fin_cases k <;> simp [matToFun4, Matrix.add_apply]
  map_smul' c a := by
    ext k
    fin_cases k <;> simp [matToFun4, Matrix.smul_apply, smul_eq_mul]
  invFun := fun4ToMat
  left_inv := fun4ToMat_matToFun4
  right_inv := matToFun4_fun4ToMat

/-- The standard basis `E₁₁, E₁₂, E₂₁, E₂₂` of `M_2(F)`. -/
def basis4 (F : Type*) [Field F] : Module.Basis (Fin 4) F (A2 F) :=
  (Pi.basisFun F (Fin 4)).map (matEquiv4 F).symm

lemma matEquiv4_basis4 (F : Type*) [Field F] (k : Fin 4) :
    matEquiv4 F (basis4 F k) = Pi.single k (1 : F) := by
  rw [basis4, Module.Basis.map_apply]
  simp [matEquiv4, matToFun4_fun4ToMat, Pi.basisFun]

/-- The tensor-product basis induced by `basis4`. -/
def pbasis (m : ℕ) (F : Type*) [Field F] :
    Module.Basis (Fin m → Fin 4) F (TP m F) :=
  Basis.piTensorProduct (fun _ : Fin m => basis4 F)

/-! ### The spaces `E_f`, `U_f`, and the rank criterion -/

/-- The linear equivalence between scalar-valued multilinear functionals and
linear functionals on the tensor power. -/
def multiToDual (m : ℕ) (F : Type*) [Field F] :
    MultiSc m F ≃ₗ[F] Module.Dual F (TP m F) :=
  PiTensorProduct.lift

@[simp]
lemma multiToDual_apply_tprod (m : ℕ) (F : Type*) [Field F]
    (φ : MultiSc m F) (x : Fin m → A2 F) :
    multiToDual m F φ (PiTensorProduct.tprod F x) = φ x := by
  simp [multiToDual]

/-- The span of pure tensors of zeros of `f`. -/
def Ef (m : ℕ) (F : Type*) [Field F] (f : MultiMat m F) : Submodule F (TP m F) :=
  Submodule.span F {t : TP m F | ∃ x : Fin m → A2 F, f x = 0 ∧ t = PiTensorProduct.tprod F x}

lemma tmul_mem_Ef (m : ℕ) (F : Type*) [Field F] (f : MultiMat m F)
    {x : Fin m → A2 F} (hx : f x = 0) :
    PiTensorProduct.tprod F x ∈ Ef m F f :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- The linear map `τ ↦ τ ∘ f`. -/
def tauComp (m : ℕ) (F : Type*) [Field F] (f : MultiMat m F) :
    Module.Dual F (A2 F) →ₗ[F] MultiSc m F where
  toFun τ := τ.compMultilinearMap f
  map_add' τ₁ τ₂ := by
    ext x
    rfl
  map_smul' c τ := by
    ext x
    rfl

/-- The space `U_f` of scalar-valued forms `τ ∘ f`, identified with a
subspace of the dual of the tensor power. -/
def Uf (m : ℕ) (F : Type*) [Field F] (f : MultiMat m F) :
    Submodule F (Module.Dual F (TP m F)) :=
  LinearMap.range ((multiToDual m F).toLinearMap.comp (tauComp m F f))

lemma mem_Uf_iff (m : ℕ) (F : Type*) [Field F] (f : MultiMat m F)
    (g : Module.Dual F (TP m F)) :
    g ∈ Uf m F f ↔
      ∃ τ : Module.Dual F (A2 F), g = multiToDual m F (τ.compMultilinearMap f) := by
  constructor
  · intro h
    rw [Uf, LinearMap.mem_range] at h
    obtain ⟨τ, hτ⟩ := h
    exact ⟨τ, hτ.symm⟩
  · rintro ⟨τ, rfl⟩
    rw [Uf, LinearMap.mem_range]
    exact ⟨τ, rfl⟩

/-- The space of functionals vanishing on all zeros of `f`, i.e. `E_f^⊥`. -/
def zeroPres (m : ℕ) (F : Type*) [Field F] (f : MultiMat m F) :
    Submodule F (Module.Dual F (TP m F)) :=
  (Ef m F f).dualAnnihilator

lemma mem_zeroPres_iff (m : ℕ) (F : Type*) [Field F] (f : MultiMat m F)
    (g : Module.Dual F (TP m F)) :
    g ∈ zeroPres m F f ↔
      ∀ x : Fin m → A2 F, f x = 0 → g (PiTensorProduct.tprod F x) = 0 := by
  constructor
  · intro hg x hx
    exact (Submodule.mem_dualAnnihilator g).mp hg _ (tmul_mem_Ef m F f hx)
  · intro hg
    rw [zeroPres, Submodule.mem_dualAnnihilator]
    have hle : Ef m F f ≤ LinearMap.ker g := by
      rw [Ef, Submodule.span_le]
      rintro t ⟨x, hx, rfl⟩
      exact hg x hx
    intro t ht
    exact hle ht

lemma Uf_le_zeroPres (m : ℕ) (F : Type*) [Field F] (f : MultiMat m F) :
    Uf m F f ≤ zeroPres m F f := by
  intro g hg
  rw [mem_zeroPres_iff]
  intro x hx
  rw [mem_Uf_iff] at hg
  obtain ⟨τ, rfl⟩ := hg
  simp [hx]

/-- The rank criterion in dual form: `f` is `f`-zpd iff every zero-preserving
functional is in `U_f`. -/
theorem isFZPD_iff_zeroPres_eq_Uf (m : ℕ) (F : Type*) [Field F]
    (f : MultiMat m F) :
    IsFZPD m f ↔ zeroPres m F f = Uf m F f := by
  constructor
  · intro h
    apply le_antisymm _ (Uf_le_zeroPres m F f)
    intro g hg
    obtain ⟨φ, rfl⟩ := (multiToDual m F).surjective g
    have hφ : ∀ x : Fin m → A2 F, f x = 0 → φ x = 0 := by
      intro x hx
      have := (mem_zeroPres_iff m F f (multiToDual m F φ)).mp hg x hx
      simpa using this
    obtain ⟨τ, hτ⟩ := h φ hφ
    have hφeq : φ = τ.compMultilinearMap f := MultilinearMap.ext hτ
    rw [mem_Uf_iff]
    exact ⟨τ, by rw [hφeq]⟩
  · intro h φ hφ
    have hg : multiToDual m F φ ∈ zeroPres m F f := by
      rw [mem_zeroPres_iff]
      intro x hx
      simpa using hφ x hx
    rw [h] at hg
    rw [mem_Uf_iff] at hg
    obtain ⟨τ, hτ⟩ := hg
    refine ⟨τ, ?_⟩
    have heq : φ = τ.compMultilinearMap f := (multiToDual m F).injective hτ
    rw [heq]
    intro a
    rfl

/-- The rank criterion in the paper's form `E_f = U_f^⊥`. -/
theorem isFZPD_iff_Ef_eq_dualCoannihilator (m : ℕ) (F : Type*) [Field F]
    (f : MultiMat m F) :
    IsFZPD m f ↔ Ef m F f = (Uf m F f).dualCoannihilator := by
  constructor
  · intro h
    have hz := (isFZPD_iff_zeroPres_eq_Uf m F f).mp h
    have hd := Subspace.dualAnnihilator_dualCoannihilator_eq (W := Ef m F f)
    rw [← hd]
    change (zeroPres m F f).dualCoannihilator = (Uf m F f).dualCoannihilator
    rw [hz]
  · intro h
    apply (isFZPD_iff_zeroPres_eq_Uf m F f).mpr
    change (Ef m F f).dualAnnihilator = Uf m F f
    have h2 : (Ef m F f).dualAnnihilator =
        ((Uf m F f).dualCoannihilator).dualAnnihilator := by rw [h]
    rw [h2]
    exact Subspace.dualCoannihilator_dualAnnihilator_eq

/-- The rank criterion in dimension form. -/
theorem isFZPD_iff_finrank_Ef_add_Uf (m : ℕ) (F : Type*) [Field F]
    (f : MultiMat m F) :
    IsFZPD m f ↔
      Module.finrank F (Ef m F f) + Module.finrank F (Uf m F f) =
        Module.finrank F (TP m F) := by
  constructor
  · intro h
    have hz := (isFZPD_iff_zeroPres_eq_Uf m F f).mp h
    have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (W := Ef m F f)
    rw [show (Ef m F f).dualAnnihilator = Uf m F f from hz] at hd
    exact hd
  · intro h
    apply (isFZPD_iff_zeroPres_eq_Uf m F f).mpr
    have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (W := Ef m F f)
    have hle : Uf m F f ≤ zeroPres m F f := Uf_le_zeroPres m F f
    have hfr : Module.finrank F (Uf m F f) = Module.finrank F (zeroPres m F f) := by
      change Module.finrank F (Uf m F f) = Module.finrank F (Ef m F f).dualAnnihilator
      omega
    have heq : Uf m F f = zeroPres m F f := Submodule.eq_of_le_of_finrank_eq hle hfr
    exact heq.symm

lemma finrank_TP_eq (m : ℕ) (F : Type*) [Field F] :
    Module.finrank F (TP m F) = 4 ^ m := by
  rw [Module.finrank_eq_card_basis (pbasis m F)]
  simp

/-- The paper's form of the rank criterion `dim E_f = 4^m - r_f`. -/
theorem isFZPD_iff_finrank_Ef_eq (m : ℕ) (F : Type*) [Field F]
    (f : MultiMat m F) :
    IsFZPD m f ↔
      Module.finrank F (Ef m F f) =
        4 ^ m - Module.finrank F (Uf m F f) := by
  rw [isFZPD_iff_finrank_Ef_add_Uf, finrank_TP_eq]
  constructor
  · intro h
    omega
  · intro h
    have hle : Module.finrank F (Uf m F f) ≤ 4 ^ m := by
      rw [← finrank_TP_eq m F, ← Subspace.dual_finrank_eq]
      exact Submodule.finrank_le (Uf m F f)
    omega

end

end Zpd.M2Paper

namespace Zpd.M2Paper

noncomputable section

variable {F L : Type*} [Field F] [Field L]

/-! ### Base change of matrices and tensor powers -/

/-- Entrywise application of a ring homomorphism `φ : F →+* L` to `M_2(F)`. -/
def mapM2 (φ : F →+* L) : A2 F →ₛₗ[φ] A2 L where
  toFun a i j := φ (a i j)
  map_add' a b := by
    ext i j
    change φ ((a + b) i j) = φ (a i j) + φ (b i j)
    rw [Matrix.add_apply, map_add]
  map_smul' c a := by
    ext i j
    change φ (c * a i j) = φ c * φ (a i j)
    rw [map_mul]

@[simp]
lemma mapM2_apply (φ : F →+* L) (a : A2 F) (i j : Fin 2) :
    mapM2 φ a i j = φ (a i j) := rfl

lemma mapM2_zero (φ : F →+* L) : mapM2 φ 0 = 0 := by
  ext i j
  simp

lemma mapM2_add (φ : F →+* L) (a b : A2 F) :
    mapM2 φ (a + b) = mapM2 φ a + mapM2 φ b := by
  ext i j
  simp

lemma mapM2_one (φ : F →+* L) : mapM2 φ 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

lemma mapM2_mul (φ : F →+* L) (a b : A2 F) :
    mapM2 φ (a * b) = mapM2 φ a * mapM2 φ b := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

lemma mapM2_smul (φ : F →+* L) (c : F) (a : A2 F) :
    mapM2 φ (c • a) = φ c • mapM2 φ a := by
  ext i j
  simp [Matrix.smul_apply, smul_eq_mul]

lemma matToFun4_mapM2 (φ : F →+* L) (a : A2 F) :
    matEquiv4 L (mapM2 φ a) = fun k => φ (matEquiv4 F a k) := by
  ext k
  fin_cases k <;> rfl

lemma basis4_map (φ : F →+* L) (k : Fin 4) :
    mapM2 φ (basis4 F k) = basis4 L k := by
  apply (matEquiv4 L).injective
  rw [matToFun4_mapM2]
  funext q
  simp [matEquiv4_basis4, Pi.single_apply, eq_comm]

lemma basis_repr_map_eq
    {ι : Type*} [Fintype ι] {V W : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module L W]
    (bF : Module.Basis ι F V) (bL : Module.Basis ι L W)
    (φ : F →+* L) (f : V →ₛₗ[φ] W)
    (hmap : ∀ i, f (bF i) = bL i) (z : V) (i : ι) :
    bL.repr (f z) i = φ (bF.repr z i) := by
  conv_lhs => rw [← bF.sum_repr z]
  have h1 : f (∑ j, bF.repr z j • bF j) =
      ∑ j, φ (bF.repr z j) • bL j := by
    simp only [map_sum, map_smulₛₗ, hmap]
  rw [h1]
  have h2 : bL.repr (∑ j, φ (bF.repr z j) • bL j) i =
      φ (bF.repr z i) := by
    rw [← Module.Basis.coord_apply]
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Module.Basis.coord_apply, Module.Basis.repr_self]
      simp
    · intro j _ hj
      rw [Module.Basis.coord_apply, Module.Basis.repr_self]
      simp [Finsupp.single_apply, hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  exact h2

lemma basis_dualExtend_apply
    {ι : Type*} [Fintype ι] {V W : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module L W]
    (bF : Module.Basis ι F V) (bL : Module.Basis ι L W)
    (φ : F →+* L) (f : V →ₛₗ[φ] W)
    (hmap : ∀ i, f (bF i) = bL i) (g : Module.Dual F V) (z : V) :
    (∑ i, φ (g (bF i)) • bL.coord i) (f z) = φ (g z) := by
  have hcoord : ∀ i, bL.repr (f z) i = φ (bF.repr z i) :=
    fun i => basis_repr_map_eq bF bL φ f hmap z i
  have hL : (∑ i, φ (g (bF i)) • bL.coord i) (f z) =
      ∑ i, φ (g (bF i)) * φ (bF.repr z i) := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcoord i]
  rw [hL]
  have hgz : g z = ∑ i, bF.repr z i * g (bF i) := by
    conv_lhs => rw [← bF.sum_repr z]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hgz]
  simp only [map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Semilinear base-change map on tensor powers. -/
def baseChangeTensor (φ : F →+* L) (m : ℕ) :
    TP m F →ₛₗ[φ] TP m L :=
  PiTensorProduct.map (fun _ : Fin m => mapM2 φ)

@[simp]
lemma baseChangeTensor_tprod (φ : F →+* L) (m : ℕ) (x : Fin m → A2 F) :
    baseChangeTensor φ m (PiTensorProduct.tprod F x) =
      PiTensorProduct.tprod L (fun i => mapM2 φ (x i)) := by
  simp [baseChangeTensor]

lemma baseChangeTensor_pbasis (φ : F →+* L) (m : ℕ) (p : Fin m → Fin 4) :
    baseChangeTensor φ m (pbasis m F p) = pbasis m L p := by
  rw [show pbasis m F p = PiTensorProduct.tprod F (fun i : Fin m => basis4 F (p i)) from
      Basis.piTensorProduct_apply (fun _ => basis4 F) p,
    show pbasis m L p = PiTensorProduct.tprod L (fun i : Fin m => basis4 L (p i)) from
      Basis.piTensorProduct_apply (fun _ => basis4 L) p,
    baseChangeTensor_tprod]
  congr 1
  funext i
  exact basis4_map φ (p i)

/-- Coordinates of a base-changed tensor are obtained by applying `φ` entrywise. -/
lemma pbasis_equivFun_baseChangeTensor (φ : F →+* L) (m : ℕ) (z : TP m F) :
    (pbasis m L).equivFun (baseChangeTensor φ m z) =
      fun p => φ ((pbasis m F).equivFun z p) := by
  funext p
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
  exact basis_repr_map_eq (pbasis m F) (pbasis m L) φ (baseChangeTensor φ m)
    (baseChangeTensor_pbasis φ m) z p

/-- Extension of a linear functional on the tensor power along `φ`, in coordinates. -/
def dualChange (φ : F →+* L) (m : ℕ) (g : Module.Dual F (TP m F)) :
    Module.Dual L (TP m L) :=
  ∑ p : Fin m → Fin 4, φ (g (pbasis m F p)) • (pbasis m L).coord p

@[simp]
lemma dualChange_pbasis (φ : F →+* L) (m : ℕ)
    (g : Module.Dual F (TP m F)) (q : Fin m → Fin 4) :
    dualChange φ m g (pbasis m L q) = φ (g (pbasis m F q)) := by
  simp [dualChange, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

lemma dualChange_baseChangeTensor (φ : F →+* L) (m : ℕ)
    (g : Module.Dual F (TP m F)) (z : TP m F) :
    dualChange φ m g (baseChangeTensor φ m z) = φ (g z) :=
  basis_dualExtend_apply (pbasis m F) (pbasis m L) φ (baseChangeTensor φ m)
    (baseChangeTensor_pbasis φ m) g z

lemma dualChange_baseChangeTensor_coord (φ : F →+* L) (m : ℕ)
    (g : Module.Dual F (TP m F)) (p : Fin m → Fin 4) :
    ((pbasis m L).dualBasis.equivFun (dualChange φ m g)) p =
      φ (((pbasis m F).dualBasis.equivFun g) p) := by
  rw [Module.Basis.dualBasis_equivFun, dualChange_pbasis,
    Module.Basis.dualBasis_equivFun]

/-! ### Dimension monotonicity under entrywise base change -/

/-- If an `F`-subspace of `ι → F` maps entrywise under an injective field
homomorphism into an `L`-subspace of `ι → L`, then its dimension does not
increase. -/
lemma finrank_le_of_entrywise_map
    (χ : F →+* L) (_hχ : Function.Injective χ) {ι : Type*} [Fintype ι]
    (E : Submodule F (ι → F)) (E' : Submodule L (ι → L))
    (hmap : ∀ v ∈ E, (fun i => χ (v i)) ∈ E') :
    Module.finrank F E ≤ Module.finrank L E' := by
  classical
  let _ : Algebra F L := χ.toAlgebra
  let d := Module.finrank F E
  let b := Module.finBasis F E
  let v : Fin d → ι → F := fun j => ((b j : E) : ι → F)
  have hv_li : LinearIndependent F v := by
    have hb := b.linearIndependent
    have hsub : v = (Submodule.subtype E) ∘ (fun j => (b j : E)) := rfl
    rw [hsub]
    exact hb.map' (Submodule.subtype E)
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hmap_alg : ∀ (j : Fin d), (fun i => χ (v j i)) =
      (algebraMap F L ∘ (v j : ι → F)) := by
    intro j
    rfl
  have hliL : LinearIndependent L (fun j => fun i => χ (v j i)) := by
    have hv' : LinearIndependent F (fun j => v j) := hv_li
    have h := (linearIndependent_algebraMap_comp_iff
      (R := F) (S := L) (v := fun j => v j)).mpr hv'
    -- h : LinearIndependent L (fun j => algebraMap F L ∘ v j)
    convert h using 1
    funext j i
    rfl
  let w : Fin d → E' := fun j =>
    ⟨fun i => χ (v j i), hmap (v j) ((b j : E).property)⟩
  have hw_li : LinearIndependent L w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hg' : ∑ k : Fin d, g k • (fun i => χ (v k i)) = 0 := by
      have := congrArg (fun x : E' => (x : ι → L)) hg
      simpa [w] using this
    exact (Fintype.linearIndependent_iff.mp hliL) g hg' j
  have hcard := LinearIndependent.fintype_card_le_finrank hw_li
  simpa [d] using hcard

/-! ### Base change of multilinear forms -/

/-- Coordinate projection `a ↦ a i j` of `M₂(F)` as a linear functional. -/
def entryCoord (F : Type*) [Field F] (i j : Fin 2) : Module.Dual F (A2 F) where
  toFun a := a i j
  map_add' a b := rfl
  map_smul' c a := by
    simp [Matrix.smul_apply, smul_eq_mul]

@[simp]
lemma entryCoord_apply (i j : Fin 2) (a : A2 F) :
    entryCoord F i j a = a i j := rfl

/-- Base change of scalar-valued multilinear forms along `φ`. -/
def baseChangeScalar (φ : F →+* L) (m : ℕ) (g : MultiSc m F) : MultiSc m L :=
  (multiToDual m L).symm (dualChange φ m (multiToDual m F g))

@[simp]
lemma multiToDual_baseChangeScalar (φ : F →+* L) (m : ℕ) (g : MultiSc m F) :
    multiToDual m L (baseChangeScalar φ m g) =
      dualChange φ m (multiToDual m F g) := by
  simp [baseChangeScalar]

lemma baseChangeScalar_eval_map (φ : F →+* L) (m : ℕ) (g : MultiSc m F)
    (x : Fin m → A2 F) :
    baseChangeScalar φ m g (fun i => mapM2 φ (x i)) = φ (g x) := by
  have h := dualChange_baseChangeTensor φ m (multiToDual m F g)
    (PiTensorProduct.tprod F x)
  rw [baseChangeTensor_tprod, multiToDual_apply_tprod,
    ← multiToDual_baseChangeScalar, multiToDual_apply_tprod] at h
  exact h

/-- Base change of `M₂(F)`-valued multilinear forms, coordinatewise. -/
def baseChangeMulti (φ : F →+* L) (m : ℕ) (f : MultiMat m F) : MultiMat m L :=
  MultilinearMap.mk'
    (fun y : Fin m → A2 L => fun i j =>
      baseChangeScalar φ m ((entryCoord F i j).compMultilinearMap f) y)
    (fun y k a b => by
      ext i j
      exact MultilinearMap.map_update_add
        (baseChangeScalar φ m ((entryCoord F i j).compMultilinearMap f))
        y k a b)
    (fun y k c a => by
      ext i j
      exact MultilinearMap.map_update_smul
        (baseChangeScalar φ m ((entryCoord F i j).compMultilinearMap f))
        y k c a)

@[simp]
lemma baseChangeMulti_apply (φ : F →+* L) (m : ℕ) (f : MultiMat m F)
    (y : Fin m → A2 L) (i j : Fin 2) :
    baseChangeMulti φ m f y i j =
      baseChangeScalar φ m ((entryCoord F i j).compMultilinearMap f) y := rfl

lemma baseChangeMulti_map (φ : F →+* L) (m : ℕ) (f : MultiMat m F)
    (x : Fin m → A2 F) :
    baseChangeMulti φ m f (fun i => mapM2 φ (x i)) = mapM2 φ (f x) := by
  ext i j
  rw [baseChangeMulti_apply, baseChangeScalar_eval_map]
  rfl

/-- Extension of a linear functional on `M₂(F)` to `M₂(L)`. -/
def linearChange (φ : F →+* L) (τ : Module.Dual F (A2 F)) : Module.Dual L (A2 L) :=
  ∑ k : Fin 4, φ (τ (basis4 F k)) • (basis4 L).coord k

@[simp]
lemma linearChange_basis4 (φ : F →+* L) (τ : Module.Dual F (A2 F)) (k : Fin 4) :
    linearChange φ τ (basis4 L k) = φ (τ (basis4 F k)) := by
  simp [linearChange, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

lemma linearChange_mapM2 (φ : F →+* L) (τ : Module.Dual F (A2 F)) (a : A2 F) :
    linearChange φ τ (mapM2 φ a) = φ (τ a) :=
  basis_dualExtend_apply (basis4 F) (basis4 L) φ (mapM2 φ)
    (basis4_map φ) τ a

lemma dualChange_comp_baseChangeMulti (φ : F →+* L) (m : ℕ) (f : MultiMat m F)
    (τ : Module.Dual F (A2 F)) :
    dualChange φ m (multiToDual m F (τ.compMultilinearMap f)) =
      multiToDual m L ((linearChange φ τ).compMultilinearMap (baseChangeMulti φ m f)) := by
  apply Module.Basis.ext (b := pbasis m L)
  intro p
  rw [dualChange_pbasis]
  rw [show pbasis m L p = PiTensorProduct.tprod L (fun i : Fin m => basis4 L (p i)) from
    Basis.piTensorProduct_apply _ p, multiToDual_apply_tprod]
  have htuple : (fun i : Fin m => basis4 L (p i)) =
      fun i => mapM2 φ (basis4 F (p i)) := by
    funext i
    exact (basis4_map φ (p i)).symm
  have hfl : baseChangeMulti φ m f (fun i : Fin m => basis4 L (p i)) =
      mapM2 φ (f (fun i : Fin m => basis4 F (p i))) := by
    rw [htuple]
    exact baseChangeMulti_map φ m f (fun i : Fin m => basis4 F (p i))
  rw [LinearMap.compMultilinearMap_apply, hfl, linearChange_mapM2]
  have hp : (pbasis m F p) =
      PiTensorProduct.tprod F (fun i : Fin m => basis4 F (p i)) :=
    Basis.piTensorProduct_apply _ p
  rw [hp, multiToDual_apply_tprod]
  rfl

/-! ### Subspace monotonicity and the main monotonicity theorem -/

lemma Ef_baseChange_le (φ : F →+* L) (m : ℕ) (f : MultiMat m F) :
    ∀ z ∈ Ef m F f, baseChangeTensor φ m z ∈ Ef m L (baseChangeMulti φ m f) := by
  intro z hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
  · rintro t ⟨x, hx, rfl⟩
    rw [baseChangeTensor_tprod]
    apply tmul_mem_Ef
    rw [baseChangeMulti_map, hx, mapM2_zero]
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ hx


/-- Generic dimension inequality under a semilinear map that maps bases to bases. -/
lemma finrank_le_of_basis_map
    {ι : Type*} [Fintype ι] {V W : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module L W]
    [Module.Finite F V] [Module.Finite L W]
    (bF : Module.Basis ι F V) (bL : Module.Basis ι L W)
    (φ : F →+* L) (f : V →ₛₗ[φ] W)
    (hmap : ∀ i, f (bF i) = bL i)
    (E : Submodule F V) (E' : Submodule L W)
    (h : ∀ z ∈ E, f z ∈ E') :
    Module.finrank F E ≤ Module.finrank L E' := by
  classical
  let _ : Algebra F L := φ.toAlgebra
  let d := Module.finrank F E
  let bE := Module.finBasis F E
  let v : Fin d → ι → F := fun j i => bF.repr ((bE j : E) : V) i
  have hv_li : LinearIndependent F v := by
    let c : E →ₗ[F] (ι → F) :=
      bF.equivFun.toLinearMap.comp (Submodule.subtype E)
    have hc_inj : Function.Injective c := by
      intro x y hxy
      apply Subtype.ext
      apply bF.equivFun.injective
      exact hxy
    have h2 := bE.linearIndependent.map' c (LinearMap.ker_eq_bot.mpr hc_inj)
    have hfun : (⇑c ∘ ⇑bE) = v := by
      funext j i
      simp [c, v, Module.Basis.equivFun_apply]
    rw [hfun] at h2
    exact h2
  have hliL : LinearIndependent L (fun j => fun i => φ (v j i)) := by
    have h := (linearIndependent_algebraMap_comp_iff
      (R := F) (S := L) (v := v)).mpr hv_li
    convert h using 1
    funext j i
    rfl
  have hcoord : ∀ z : V, bL.equivFun (f z) = fun i => φ (bF.equivFun z i) := by
    intro z
    funext i
    rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
    exact basis_repr_map_eq bF bL φ f hmap z i
  let w : Fin d → E' := fun j => ⟨f ((bE j : E) : V), h _ (bE j).property⟩
  have hw_li : LinearIndependent L w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hgW : ∑ k : Fin d, g k • ((w k : E') : W) = 0 := by
      have := congrArg (fun x : E' => (x : W)) hg
      simpa using this
    have hgcoord : ∑ k : Fin d, g k • (fun i => φ (v k i)) = 0 := by
      have h0 := congrArg bL.equivFun hgW
      have hrepr : ∀ k : Fin d,
          bL.equivFun ((w k : E') : W) = fun i => φ (v k i) := by
        intro k
        rw [show ((w k : E') : W) = f ((bE k : E) : V) from rfl, hcoord]
        funext i
        simp [v, Module.Basis.equivFun_apply]
      simpa [map_sum, map_smul, hrepr] using h0
    exact (Fintype.linearIndependent_iff.mp hliL) g hgcoord j
  have hcard := LinearIndependent.fintype_card_le_finrank hw_li
  simpa [d] using hcard

lemma Ef_finrank_le_baseChange (φ : F →+* L) (m : ℕ) (f : MultiMat m F) :
    Module.finrank F (Ef m F f) ≤
      Module.finrank L (Ef m L (baseChangeMulti φ m f)) :=
  finrank_le_of_basis_map (pbasis m F) (pbasis m L) φ (baseChangeTensor φ m)
    (baseChangeTensor_pbasis φ m) (Ef m F f) (Ef m L (baseChangeMulti φ m f))
    (Ef_baseChange_le φ m f)

/-- The semilinear extension map on dual spaces induced by `φ`. -/
def dualChangeMap (φ : F →+* L) (m : ℕ) :
    Module.Dual F (TP m F) →ₛₗ[φ] Module.Dual L (TP m L) where
  toFun := dualChange φ m
  map_add' g h := by
    apply Module.Basis.ext (b := pbasis m L)
    intro p
    simp [dualChange_pbasis, map_add]
  map_smul' c g := by
    apply Module.Basis.ext (b := pbasis m L)
    intro p
    simp [dualChange_pbasis, map_smul, smul_eq_mul]

@[simp]
lemma dualChangeMap_apply (φ : F →+* L) (m : ℕ) (g : Module.Dual F (TP m F)) :
    dualChangeMap φ m g = dualChange φ m g := rfl

lemma dualChangeMap_dualBasis (φ : F →+* L) (m : ℕ) (q : Fin m → Fin 4) :
    dualChangeMap φ m ((pbasis m F).dualBasis q) = (pbasis m L).dualBasis q := by
  apply Module.Basis.ext (b := pbasis m L)
  intro p
  rw [dualChangeMap_apply, dualChange_pbasis]
  simp [Finsupp.single_apply, eq_comm]

lemma Uf_baseChange_le (φ : F →+* L) (m : ℕ) (f : MultiMat m F) :
    ∀ g ∈ Uf m F f, dualChangeMap φ m g ∈ Uf m L (baseChangeMulti φ m f) := by
  intro g hg
  rw [mem_Uf_iff] at hg
  obtain ⟨τ, rfl⟩ := hg
  rw [mem_Uf_iff]
  refine ⟨linearChange φ τ, ?_⟩
  change dualChange φ m (multiToDual m F (τ.compMultilinearMap f)) =
    multiToDual m L ((linearChange φ τ).compMultilinearMap (baseChangeMulti φ m f))
  exact dualChange_comp_baseChangeMulti φ m f τ

lemma Uf_finrank_le_baseChange (φ : F →+* L) (m : ℕ) (f : MultiMat m F) :
    Module.finrank F (Uf m F f) ≤
      Module.finrank L (Uf m L (baseChangeMulti φ m f)) :=
  finrank_le_of_basis_map ((pbasis m F).dualBasis) ((pbasis m L).dualBasis)
    φ (dualChangeMap φ m) (dualChangeMap_dualBasis φ m)
    (Uf m F f) (Uf m L (baseChangeMulti φ m f)) (Uf_baseChange_le φ m f)

/-- Monotonicity of the `f`-zpd property under field extension. -/
theorem isFZPD_baseChange (φ : F →+* L) (m : ℕ) (f : MultiMat m F)
    (h : IsFZPD m f) :
    IsFZPD m (baseChangeMulti φ m f) := by
  classical
  have hd := Ef_finrank_le_baseChange φ m f
  have hr := Uf_finrank_le_baseChange φ m f
  have hrankF := (isFZPD_iff_finrank_Ef_add_Uf m F f).mp h
  have hN : Module.finrank F (TP m F) = Module.finrank L (TP m L) := by
    rw [finrank_TP_eq, finrank_TP_eq]
  have hdL := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (W := Ef m L (baseChangeMulti φ m f))
  have hle : Module.finrank L (Uf m L (baseChangeMulti φ m f)) ≤
      Module.finrank L (Ef m L (baseChangeMulti φ m f)).dualAnnihilator :=
    Submodule.finrank_mono (Uf_le_zeroPres m L (baseChangeMulti φ m f))
  have hsum : Module.finrank L (Ef m L (baseChangeMulti φ m f)) +
      Module.finrank L (Uf m L (baseChangeMulti φ m f)) =
        Module.finrank L (TP m L) := by
    omega
  exact (isFZPD_iff_finrank_Ef_add_Uf m L (baseChangeMulti φ m f)).mpr hsum

/-- Descent of counterexamples: a form that becomes non-`f`-zpd after a field
extension was already non-`f`-zpd over the base field. -/
theorem not_isFZPD_of_baseChange (φ : F →+* L) (m : ℕ) (f : MultiMat m F)
    (h : ¬ IsFZPD m (baseChangeMulti φ m f)) : ¬ IsFZPD m f :=
  fun hf => h (isFZPD_baseChange φ m f hf)



/-! ### Coefficient forms `P_3` and `P_4` and their base change -/

lemma smul_mul_m2 (c : F) (a b : A2 F) : (c • a) * b = c • (a * b) := by
  ext i j
  simp [Matrix.smul_apply, Matrix.mul_apply, mul_add, mul_assoc]

lemma mul_smul_m2 (c : F) (a b : A2 F) : a * (c • b) = c • (a * b) := by
  ext i j
  simp [Matrix.smul_apply, Matrix.mul_apply, mul_add, mul_left_comm, mul_assoc]

lemma mapM2_sum (φ : F →+* L) {ι : Type*} (s : Finset ι) (g : ι → A2 F) :
    mapM2 φ (∑ i ∈ s, g i) = ∑ i ∈ s, mapM2 φ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mapM2_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, mapM2_add, ih]

lemma mapM2_univ_sum (φ : F →+* L) {ι : Type*} [Fintype ι] (g : ι → A2 F) :
    mapM2 φ (∑ i, g i) = ∑ i, mapM2 φ (g i) := by
  simpa using mapM2_sum φ Finset.univ g

/-- The multilinear map corresponding to a single degree-three word. -/
def wordEvalMulti3 (F : Type*) [Field F] (σ : Equiv.Perm (Fin 3)) : MultiMat 3 F :=
  MultilinearMap.mk'
    (fun x : Fin 3 → A2 F => x (σ 0) * x (σ 1) * x (σ 2))
    (fun x i a b => by
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, σ j = i := ⟨σ.symm i, by simp⟩
      rw [← hj]
      fin_cases j <;>
        simp [Function.update, σ.injective.eq_iff, add_mul, mul_add, mul_assoc])
    (fun x i c a => by
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, σ j = i := ⟨σ.symm i, by simp⟩
      rw [← hj]
      fin_cases j <;>
        simp [Function.update, σ.injective.eq_iff, smul_mul_m2, mul_smul_m2])

@[simp]
lemma wordEvalMulti3_apply (F : Type*) [Field F] (σ : Equiv.Perm (Fin 3))
    (x : Fin 3 → A2 F) :
    wordEvalMulti3 F σ x = x (σ 0) * x (σ 1) * x (σ 2) := rfl

/-- The `M_2(F)`-valued multilinear map associated with a ternary coefficient form. -/
def evalP3Multi (F : Type*) [Field F] (f : P3 F) : MultiMat 3 F :=
  ∑ σ : Equiv.Perm (Fin 3), f σ • wordEvalMulti3 F σ

lemma evalP3Multi_apply (F : Type*) [Field F] (f : P3 F) (x : Fin 3 → A2 F) :
    evalP3Multi F f x = evalP3 f x := by
  simp [evalP3Multi, evalP3, wordEval, wordEvalMulti3_apply]

/-- The multilinear map corresponding to a single degree-four word. -/
def wordEvalMulti4 (F : Type*) [Field F] (σ : Equiv.Perm (Fin 4)) : MultiMat 4 F :=
  MultilinearMap.mk'
    (fun x : Fin 4 → A2 F => x (σ 0) * x (σ 1) * x (σ 2) * x (σ 3))
    (fun x i a b => by
      obtain ⟨j, hj⟩ : ∃ j : Fin 4, σ j = i := ⟨σ.symm i, by simp⟩
      rw [← hj]
      fin_cases j <;>
        simp [Function.update, σ.injective.eq_iff, add_mul, mul_add, mul_assoc])
    (fun x i c a => by
      obtain ⟨j, hj⟩ : ∃ j : Fin 4, σ j = i := ⟨σ.symm i, by simp⟩
      rw [← hj]
      fin_cases j <;>
        simp [Function.update, σ.injective.eq_iff, smul_mul_m2, mul_smul_m2])

@[simp]
lemma wordEvalMulti4_apply (F : Type*) [Field F] (σ : Equiv.Perm (Fin 4))
    (x : Fin 4 → A2 F) :
    wordEvalMulti4 F σ x = x (σ 0) * x (σ 1) * x (σ 2) * x (σ 3) := rfl

def perm4Of (j : Fin 24) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (fun k : Fin 4 => M2Deg4.w4 j k) (by
    fin_cases j <;> decide)

lemma perm4Of_apply (j : Fin 24) (k : Fin 4) : perm4Of j k = M2Deg4.w4 j k := rfl

/-- The `M_2(F)`-valued multilinear map associated with a quaternary coefficient form. -/
def evalP4Multi (F : Type*) [Field F] (f : M2Deg4.P4 F) : MultiMat 4 F :=
  ∑ j : Fin 24, f j • wordEvalMulti4 F (perm4Of j)

lemma evalP4Multi_apply (F : Type*) [Field F] (f : M2Deg4.P4 F)
    (x : Fin 4 → A2 F) :
    evalP4Multi F f x = M2Deg4.evalP4 f x := by
  simp [evalP4Multi, M2Deg4.evalP4, M2Deg4.word4, wordEvalMulti4_apply, perm4Of_apply]

def mapCoeff3 (φ : F →+* L) (f : P3 F) : P3 L := fun σ => φ (f σ)

def mapCoeff4 (φ : F →+* L) (f : M2Deg4.P4 F) : M2Deg4.P4 L := fun j => φ (f j)

lemma mapCoeff3_apply (φ : F →+* L) (f : P3 F) (σ : Equiv.Perm (Fin 3)) :
    mapCoeff3 φ f σ = φ (f σ) := rfl

lemma mapCoeff4_apply (φ : F →+* L) (f : M2Deg4.P4 F) (j : Fin 24) :
    mapCoeff4 φ f j = φ (f j) := rfl

lemma mapM2_wordEvalMulti3 (φ : F →+* L) (σ : Equiv.Perm (Fin 3))
    (x : Fin 3 → A2 F) :
    mapM2 φ (wordEvalMulti3 F σ x) =
      wordEvalMulti3 L σ (fun i => mapM2 φ (x i)) := by
  simp [wordEvalMulti3_apply, mapM2_mul]

lemma mapM2_wordEvalMulti4 (φ : F →+* L) (σ : Equiv.Perm (Fin 4))
    (x : Fin 4 → A2 F) :
    mapM2 φ (wordEvalMulti4 F σ x) =
      wordEvalMulti4 L σ (fun i => mapM2 φ (x i)) := by
  simp [wordEvalMulti4_apply, mapM2_mul]

lemma evalP3Multi_mapCoeff (φ : F →+* L) (f : P3 F) (x : Fin 3 → A2 F) :
    evalP3Multi L (mapCoeff3 φ f) (fun i => mapM2 φ (x i)) =
      mapM2 φ (evalP3Multi F f x) := by
  rw [evalP3Multi, evalP3Multi]
  simp only [MultilinearMap.sum_apply, MultilinearMap.smul_apply]
  rw [mapM2_univ_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [mapM2_smul, mapM2_wordEvalMulti3]
  rfl

lemma evalP4Multi_mapCoeff (φ : F →+* L) (f : M2Deg4.P4 F) (x : Fin 4 → A2 F) :
    evalP4Multi L (mapCoeff4 φ f) (fun i => mapM2 φ (x i)) =
      mapM2 φ (evalP4Multi F f x) := by
  rw [evalP4Multi, evalP4Multi]
  simp only [MultilinearMap.sum_apply, MultilinearMap.smul_apply]
  rw [mapM2_univ_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mapM2_smul, mapM2_wordEvalMulti4]
  rfl

def IsFZPD_P3 (F : Type*) [Field F] (f : P3 F) : Prop :=
  IsFZPD 3 (evalP3Multi F f)

def IsFZPD_P4 (F : Type*) [Field F] (f : M2Deg4.P4 F) : Prop :=
  IsFZPD 4 (evalP4Multi F f)

lemma baseChangeMulti_evalP3 (φ : F →+* L) (f : P3 F) :
    baseChangeMulti φ 3 (evalP3Multi F f) = evalP3Multi L (mapCoeff3 φ f) := by
  apply MultilinearMap.ext
  intro y
  -- both sides are `M₂(L)`-valued multilinear maps; it suffices to compare on
  -- tensor basis tuples, which we do coordinatewise via `multiToDual`.
  ext i j
  have hcoord : ∀ z : Fin 3 → A2 L,
      baseChangeMulti φ 3 (evalP3Multi F f) z i j =
        evalP3Multi L (mapCoeff3 φ f) z i j := by
    intro z
    -- compare scalar multilinear forms via their dual on the tensor basis
    let g1 : MultiSc 3 L := (entryCoord L i j).compMultilinearMap
      (baseChangeMulti φ 3 (evalP3Multi F f))
    let g2 : MultiSc 3 L := (entryCoord L i j).compMultilinearMap
      (evalP3Multi L (mapCoeff3 φ f))
    have hg : g1 = g2 := by
      apply (multiToDual 3 L).injective
      apply Module.Basis.ext (b := pbasis 3 L)
      intro p
      rw [show pbasis 3 L p =
          PiTensorProduct.tprod L (fun k : Fin 3 => basis4 L (p k)) from
        Basis.piTensorProduct_apply _ p]
      simp only [multiToDual_apply_tprod]
      change baseChangeMulti φ 3 (evalP3Multi F f)
          (fun k : Fin 3 => basis4 L (p k)) i j =
        evalP3Multi L (mapCoeff3 φ f)
          (fun k : Fin 3 => basis4 L (p k)) i j
      have htuple : (fun k : Fin 3 => basis4 L (p k)) =
          fun k => mapM2 φ (basis4 F (p k)) := by
        funext k
        exact (basis4_map φ (p k)).symm
      rw [htuple]
      rw [baseChangeMulti_map, evalP3Multi_mapCoeff]
    have := congrArg (fun g => g z) hg
    simpa [g1, g2] using this
  exact hcoord y

lemma baseChangeMulti_evalP4 (φ : F →+* L) (f : M2Deg4.P4 F) :
    baseChangeMulti φ 4 (evalP4Multi F f) = evalP4Multi L (mapCoeff4 φ f) := by
  apply MultilinearMap.ext
  intro y
  ext i j
  have hcoord : ∀ z : Fin 4 → A2 L,
      baseChangeMulti φ 4 (evalP4Multi F f) z i j =
        evalP4Multi L (mapCoeff4 φ f) z i j := by
    intro z
    let g1 : MultiSc 4 L := (entryCoord L i j).compMultilinearMap
      (baseChangeMulti φ 4 (evalP4Multi F f))
    let g2 : MultiSc 4 L := (entryCoord L i j).compMultilinearMap
      (evalP4Multi L (mapCoeff4 φ f))
    have hg : g1 = g2 := by
      apply (multiToDual 4 L).injective
      apply Module.Basis.ext (b := pbasis 4 L)
      intro p
      rw [show pbasis 4 L p =
          PiTensorProduct.tprod L (fun k : Fin 4 => basis4 L (p k)) from
        Basis.piTensorProduct_apply _ p]
      simp only [multiToDual_apply_tprod]
      change baseChangeMulti φ 4 (evalP4Multi F f)
          (fun k : Fin 4 => basis4 L (p k)) i j =
        evalP4Multi L (mapCoeff4 φ f)
          (fun k : Fin 4 => basis4 L (p k)) i j
      have htuple : (fun k : Fin 4 => basis4 L (p k)) =
          fun k => mapM2 φ (basis4 F (p k)) := by
        funext k
        exact (basis4_map φ (p k)).symm
      rw [htuple]
      rw [baseChangeMulti_map, evalP4Multi_mapCoeff]
    have := congrArg (fun g => g z) hg
    simpa [g1, g2] using this
  exact hcoord y

theorem isFZPD_P3_baseChange (φ : F →+* L) (f : P3 F) (h : IsFZPD_P3 F f) :
    IsFZPD_P3 L (mapCoeff3 φ f) := by
  unfold IsFZPD_P3
  rw [← baseChangeMulti_evalP3 φ f]
  exact isFZPD_baseChange φ 3 (evalP3Multi F f) h

theorem not_isFZPD_P3_of_baseChange (φ : F →+* L) (f : P3 F)
    (h : ¬ IsFZPD_P3 L (mapCoeff3 φ f)) : ¬ IsFZPD_P3 F f :=
  fun hf => h (isFZPD_P3_baseChange φ f hf)

theorem isFZPD_P4_baseChange (φ : F →+* L) (f : M2Deg4.P4 F)
    (h : IsFZPD_P4 F f) : IsFZPD_P4 L (mapCoeff4 φ f) := by
  unfold IsFZPD_P4
  rw [← baseChangeMulti_evalP4 φ f]
  exact isFZPD_baseChange φ 4 (evalP4Multi F f) h

theorem not_isFZPD_P4_of_baseChange (φ : F →+* L) (f : M2Deg4.P4 F)
    (h : ¬ IsFZPD_P4 L (mapCoeff4 φ f)) : ¬ IsFZPD_P4 F f :=
  fun hf => h (isFZPD_P4_baseChange φ f hf)

theorem isFZPD_P3_of_ringEquiv (e : F ≃+* L) (f : P3 F) :
    IsFZPD_P3 F f ↔ IsFZPD_P3 L (mapCoeff3 e.toRingHom f) := by
  constructor
  · exact isFZPD_P3_baseChange e.toRingHom f
  · intro hL
    have hback := isFZPD_P3_baseChange e.symm.toRingHom (mapCoeff3 e.toRingHom f) hL
    have heq : mapCoeff3 e.symm.toRingHom (mapCoeff3 e.toRingHom f) = f := by
      funext σ
      simp [mapCoeff3]
    rwa [heq] at hback

theorem isFZPD_P4_of_ringEquiv (e : F ≃+* L) (f : M2Deg4.P4 F) :
    IsFZPD_P4 F f ↔ IsFZPD_P4 L (mapCoeff4 e.toRingHom f) := by
  constructor
  · exact isFZPD_P4_baseChange e.toRingHom f
  · intro hL
    have hback := isFZPD_P4_baseChange e.symm.toRingHom (mapCoeff4 e.toRingHom f) hL
    have heq : mapCoeff4 e.symm.toRingHom (mapCoeff4 e.toRingHom f) = f := by
      funext j
      simp [mapCoeff4]
    rwa [heq] at hback

theorem isFZPD_P3_algebraicClosure (f : P3 F) (h : IsFZPD_P3 F f) :
    IsFZPD_P3 (AlgebraicClosure F)
      (mapCoeff3 (algebraMap F (AlgebraicClosure F)) f) :=
  isFZPD_P3_baseChange (algebraMap F (AlgebraicClosure F)) f h

theorem isFZPD_P4_algebraicClosure (f : M2Deg4.P4 F) (h : IsFZPD_P4 F f) :
    IsFZPD_P4 (AlgebraicClosure F)
      (mapCoeff4 (algebraMap F (AlgebraicClosure F)) f) :=
  isFZPD_P4_baseChange (algebraMap F (AlgebraicClosure F)) f h



lemma evalP3_mapCoeff (φ : F →+* L) (f : P3 F) (x : Fin 3 → A2 F) :
    evalP3 (mapCoeff3 φ f) (fun i => mapM2 φ (x i)) =
      mapM2 φ (evalP3 f x) := by
  simpa [evalP3Multi_apply] using evalP3Multi_mapCoeff φ f x

lemma evalP4_mapCoeff (φ : F →+* L) (f : M2Deg4.P4 F) (x : Fin 4 → A2 F) :
    M2Deg4.evalP4 (mapCoeff4 φ f) (fun i => mapM2 φ (x i)) =
      mapM2 φ (M2Deg4.evalP4 f x) := by
  simpa [evalP4Multi_apply] using evalP4Multi_mapCoeff φ f x

theorem not_isFZPD_P3_of_algebraicClosure (f : P3 F)
    (h : ¬ IsFZPD_P3 (AlgebraicClosure F)
      (mapCoeff3 (algebraMap F (AlgebraicClosure F)) f)) :
    ¬ IsFZPD_P3 F f :=
  not_isFZPD_P3_of_baseChange (algebraMap F (AlgebraicClosure F)) f h

theorem not_isFZPD_P4_of_algebraicClosure (f : M2Deg4.P4 F)
    (h : ¬ IsFZPD_P4 (AlgebraicClosure F)
      (mapCoeff4 (algebraMap F (AlgebraicClosure F)) f)) :
    ¬ IsFZPD_P4 F f :=
  not_isFZPD_P4_of_baseChange (algebraMap F (AlgebraicClosure F)) f h

/-- Base change of a ternary form from the prime field `𝔽_p` to any field of
characteristic `p`. -/
theorem isFZPD_P3_of_ZMod_baseChange (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [CharP F p]
    (f : P3 (ZMod p)) (h : IsFZPD_P3 (ZMod p) f) :
    IsFZPD_P3 F (mapCoeff3 (ZMod.castHom (dvd_refl p) F) f) :=
  isFZPD_P3_baseChange (ZMod.castHom (dvd_refl p) F) f h

theorem not_isFZPD_P3_of_ZMod_baseChange (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [CharP F p]
    (f : P3 (ZMod p))
    (h : ¬ IsFZPD_P3 F (mapCoeff3 (ZMod.castHom (dvd_refl p) F) f)) :
    ¬ IsFZPD_P3 (ZMod p) f :=
  not_isFZPD_P3_of_baseChange (ZMod.castHom (dvd_refl p) F) f h

theorem isFZPD_P4_of_ZMod_baseChange (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [CharP F p]
    (f : M2Deg4.P4 (ZMod p)) (h : IsFZPD_P4 (ZMod p) f) :
    IsFZPD_P4 F (mapCoeff4 (ZMod.castHom (dvd_refl p) F) f) :=
  isFZPD_P4_baseChange (ZMod.castHom (dvd_refl p) F) f h

theorem not_isFZPD_P4_of_ZMod_baseChange (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [CharP F p]
    (f : M2Deg4.P4 (ZMod p))
    (h : ¬ IsFZPD_P4 F (mapCoeff4 (ZMod.castHom (dvd_refl p) F) f)) :
    ¬ IsFZPD_P4 (ZMod p) f :=
  not_isFZPD_P4_of_baseChange (ZMod.castHom (dvd_refl p) F) f h

/-- Multiplication by a nonzero scalar does not change the `f`-zpd property. -/
theorem isFZPD_smul_iff (m : ℕ) (f : MultiMat m F) {c : F} (hc : c ≠ 0) :
    IsFZPD m (c • f) ↔ IsFZPD m f := by
  have hval : ∀ a : Fin m → A2 F, (c • f) a = c • f a := by
    intro a
    rfl
  have hzero : ∀ a : Fin m → A2 F, (c • f) a = 0 ↔ f a = 0 := by
    intro a
    rw [hval a]
    constructor
    · intro h
      exact (smul_eq_zero.mp h).resolve_left hc
    · intro h
      rw [h, smul_zero]
  constructor
  · intro H φ hφ
    obtain ⟨τ, hτ⟩ := H φ (by
      intro a ha
      exact hφ a ((hzero a).mp ha))
    refine ⟨c • τ, ?_⟩
    intro a
    rw [hτ a, hval a]
    simp [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  · intro H φ hφ
    obtain ⟨τ, hτ⟩ := H φ (by
      intro a ha
      exact hφ a ((hzero a).mpr ha))
    refine ⟨c⁻¹ • τ, ?_⟩
    intro a
    rw [hτ a, hval a, map_smul, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Adding a multilinear map that vanishes identically does not change the
`f`-zpd property. -/
theorem isFZPD_add_of_forall_apply_eq_zero (m : ℕ)
    (f h : MultiMat m F) (hh : ∀ a : Fin m → A2 F, h a = 0) :
    IsFZPD m (f + h) ↔ IsFZPD m f := by
  have hval : ∀ a : Fin m → A2 F, (f + h) a = f a := by
    intro a
    simp [hh a]
  constructor
  · intro H φ hφ
    obtain ⟨τ, hτ⟩ := H φ (by
      intro a ha
      have ha' : f a = 0 := by
        rw [← hval a]
        exact ha
      exact hφ a ha')
    refine ⟨τ, ?_⟩
    intro a
    rw [← hval a]
    exact hτ a
  · intro H φ hφ
    obtain ⟨τ, hτ⟩ := H φ (by
      intro a ha
      have ha' : (f + h) a = 0 := by
        rw [hval a]
        exact ha
      exact hφ a ha')
    refine ⟨τ, ?_⟩
    intro a
    rw [hval a]
    exact hτ a



/-- The rank `r_f = dim U_f` of the paper. -/
def rf (m : ℕ) (F : Type*) [Field F] (f : MultiMat m F) : ℕ :=
  Module.finrank F (Uf m F f)

lemma isFZPD_iff_finrank_Ef_eq_rf (m : ℕ) (F : Type*) [Field F]
    (f : MultiMat m F) :
    IsFZPD m f ↔
      Module.finrank F (Ef m F f) = 4 ^ m - rf m F f := by
  simpa [rf] using isFZPD_iff_finrank_Ef_eq m F f

lemma Ef_finrank_le_baseChange_rf (φ : F →+* L) (m : ℕ) (f : MultiMat m F) :
    rf m F f ≤ rf m L (baseChangeMulti φ m f) := by
  simpa [rf] using Uf_finrank_le_baseChange φ m f

/-- A single contraction of a quaternary form, substituting `I` in slot `i`. -/
def singleContraction (f : MultiMat 4 F) (a : Fin 4 → A2 F) (i : Fin 4) : A2 F :=
  f (Function.update a i (1 : A2 F))

/-- Definition 1685 (`def:regular-zero`) of the paper: a zero of a quaternary
form whose four single contractions are linearly independent. -/
def IsRegularZero (f : MultiMat 4 F) (a : Fin 4 → A2 F) : Prop :=
  f a = 0 ∧ LinearIndependent F (fun i : Fin 4 => singleContraction f a i)

end

end Zpd.M2Paper
