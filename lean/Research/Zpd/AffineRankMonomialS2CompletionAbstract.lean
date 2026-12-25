import Research.Zpd.AffineRankMonomialS2ScalarBridge

open Matrix
open scoped BigOperators Matrix

set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

namespace ZpdAffineRank.MonomialDeg

open ZpdAffineRank.Monomial
open ZpdAffineRank.MonomialS2
open ZpdAffineRank.ScalarDeg

/-- Coordinate functionals on `F₂²`. -/
def coord0 : (Fin 2 → F2) →ₗ[F2] F2 where
  toFun x := x 0
  map_add' x y := rfl
  map_smul' a x := rfl

def coord1 : (Fin 2 → F2) →ₗ[F2] F2 where
  toFun x := x 1
  map_add' x y := rfl
  map_smul' a x := rfl

lemma exists_coord_eq_one (v : Fin 2 → F2) (hv : v ≠ 0) :
    ∃ j : Fin 2, v j = 1 := by
  rcases f2_eq_zero_or_one (v 0) with h0 | h0
  · rcases f2_eq_zero_or_one (v 1) with h1 | h1
    · apply absurd _ hv
      funext i
      fin_cases i
      · exact h0
      · exact h1
    · exact ⟨1, h1⟩
  · exact ⟨0, h0⟩

/-- A linear map of rank at most one into `F₂²` is either zero or a nonzero
scalar functional times a nonzero vector. -/
lemma factor_of_finrank_range_le_one
    (f : Mat2 F2 →ₗ[F2] (Fin 2 → F2))
    (hf : Module.finrank F2 (LinearMap.range f) ≤ 1) :
    f = 0 ∨ ∃ (v : Fin 2 → F2) (ℓ : Mat2 F2 →ₗ[F2] F2),
      v ≠ 0 ∧ ℓ ≠ 0 ∧ ∀ Y : Mat2 F2, f Y = ℓ Y • v := by
  by_cases hzero : f = 0
  · exact Or.inl hzero
  right
  have hex : ∃ Y : Mat2 F2, f Y ≠ 0 := by
    by_contra h
    apply hzero
    apply LinearMap.ext
    intro Y
    by_contra hY
    exact h ⟨Y, hY⟩
  rcases hex with ⟨Y0, hY0⟩
  let v : Fin 2 → F2 := f Y0
  have hv : v ≠ 0 := hY0
  have hspan_le : Submodule.span F2 ({v} : Set (Fin 2 → F2)) ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    rintro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact ⟨Y0, rfl⟩
  have hfin_span : Module.finrank F2 (Submodule.span F2 ({v} : Set (Fin 2 → F2))) = 1 := by
    have hsp : Submodule.span F2 ({v} : Set (Fin 2 → F2)) = F2 ∙ v := rfl
    rw [hsp]
    exact finrank_span_singleton hv
  have hfin_range : Module.finrank F2 (LinearMap.range f) = 1 := by
    have hle := Submodule.finrank_mono hspan_le
    rw [hfin_span] at hle
    exact le_antisymm hf hle
  have hspan_eq : Submodule.span F2 ({v} : Set (Fin 2 → F2)) = LinearMap.range f :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hfin_span, hfin_range])
  rcases exists_coord_eq_one v hv with ⟨j, hj⟩
  let φ : (Fin 2 → F2) →ₗ[F2] F2 :=
    if j.val = 0 then coord0 else coord1
  have hφv : φ v = 1 := by
    fin_cases j
    · simp only [φ, Fin.val_zero, if_true, coord0, LinearMap.coe_mk, AddHom.coe_mk]
      exact hj
    · simp only [φ, Fin.val_one, Nat.one_ne_zero, if_false, coord1,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact hj
  let ℓ : Mat2 F2 →ₗ[F2] F2 := φ.comp f
  have hℓne : ℓ ≠ 0 := by
    intro hℓ0
    have hval := congrArg (fun g : Mat2 F2 →ₗ[F2] F2 => g Y0) hℓ0
    change ℓ Y0 = (0 : Mat2 F2 →ₗ[F2] F2) Y0 at hval
    change φ (f Y0) = 0 at hval
    rw [hφv] at hval
    exact f2_zero_ne_one hval.symm
  refine ⟨v, ℓ, hv, hℓne, ?_⟩
  intro Y
  have hmem : f Y ∈ Submodule.span F2 ({v} : Set (Fin 2 → F2)) := by
    rw [hspan_eq]
    exact ⟨Y, rfl⟩
  rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
  have hφa : ℓ Y = a := by
    change φ (f Y) = a
    rw [← ha]
    simp only [map_smul, hφv, smul_eq_mul, mul_one]
  rw [hφa, ← ha]

/-- The linear endomorphism of `F₂²` sending the two standard basis vectors to
`u` and `v`. -/
noncomputable def pairBasisLin (u v : Fin 2 → F2) : (Fin 2 → F2) →ₗ[F2] (Fin 2 → F2) where
  toFun x := x 0 • u + x 1 • v
  map_add' x y := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' a x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, smul_add,
      mul_smul]

lemma pairBasisLin_injective (u v : Fin 2 → F2)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    Function.Injective (pairBasisLin u v) := by
  intro x y hxy
  have hz : pairBasisLin u v (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hzval : (x - y) 0 • u + (x - y) 1 • v = 0 := hz
  have hx0 : (x - y) 0 = 0 := by
    rcases f2_eq_zero_or_one ((x - y) 0) with h0 | h0
    · exact h0
    · exfalso
      rcases f2_eq_zero_or_one ((x - y) 1) with h1 | h1
      · rw [h0, h1] at hzval
        simp only [one_smul, zero_smul, add_zero] at hzval
        exact hu hzval
      · rw [h0, h1] at hzval
        simp only [one_smul] at hzval
        have hvv : v + v = 0 := by
          calc
            v + v = (1 : F2) • v + (1 : F2) • v := by rw [one_smul]
            _ = ((1 : F2) + 1) • v := by rw [add_smul]
            _ = 0 := by rw [show (1 : F2) + 1 = 0 from rfl, zero_smul]
        have hsum : u = v := by
          have h := congrArg (fun w : Fin 2 → F2 => w + v) hzval
          rw [add_assoc, hvv, add_zero, zero_add] at h
          exact h
        exact huv hsum
  have hx1 : (x - y) 1 = 0 := by
    rw [hx0] at hzval
    simp only [zero_smul, zero_add] at hzval
    rcases f2_eq_zero_or_one ((x - y) 1) with h1 | h1
    · exact h1
    · rw [h1] at hzval
      simp only [one_smul] at hzval
      exact False.elim (hv hzval)
  apply sub_eq_zero.mp
  funext i
  fin_cases i
  · exact hx0
  · exact hx1

noncomputable def pairBasisEquiv (u v : Fin 2 → F2)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    (Fin 2 → F2) ≃ₗ[F2] (Fin 2 → F2) :=
  LinearEquiv.ofInjectiveEndo (pairBasisLin u v) (pairBasisLin_injective u v hu hv huv)

lemma pairBasisEquiv_apply (u v : Fin 2 → F2)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (x : Fin 2 → F2) :
    pairBasisEquiv u v hu hv huv x = x 0 • u + x 1 • v := rfl

lemma pairBasisEquiv_symm_smul_u (u v : Fin 2 → F2)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (c : F2) :
    (pairBasisEquiv u v hu hv huv).symm (c • u) =
      (fun i : Fin 2 => if i.val = 0 then c else 0) := by
  let T := pairBasisEquiv u v hu hv huv
  apply T.injective
  rw [LinearEquiv.apply_symm_apply]
  rw [pairBasisEquiv_apply]
  funext i
  fin_cases i <;> simp only [Fin.val_zero, Fin.val_one, Nat.zero_ne_one,
    Nat.one_ne_zero, if_true, if_false, Pi.smul_apply, smul_eq_mul, mul_zero,
    zero_smul, add_zero, zero_add]

lemma pairBasisEquiv_symm_smul_v (u v : Fin 2 → F2)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (c : F2) :
    (pairBasisEquiv u v hu hv huv).symm (c • v) =
      (fun i : Fin 2 => if i.val = 1 then c else 0) := by
  let T := pairBasisEquiv u v hu hv huv
  apply T.injective
  rw [LinearEquiv.apply_symm_apply]
  rw [pairBasisEquiv_apply]
  funext i
  fin_cases i <;> simp only [Fin.val_zero, Fin.val_one, Nat.zero_ne_one,
    Nat.one_ne_zero, if_true, if_false, Pi.smul_apply, smul_eq_mul, mul_zero,
    zero_smul, add_zero, zero_add]

lemma pairBasisEquiv_apply_symm_coords (u v : Fin 2 → F2)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (w : Fin 2 → F2) :
    w = (pairBasisEquiv u v hu hv huv).symm w 0 • u +
      (pairBasisEquiv u v hu hv huv).symm w 1 • v := by
  let T := pairBasisEquiv u v hu hv huv
  have h : T (T.symm w) = w := T.apply_symm_apply w
  rw [pairBasisEquiv_apply] at h
  exact h.symm

/-- Transpose as a linear endomorphism of `M₂(F₂)`. -/
noncomputable def transposeMat2 : Mat2 F2 →ₗ[F2] Mat2 F2 where
  toFun M := Mᵀ
  map_add' M N := by rw [Matrix.transpose_add]
  map_smul' a M := by rw [Matrix.transpose_smul, RingHom.id_apply]

lemma transposeMat2_invol (M : Mat2 F2) : transposeMat2 (transposeMat2 M) = M := by
  simp only [transposeMat2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_transpose]

/-- Left-variable version of `scalar_C_surj`, obtained by transposing all
`2 × 2` matrices. -/
theorem scalar_C_left_surj (ℓ d1 d2 : Mat2 F2 →ₗ[F2] F2)
    (hℓ : ℓ ≠ 0) (hd2 : d2 ≠ 0) (a b : F2) :
    ∃ X Y : Mat2 F2,
      ℓ X + d1 (X * Y) = a ∧ d2 (X * Y) = b := by
  let ℓ' : Mat2 F2 →ₗ[F2] F2 := ℓ.comp transposeMat2
  let d1' : Mat2 F2 →ₗ[F2] F2 := d1.comp transposeMat2
  let d2' : Mat2 F2 →ₗ[F2] F2 := d2.comp transposeMat2
  have hℓ' : ℓ' ≠ 0 := by
    intro h0
    apply hℓ
    apply LinearMap.ext
    intro M
    have hval := congrArg (fun g : Mat2 F2 →ₗ[F2] F2 => g Mᵀ) h0
    change ℓ' (Mᵀ) = (0 : Mat2 F2 →ₗ[F2] F2) (Mᵀ) at hval
    change ℓ (transposeMat2 (Mᵀ)) = 0 at hval
    change ℓ (transposeMat2 (transposeMat2 M)) = 0 at hval
    rw [transposeMat2_invol] at hval
    exact hval
  have hd2' : d2' ≠ 0 := by
    intro h0
    apply hd2
    apply LinearMap.ext
    intro M
    have hval := congrArg (fun g : Mat2 F2 →ₗ[F2] F2 => g Mᵀ) h0
    change d2' (Mᵀ) = (0 : Mat2 F2 →ₗ[F2] F2) (Mᵀ) at hval
    change d2 (transposeMat2 (Mᵀ)) = 0 at hval
    change d2 (transposeMat2 (transposeMat2 M)) = 0 at hval
    rw [transposeMat2_invol] at hval
    exact hval
  rcases scalar_C_surj ℓ' d1' d2' hℓ' hd2' a b with ⟨U, V, hU, hV⟩
  refine ⟨Vᵀ, Uᵀ, ?_, ?_⟩
  · have h1 : ℓ' V = ℓ (Vᵀ) := rfl
    have h2 : d1' (U * V) = d1 ((U * V)ᵀ) := rfl
    have hmul : Vᵀ * Uᵀ = (U * V)ᵀ := (Matrix.transpose_mul U V).symm
    rw [hmul, ← h2, ← h1]
    exact hU
  · have h2 : d2' (U * V) = d2 ((U * V)ᵀ) := rfl
    have hmul : Vᵀ * Uᵀ = (U * V)ᵀ := (Matrix.transpose_mul U V).symm
    rw [hmul, ← h2]
    exact hV

/-- Coordinate form of the completion surjectivity theorem. -/
theorem completion_f2_surj
    (L M D : Mat2 F2 →ₗ[F2] (Fin 2 → F2))
    (hLr : Module.finrank F2 (LinearMap.range L) ≤ 1)
    (hMr : Module.finrank F2 (LinearMap.range M) ≤ 1)
    (hspan : LinearMap.range L ⊔ LinearMap.range M ⊔ LinearMap.range D = ⊤)
    (d : Fin 2 → F2) :
    ∃ X Y : Mat2 F2, L Y + M X + D (X * Y) = d := by
  rcases factor_of_finrank_range_le_one L hLr with hL0 | ⟨vL, ℓ, hvL, hℓ, hLfac⟩
  · rcases factor_of_finrank_range_le_one M hMr with hM0 | ⟨vM, m, hvM, hm, hMfac⟩
    · -- L = 0, M = 0, hence D is surjective.
      have htopD : LinearMap.range D = ⊤ := by
        have h := hspan
        rw [hL0, hM0] at h
        simpa only [LinearMap.range_zero, bot_sup_eq] using h
      have hDsurj : Function.Surjective D := LinearMap.range_eq_top.mp htopD
      rcases hDsurj d with ⟨Z, hZ⟩
      refine ⟨1, Z, ?_⟩
      simp only [hL0, hM0, LinearMap.zero_apply, Matrix.one_mul, zero_add]
      exact hZ
    · -- L = 0, M ≠ 0.
      have hrangeMle : LinearMap.range M ≤ Submodule.span F2 ({vM} : Set (Fin 2 → F2)) := by
        intro x hx
        rcases hx with ⟨Y, rfl⟩
        rw [hMfac Y]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      have hnotD : ¬ LinearMap.range D ≤ Submodule.span F2 ({vM} : Set (Fin 2 → F2)) := by
        intro hDle
        have htop_le : (⊤ : Submodule F2 (Fin 2 → F2)) ≤
            Submodule.span F2 ({vM} : Set (Fin 2 → F2)) := by
          rw [← hspan, hL0]
          simp only [LinearMap.range_zero, bot_sup_eq]
          exact sup_le hrangeMle hDle
        have hfin1 : Module.finrank F2 (Submodule.span F2 ({vM} : Set (Fin 2 → F2))) = 1 := by
          have hsp : Submodule.span F2 ({vM} : Set (Fin 2 → F2)) = F2 ∙ vM := rfl
          rw [hsp]
          exact finrank_span_singleton hvM
        have hfin2 : Module.finrank F2 (⊤ : Submodule F2 (Fin 2 → F2)) = 2 := by
          rw [finrank_top, Module.finrank_fin_fun]
        have hle := Submodule.finrank_mono htop_le
        rw [hfin2, hfin1] at hle
        norm_num at hle
      have hexD_range : ∃ y ∈ LinearMap.range D,
          y ∉ Submodule.span F2 ({vM} : Set (Fin 2 → F2)) := by
        by_contra h
        apply hnotD
        intro x hx
        by_contra hxnot
        exact h ⟨x, hx, hxnot⟩
      rcases hexD_range with ⟨y, hyrange, hynot⟩
      rcases hyrange with ⟨Z, hZ⟩
      let w : Fin 2 → F2 := D Z
      have hw_not : w ∉ Submodule.span F2 ({vM} : Set (Fin 2 → F2)) := by
        simpa only [w, hZ] using hynot
      have hwne : w ≠ 0 := by
        intro hw0
        apply hw_not
        rw [hw0]
        exact Submodule.zero_mem _
      have hwv : w ≠ vM := by
        intro hwv
        apply hw_not
        rw [hwv]
        exact Submodule.subset_span (by simp)
      let T := pairBasisEquiv vM w hvM hwne hwv.symm
      have hsym_u : ∀ c : F2, T.symm (c • vM) =
          (fun i : Fin 2 => if i.val = 0 then c else 0) := by
        intro c
        change (pairBasisEquiv vM w hvM hwne hwv.symm).symm (c • vM) = _
        exact pairBasisEquiv_symm_smul_u vM w hvM hwne hwv.symm c
      have hsym_v : ∀ c : F2, T.symm (c • w) =
          (fun i : Fin 2 => if i.val = 1 then c else 0) := by
        intro c
        change (pairBasisEquiv vM w hvM hwne hwv.symm).symm (c • w) = _
        exact pairBasisEquiv_symm_smul_v vM w hvM hwne hwv.symm c
      let d1 : Mat2 F2 →ₗ[F2] F2 := coord0.comp (T.symm.toLinearMap.comp D)
      let d2 : Mat2 F2 →ₗ[F2] F2 := coord1.comp (T.symm.toLinearMap.comp D)
      have hd2 : d2 ≠ 0 := by
        intro hd20
        have hval := congrArg (fun g : Mat2 F2 →ₗ[F2] F2 => g Z) hd20
        change d2 Z = (0 : Mat2 F2 →ₗ[F2] F2) Z at hval
        change (T.symm (D Z)) 1 = 0 at hval
        have hcoord1 : (T.symm (D Z)) 1 = 1 := by
          have hw : D Z = w := rfl
          rw [hw, ← one_smul F2 w, hsym_v (1 : F2)]
          simp only [Fin.val_one, if_true]
        rw [hcoord1] at hval
        exact f2_zero_ne_one hval.symm
      let dd : Fin 2 → F2 := T.symm d
      rcases scalar_C_left_surj m d1 d2 hm hd2 (dd 0) (dd 1) with ⟨X, Y, hX, hY⟩
      refine ⟨X, Y, ?_⟩
      have hcoord : T.symm (L Y + M X + D (X * Y)) = dd := by
        rw [hL0]
        simp only [LinearMap.zero_apply, zero_add]
        funext i
        fin_cases i
        · change (T.symm (M X + D (X * Y))) 0 = dd 0
          rw [map_add]
          change (T.symm (M X)) 0 + (T.symm (D (X * Y))) 0 = dd 0
          rw [hMfac X, hsym_u (m X)]
          simp only [Fin.val_zero, if_true]
          change m X + d1 (X * Y) = dd 0
          exact hX
        · change (T.symm (M X + D (X * Y))) 1 = dd 1
          rw [map_add]
          change (T.symm (M X)) 1 + (T.symm (D (X * Y))) 1 = dd 1
          rw [hMfac X, hsym_u (m X)]
          simp only [Fin.val_one, Nat.one_ne_zero, if_false, Pi.zero_apply, zero_add]
          change d2 (X * Y) = dd 1
          exact hY
      exact T.symm.injective hcoord
  · rcases factor_of_finrank_range_le_one M hMr with hM0 | ⟨vM, m, hvM, hm, hMfac⟩
    · -- L ≠ 0, M = 0.
      have hrangeLle : LinearMap.range L ≤ Submodule.span F2 ({vL} : Set (Fin 2 → F2)) := by
        intro x hx
        rcases hx with ⟨Y, rfl⟩
        rw [hLfac Y]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      have hnotD : ¬ LinearMap.range D ≤ Submodule.span F2 ({vL} : Set (Fin 2 → F2)) := by
        intro hDle
        have htop_le : (⊤ : Submodule F2 (Fin 2 → F2)) ≤
            Submodule.span F2 ({vL} : Set (Fin 2 → F2)) := by
          rw [← hspan, hM0]
          simp only [LinearMap.range_zero, sup_bot_eq]
          exact sup_le hrangeLle hDle
        have hfin1 : Module.finrank F2 (Submodule.span F2 ({vL} : Set (Fin 2 → F2))) = 1 := by
          have hsp : Submodule.span F2 ({vL} : Set (Fin 2 → F2)) = F2 ∙ vL := rfl
          rw [hsp]
          exact finrank_span_singleton hvL
        have hfin2 : Module.finrank F2 (⊤ : Submodule F2 (Fin 2 → F2)) = 2 := by
          rw [finrank_top, Module.finrank_fin_fun]
        have hle := Submodule.finrank_mono htop_le
        rw [hfin2, hfin1] at hle
        norm_num at hle
      have hexD_range : ∃ y ∈ LinearMap.range D,
          y ∉ Submodule.span F2 ({vL} : Set (Fin 2 → F2)) := by
        by_contra h
        apply hnotD
        intro x hx
        by_contra hxnot
        exact h ⟨x, hx, hxnot⟩
      rcases hexD_range with ⟨y, hyrange, hynot⟩
      rcases hyrange with ⟨Z, hZ⟩
      let w : Fin 2 → F2 := D Z
      have hw_not : w ∉ Submodule.span F2 ({vL} : Set (Fin 2 → F2)) := by
        simpa only [w, hZ] using hynot
      have hwne : w ≠ 0 := by
        intro hw0
        apply hw_not
        rw [hw0]
        exact Submodule.zero_mem _
      have hwv : w ≠ vL := by
        intro hwv
        apply hw_not
        rw [hwv]
        exact Submodule.subset_span (by simp)
      let T := pairBasisEquiv vL w hvL hwne hwv.symm
      have hsym_u : ∀ c : F2, T.symm (c • vL) =
          (fun i : Fin 2 => if i.val = 0 then c else 0) := by
        intro c
        change (pairBasisEquiv vL w hvL hwne hwv.symm).symm (c • vL) = _
        exact pairBasisEquiv_symm_smul_u vL w hvL hwne hwv.symm c
      have hsym_v : ∀ c : F2, T.symm (c • w) =
          (fun i : Fin 2 => if i.val = 1 then c else 0) := by
        intro c
        change (pairBasisEquiv vL w hvL hwne hwv.symm).symm (c • w) = _
        exact pairBasisEquiv_symm_smul_v vL w hvL hwne hwv.symm c
      let d1 : Mat2 F2 →ₗ[F2] F2 := coord0.comp (T.symm.toLinearMap.comp D)
      let d2 : Mat2 F2 →ₗ[F2] F2 := coord1.comp (T.symm.toLinearMap.comp D)
      have hd2 : d2 ≠ 0 := by
        intro hd20
        have hval := congrArg (fun g : Mat2 F2 →ₗ[F2] F2 => g Z) hd20
        change d2 Z = (0 : Mat2 F2 →ₗ[F2] F2) Z at hval
        change (T.symm (D Z)) 1 = 0 at hval
        have hcoord1 : (T.symm (D Z)) 1 = 1 := by
          have hw : D Z = w := rfl
          rw [hw, ← one_smul F2 w, hsym_v (1 : F2)]
          simp only [Fin.val_one, if_true]
        rw [hcoord1] at hval
        exact f2_zero_ne_one hval.symm
      let dd : Fin 2 → F2 := T.symm d
      rcases scalar_C_surj ℓ d1 d2 hℓ hd2 (dd 0) (dd 1) with ⟨X, Y, hX, hY⟩
      refine ⟨X, Y, ?_⟩
      have hcoord : T.symm (L Y + M X + D (X * Y)) = dd := by
        rw [hM0]
        simp only [LinearMap.zero_apply, add_zero]
        funext i
        fin_cases i
        · change (T.symm (L Y + D (X * Y))) 0 = dd 0
          rw [map_add]
          change (T.symm (L Y)) 0 + (T.symm (D (X * Y))) 0 = dd 0
          rw [hLfac Y, hsym_u (ℓ Y)]
          change ℓ Y + d1 (X * Y) = dd 0
          exact hX
        · change (T.symm (L Y + D (X * Y))) 1 = dd 1
          rw [map_add]
          change (T.symm (L Y)) 1 + (T.symm (D (X * Y))) 1 = dd 1
          rw [hLfac Y, hsym_u (ℓ Y)]
          simp only [Fin.val_one, Nat.one_ne_zero, if_false, Pi.zero_apply, zero_add]
          change d2 (X * Y) = dd 1
          exact hY
      exact T.symm.injective hcoord
    · -- L ≠ 0 and M ≠ 0.
      by_cases hsame : vL = vM
      · -- Both range lines are the same line.
        have hnotD : ¬ LinearMap.range D ≤ Submodule.span F2 ({vL} : Set (Fin 2 → F2)) := by
          intro hDle
          have hrangeLle : LinearMap.range L ≤ Submodule.span F2 ({vL} : Set (Fin 2 → F2)) := by
            intro x hx
            rcases hx with ⟨Y, rfl⟩
            rw [hLfac Y]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
          have hrangeMle : LinearMap.range M ≤ Submodule.span F2 ({vL} : Set (Fin 2 → F2)) := by
            intro x hx
            rcases hx with ⟨Y, rfl⟩
            rw [hsame, hMfac Y]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
          have htop_le : (⊤ : Submodule F2 (Fin 2 → F2)) ≤
              Submodule.span F2 ({vL} : Set (Fin 2 → F2)) := by
            rw [← hspan]
            exact sup_le (sup_le hrangeLle hrangeMle) hDle
          have hfin1 : Module.finrank F2 (Submodule.span F2 ({vL} : Set (Fin 2 → F2))) = 1 := by
            have hsp : Submodule.span F2 ({vL} : Set (Fin 2 → F2)) = F2 ∙ vL := rfl
            rw [hsp]
            exact finrank_span_singleton hvL
          have hfin2 : Module.finrank F2 (⊤ : Submodule F2 (Fin 2 → F2)) = 2 := by
            rw [finrank_top, Module.finrank_fin_fun]
          have hle := Submodule.finrank_mono htop_le
          rw [hfin2, hfin1] at hle
          norm_num at hle
        have hexD_range : ∃ y ∈ LinearMap.range D,
            y ∉ Submodule.span F2 ({vL} : Set (Fin 2 → F2)) := by
          by_contra h
          apply hnotD
          intro x hx
          by_contra hxnot
          exact h ⟨x, hx, hxnot⟩
        rcases hexD_range with ⟨y, hyrange, hynot⟩
        rcases hyrange with ⟨Z, hZ⟩
        let w : Fin 2 → F2 := D Z
        have hw_not : w ∉ Submodule.span F2 ({vL} : Set (Fin 2 → F2)) := by
          simpa only [w, hZ] using hynot
        have hwne : w ≠ 0 := by
          intro hw0
          apply hw_not
          rw [hw0]
          exact Submodule.zero_mem _
        have hwv : w ≠ vL := by
          intro hwv
          apply hw_not
          rw [hwv]
          exact Submodule.subset_span (by simp)
        let T := pairBasisEquiv vL w hvL hwne hwv.symm
        have hsym_u : ∀ c : F2, T.symm (c • vL) =
            (fun i : Fin 2 => if i.val = 0 then c else 0) := by
          intro c
          change (pairBasisEquiv vL w hvL hwne hwv.symm).symm (c • vL) = _
          exact pairBasisEquiv_symm_smul_u vL w hvL hwne hwv.symm c
        have hsym_v : ∀ c : F2, T.symm (c • w) =
            (fun i : Fin 2 => if i.val = 1 then c else 0) := by
          intro c
          change (pairBasisEquiv vL w hvL hwne hwv.symm).symm (c • w) = _
          exact pairBasisEquiv_symm_smul_v vL w hvL hwne hwv.symm c
        let d1 : Mat2 F2 →ₗ[F2] F2 := coord0.comp (T.symm.toLinearMap.comp D)
        let d2 : Mat2 F2 →ₗ[F2] F2 := coord1.comp (T.symm.toLinearMap.comp D)
        have hd2 : d2 ≠ 0 := by
          intro hd20
          have hval := congrArg (fun g : Mat2 F2 →ₗ[F2] F2 => g Z) hd20
          change d2 Z = (0 : Mat2 F2 →ₗ[F2] F2) Z at hval
          change (T.symm (D Z)) 1 = 0 at hval
          have hcoord1 : (T.symm (D Z)) 1 = 1 := by
            have hw : D Z = w := rfl
            rw [hw, ← one_smul F2 w, hsym_v (1 : F2)]
            simp only [Fin.val_one, if_true]
          rw [hcoord1] at hval
          exact f2_zero_ne_one hval.symm
        let dd : Fin 2 → F2 := T.symm d
        rcases scalar_B_surj ℓ m d1 d2 hℓ hm hd2 (dd 0) (dd 1) with ⟨X, Y, hX, hY⟩
        refine ⟨X, Y, ?_⟩
        have hMfacL : ∀ Z, M Z = m Z • vL := by
          intro Z
          rw [hMfac Z, hsame]
        have hcoord : T.symm (L Y + M X + D (X * Y)) = dd := by
          funext i
          fin_cases i
          · change (T.symm (L Y + M X + D (X * Y))) 0 = dd 0
            rw [map_add, map_add]
            change (T.symm (L Y)) 0 + (T.symm (M X)) 0 +
              (T.symm (D (X * Y))) 0 = dd 0
            rw [hLfac Y, hMfacL X, hsym_u (ℓ Y), hsym_u (m X)]
            simp only [Fin.val_zero, if_true, Pi.add_apply]
            change ℓ Y + m X + d1 (X * Y) = dd 0
            exact hX
          · change (T.symm (L Y + M X + D (X * Y))) 1 = dd 1
            rw [map_add, map_add]
            change (T.symm (L Y)) 1 + (T.symm (M X)) 1 +
              (T.symm (D (X * Y))) 1 = dd 1
            rw [hLfac Y, hMfacL X, hsym_u (ℓ Y), hsym_u (m X)]
            simp only [Fin.val_one, Nat.one_ne_zero, if_false, Pi.zero_apply, zero_add]
            change T.symm (D (X * Y)) 1 = dd 1
            exact hY
        exact T.symm.injective hcoord
      · -- Distinct range lines.
        let T := pairBasisEquiv vL vM hvL hvM hsame
        let d1 : Mat2 F2 →ₗ[F2] F2 := coord0.comp (T.symm.toLinearMap.comp D)
        let d2 : Mat2 F2 →ₗ[F2] F2 := coord1.comp (T.symm.toLinearMap.comp D)
        let dd : Fin 2 → F2 := T.symm d
        rcases scalar_A_surj ℓ m d1 d2 hℓ hm (dd 0) (dd 1) with ⟨X, Y, hX, hY⟩
        refine ⟨X, Y, ?_⟩
        have hcoord : T.symm (L Y + M X + D (X * Y)) = dd := by
          funext i
          fin_cases i
          · change (T.symm (L Y + M X + D (X * Y))) 0 = dd 0
            rw [map_add, map_add]
            change (T.symm (L Y)) 0 + (T.symm (M X)) 0 +
              (T.symm (D (X * Y))) 0 = dd 0
            rw [hLfac Y, hMfac X,
              pairBasisEquiv_symm_smul_u vL vM hvL hvM hsame (ℓ Y)]
            rw [pairBasisEquiv_symm_smul_v vL vM hvL hvM hsame (m X)]
            simp only [Fin.val_zero, Nat.zero_ne_one, if_true, if_false,
              Pi.zero_apply, zero_add, add_zero]
            change ℓ Y + d1 (X * Y) = dd 0
            exact hX
          · change (T.symm (L Y + M X + D (X * Y))) 1 = dd 1
            rw [map_add, map_add]
            change (T.symm (L Y)) 1 + (T.symm (M X)) 1 +
              (T.symm (D (X * Y))) 1 = dd 1
            rw [hLfac Y, hMfac X,
              pairBasisEquiv_symm_smul_u vL vM hvL hvM hsame (ℓ Y)]
            rw [pairBasisEquiv_symm_smul_v vL vM hvL hvM hsame (m X)]
            simp only [Fin.val_one, Nat.one_ne_zero, if_true, if_false,
              Pi.zero_apply, zero_add]
            change m X + d2 (X * Y) = dd 1
            exact hY
        exact T.symm.injective hcoord

/-- Vector-space form of the completion surjectivity theorem. -/
theorem completion_surj_of_finrank_two
    {W : Type*} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W]
    (hWdim : Module.finrank F2 W = 2)
    (L M D : Mat2 F2 →ₗ[F2] W)
    (hLr : Module.finrank F2 (LinearMap.range L) ≤ 1)
    (hMr : Module.finrank F2 (LinearMap.range M) ≤ 1)
    (hspan : LinearMap.range L ⊔ LinearMap.range M ⊔ LinearMap.range D = ⊤)
    (d : W) :
    ∃ X Y : Mat2 F2, L Y + M X + D (X * Y) = d := by
  let e : W ≃ₗ[F2] (Fin 2 → F2) :=
    LinearEquiv.ofFinrankEq W (Fin 2 → F2) (by
      rw [hWdim, Module.finrank_fin_fun])
  let L' : Mat2 F2 →ₗ[F2] (Fin 2 → F2) := e.toLinearMap.comp L
  let M' : Mat2 F2 →ₗ[F2] (Fin 2 → F2) := e.toLinearMap.comp M
  let D' : Mat2 F2 →ₗ[F2] (Fin 2 → F2) := e.toLinearMap.comp D
  have hLr' : Module.finrank F2 (LinearMap.range L') ≤ 1 := by
    have hr : LinearMap.range L' = (LinearMap.range L).map e.toLinearMap := by
      rw [LinearMap.range_comp]
    rw [hr, LinearEquiv.finrank_map_eq]
    exact hLr
  have hMr' : Module.finrank F2 (LinearMap.range M') ≤ 1 := by
    have hr : LinearMap.range M' = (LinearMap.range M).map e.toLinearMap := by
      rw [LinearMap.range_comp]
    rw [hr, LinearEquiv.finrank_map_eq]
    exact hMr
  have hspan' : LinearMap.range L' ⊔ LinearMap.range M' ⊔ LinearMap.range D' = ⊤ := by
    have hrL : LinearMap.range L' = (LinearMap.range L).map e.toLinearMap := by
      rw [LinearMap.range_comp]
    have hrM : LinearMap.range M' = (LinearMap.range M).map e.toLinearMap := by
      rw [LinearMap.range_comp]
    have hrD : LinearMap.range D' = (LinearMap.range D).map e.toLinearMap := by
      rw [LinearMap.range_comp]
    rw [hrL, hrM, hrD, ← Submodule.map_sup, ← Submodule.map_sup, hspan,
      Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  rcases completion_f2_surj L' M' D' hLr' hMr' hspan' (e d) with ⟨X, Y, hXY⟩
  refine ⟨X, Y, ?_⟩
  apply e.injective
  rw [map_add, map_add]
  change L' Y + M' X + D' (X * Y) = e d
  exact hXY

end ZpdAffineRank.MonomialDeg
