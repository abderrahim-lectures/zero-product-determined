import Research.Zpd.AffineRankA5Support

/-!
# Lemma `lem:Etau` for `zpd-affine-rank-a5.tex`

This module formalizes Lemma `lem:Etau` of the paper.  For a nonzero subspace
`τ ⊆ K⁷`, define `E_τ ⊆ K₅` by imposing that both columns of a matrix in `K₅`
are orthogonal to `τ`.  In the parameter coordinates `(a,b,c,d,e,f,g,h,i)` of
`K₅` the two constraints attached to `t ∈ K⁷` are the linear forms

* `L₀(t) = t₂ a + t₃ b + t₅ c + t₆ d`,
* `L₁(t) = t₀ e + t₁ f + t₂ g + t₃ h + t₄ i - t₅ a - t₆ b`.

The proof computes the dimension of `E_τ` through the constraint subspace of
the dual of `K⁹` and the dual-annihilator dimension formula, and describes the
unique exceptional case of dimension `8`.  In that case it also proves that
the rank-one matrices of `E_τ` span `E_τ`.
-/

open Matrix
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace ZpdAffine.A5

variable {K : Type*} [Field K]

/-! ## Parameter space of `K₅` -/

abbrev ParamSpace (K : Type*) := Fin 9 → K

/-- The linear equivalence between parameter space `K⁹` and the kernel block
`K₅ ⊆ M_{7×2}(K)`. -/
noncomputable def k5Equiv : ParamSpace K ≃ₗ[K] K5 K where
  toFun p := ⟨K5Param K p, ⟨p, rfl⟩⟩
  invFun A := K5Inv K A.1
  left_inv p := K5Inv_K5Param K p
  right_inv A := by
    apply Subtype.ext
    -- `K5Param K (K5Inv A) = A` for `A ∈ K₅`.
    obtain ⟨q, hq⟩ := A.2
    have hq' : K5Param K q = A.1 := hq
    change K5Param K (K5Inv K A.1) = A.1
    rw [← hq', K5Inv_K5Param]
  map_add' p q := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K5Param] <;> ring
  map_smul' c p := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K5Param]

@[simp] lemma k5Equiv_apply (p : ParamSpace K) :
    (k5Equiv (K := K) p : Mat72 K) = K5Param K p := rfl

@[simp] lemma k5Equiv_symm_apply (A : K5 K) :
    (k5Equiv (K := K)).symm A = K5Inv K A.1 := rfl

/-! ## The two constraint forms `L₀(t)` and `L₁(t)` -/

/-- `L₀(t)(p) = t₂a + t₃b + t₅c + t₆d`. -/
def l0Coeff (t : Vec7 K) (p : ParamSpace K) : K :=
  t 2 * p 0 + t 3 * p 1 + t 5 * p 2 + t 6 * p 3

/-- `L₁(t)(p) = t₀e + t₁f + t₂g + t₃h + t₄i - t₅a - t₆b`. -/
def l1Coeff (t : Vec7 K) (p : ParamSpace K) : K :=
  t 0 * p 4 + t 1 * p 5 + t 2 * p 6 + t 3 * p 7 + t 4 * p 8 -
    t 5 * p 0 - t 6 * p 1

/-- `L₀(t)` as a linear form on parameter space. -/
noncomputable def l0Lin (t : Vec7 K) : ParamSpace K →ₗ[K] K where
  toFun := l0Coeff t
  map_add' p q := by
    simp only [l0Coeff, Pi.add_apply, mul_add]
    ring
  map_smul' c p := by
    simp only [l0Coeff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `L₁(t)` as a linear form on parameter space. -/
noncomputable def l1Lin (t : Vec7 K) : ParamSpace K →ₗ[K] K where
  toFun := l1Coeff t
  map_add' p q := by
    simp only [l1Coeff, Pi.add_apply, mul_add]
    ring
  map_smul' c p := by
    simp only [l1Coeff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] lemma l0Lin_apply (t : Vec7 K) (p : ParamSpace K) :
    l0Lin t p = l0Coeff t p := rfl

@[simp] lemma l1Lin_apply (t : Vec7 K) (p : ParamSpace K) :
    l1Lin t p = l1Coeff t p := rfl

/-- `L₀` depends linearly on `t`. -/
lemma l0Lin_add (t u : Vec7 K) : l0Lin (t + u) = l0Lin t + l0Lin u := by
  apply LinearMap.ext
  intro p
  simp only [l0Lin_apply, l0Coeff, Pi.add_apply, LinearMap.add_apply]
  ring

lemma l0Lin_smul (c : K) (t : Vec7 K) : l0Lin (c • t) = c • l0Lin t := by
  apply LinearMap.ext
  intro p
  simp only [l0Lin_apply, l0Coeff, Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply]
  ring

/-- `L₁` depends linearly on `t`. -/
lemma l1Lin_add (t u : Vec7 K) : l1Lin (t + u) = l1Lin t + l1Lin u := by
  apply LinearMap.ext
  intro p
  simp only [l1Lin_apply, l1Coeff, Pi.add_apply, LinearMap.add_apply]
  ring

lemma l1Lin_smul (c : K) (t : Vec7 K) : l1Lin (c • t) = c • l1Lin t := by
  apply LinearMap.ext
  intro p
  simp only [l1Lin_apply, l1Coeff, Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply]
  ring

/-! ## Parameter form of `E_τ` -/

/-- The constraint subspace in parameter space: all parameters satisfying
`L₀(t) = L₁(t) = 0` for every `t ∈ τ`. -/
noncomputable def etauParam (tau : Submodule K (Vec7 K)) : Submodule K (ParamSpace K) where
  carrier := {p | ∀ t ∈ tau, l0Lin t p = 0 ∧ l1Lin t p = 0}
  zero_mem' := by
    intro t ht
    simp [l0Lin_apply, l1Lin_apply, l0Coeff, l1Coeff]
  add_mem' := by
    intro p q hp hq t ht
    have hp' := hp t ht
    have hq' := hq t ht
    constructor
    · rw [map_add, hp'.1, hq'.1, add_zero]
    · rw [map_add, hp'.2, hq'.2, add_zero]
  smul_mem' := by
    intro c p hp t ht
    have hp' := hp t ht
    constructor
    · rw [map_smul, hp'.1, smul_zero]
    · rw [map_smul, hp'.2, smul_zero]

lemma mem_etauParam_iff (tau : Submodule K (Vec7 K)) (p : ParamSpace K) :
    p ∈ etauParam (K := K) tau ↔
      ∀ t ∈ tau, l0Lin t p = 0 ∧ l1Lin t p = 0 := Iff.rfl

/-- Evaluation of the column-orthogonality sums on `K5Param p`. -/
lemma sum_col0_K5Param (t : Vec7 K) (p : ParamSpace K) :
    (∑ i : Fin 7, t i * K5Param K p i 0) = l0Coeff t p := by
  simp [Fin.sum_univ_seven, K5Param, l0Coeff]

lemma sum_col1_K5Param (t : Vec7 K) (p : ParamSpace K) :
    (∑ i : Fin 7, t i * K5Param K p i 1) = l1Coeff t p := by
  simp [Fin.sum_univ_seven, K5Param, l1Coeff]
  ring

/-- For `M = K5Param p`, membership in `Etau tau` is exactly membership of
`p` in `etauParam tau`. -/
lemma K5Param_mem_Etau_iff (tau : Submodule K (Vec7 K)) (p : ParamSpace K) :
    K5Param K p ∈ Etau K tau ↔ p ∈ etauParam (K := K) tau := by
  constructor
  · rintro ⟨-, h⟩
    intro t ht
    have h' := h t ht
    constructor
    · rw [l0Lin_apply, ← sum_col0_K5Param]
      exact h'.1
    · rw [l1Lin_apply, ← sum_col1_K5Param]
      exact h'.2
  · intro hp
    refine ⟨?_, ?_⟩
    · -- `K5Param p ∈ K₅`.
      exact ⟨p, rfl⟩
    · intro t ht
      have h' := hp t ht
      constructor
      · rw [sum_col0_K5Param, ← l0Lin_apply]
        exact h'.1
      · rw [sum_col1_K5Param, ← l1Lin_apply]
        exact h'.2



/-! ## Linear equivalence `E_τ ≃ etauParam τ` -/

/-- The linear map from parameter space `etauParam τ` to `E_τ` induced by
`K5Param`. -/
noncomputable def paramToEtauLin (tau : Submodule K (Vec7 K)) :
    etauParam (K := K) tau →ₗ[K] Etau K tau where
  toFun p := ⟨K5Param K p.1,
    (K5Param_mem_Etau_iff (K := K) tau p.1).mpr p.2⟩
  map_add' p q := by
    apply Subtype.ext
    change K5Param K (p.1 + q.1) = K5Param K p.1 + K5Param K q.1
    exact congrArg (fun x : K5 K => (x : Mat72 K))
      (map_add (k5Equiv (K := K)) p.1 q.1)
  map_smul' c p := by
    apply Subtype.ext
    change K5Param K (c • p.1) = c • K5Param K p.1
    exact congrArg (fun x : K5 K => (x : Mat72 K))
      (map_smul (k5Equiv (K := K)) c p.1)

lemma paramToEtauLin_injective (tau : Submodule K (Vec7 K)) :
    Function.Injective (paramToEtauLin (K := K) tau) := by
  intro p q hpq
  have hval := congrArg Subtype.val hpq
  change K5Param K p.1 = K5Param K q.1 at hval
  have hp : k5Equiv (K := K) p.1 = k5Equiv (K := K) q.1 := by
    apply Subtype.ext
    simpa [k5Equiv_apply] using hval
  have hpq' : p.1 = q.1 := (k5Equiv (K := K)).injective hp
  exact Subtype.ext hpq'

lemma paramToEtauLin_surjective (tau : Submodule K (Vec7 K)) :
    Function.Surjective (paramToEtauLin (K := K) tau) := by
  intro M
  let A : K5 K := ⟨M.1, M.2.1⟩
  let p : ParamSpace K := (k5Equiv (K := K)).symm A
  have hpA : k5Equiv (K := K) p = A :=
    (k5Equiv (K := K)).apply_symm_apply A
  have hval : K5Param K p = M.1 := by
    have h := congrArg (fun x : K5 K => (x : Mat72 K)) hpA
    simpa [k5Equiv_apply] using h
  have hmem : K5Param K p ∈ Etau K tau := by
    rw [hval]
    exact M.2
  have hp : p ∈ etauParam (K := K) tau :=
    (K5Param_mem_Etau_iff (K := K) tau p).mp hmem
  refine ⟨⟨p, hp⟩, ?_⟩
  apply Subtype.ext
  exact hval

/-- `E_τ` and its parameter description are linearly equivalent. -/
noncomputable def etauEquiv (tau : Submodule K (Vec7 K)) :
    etauParam (K := K) tau ≃ₗ[K] Etau K tau :=
  LinearEquiv.ofBijective (paramToEtauLin (K := K) tau)
    ⟨paramToEtauLin_injective (K := K) tau,
      paramToEtauLin_surjective (K := K) tau⟩

lemma finrank_Etau_eq_etauParam (tau : Submodule K (Vec7 K)) :
    Module.finrank K (Etau K tau) = Module.finrank K (etauParam (K := K) tau) :=
  (LinearEquiv.finrank_eq (etauEquiv (K := K) tau)).symm

/-! ## The constraint subspace in the dual of `K⁹` -/

/-- The linear map `t ↦ L₀(t)` from `τ` to the dual of parameter space. -/
noncomputable def l0Tau (tau : Submodule K (Vec7 K)) :
    tau →ₗ[K] Module.Dual K (ParamSpace K) where
  toFun t := l0Lin t.1
  map_add' t u := l0Lin_add t.1 u.1
  map_smul' c t := l0Lin_smul c t.1

/-- The linear map `t ↦ L₁(t)` from `τ` to the dual of parameter space. -/
noncomputable def l1Tau (tau : Submodule K (Vec7 K)) :
    tau →ₗ[K] Module.Dual K (ParamSpace K) where
  toFun t := l1Lin t.1
  map_add' t u := l1Lin_add t.1 u.1
  map_smul' c t := l1Lin_smul c t.1

/-- The subspace of the dual of parameter space spanned by all forms `L₀(t)`
and `L₁(t)` with `t ∈ τ`. -/
noncomputable def constraintSubspace (tau : Submodule K (Vec7 K)) :
    Submodule K (Module.Dual K (ParamSpace K)) :=
  LinearMap.range (l0Tau (K := K) tau) ⊔ LinearMap.range (l1Tau (K := K) tau)

lemma l0Lin_mem_constraintSubspace {tau : Submodule K (Vec7 K)}
    {t : Vec7 K} (ht : t ∈ tau) :
    l0Lin t ∈ constraintSubspace (K := K) tau := by
  apply Submodule.mem_sup_left
  exact LinearMap.mem_range.mpr ⟨⟨t, ht⟩, rfl⟩

lemma l1Lin_mem_constraintSubspace {tau : Submodule K (Vec7 K)}
    {t : Vec7 K} (ht : t ∈ tau) :
    l1Lin t ∈ constraintSubspace (K := K) tau := by
  apply Submodule.mem_sup_right
  exact LinearMap.mem_range.mpr ⟨⟨t, ht⟩, rfl⟩

/-- The parameter space `etauParam τ` is the dual coannihilator of the
constraint subspace. -/
lemma etauParam_eq_dualCoannihilator (tau : Submodule K (Vec7 K)) :
    etauParam (K := K) tau = (constraintSubspace (K := K) tau).dualCoannihilator := by
  ext p
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro hp f hf
    rw [constraintSubspace, Submodule.mem_sup] at hf
    obtain ⟨f0, hf0, f1, hf1, rfl⟩ := hf
    obtain ⟨t0, rfl⟩ := LinearMap.mem_range.mp hf0
    obtain ⟨t1, rfl⟩ := LinearMap.mem_range.mp hf1
    change l0Lin t0.1 p + l1Lin t1.1 p = 0
    have h0 : l0Lin t0.1 p = 0 := (hp t0.1 t0.2).1
    have h1 : l1Lin t1.1 p = 0 := (hp t1.1 t1.2).2
    rw [h0, h1, add_zero]
  · intro h t ht
    constructor
    · exact h (l0Lin t) (l0Lin_mem_constraintSubspace ht)
    · exact h (l1Lin t) (l1Lin_mem_constraintSubspace ht)

lemma finrank_etauParam (tau : Submodule K (Vec7 K)) :
    Module.finrank K (etauParam (K := K) tau) =
      9 - Module.finrank K (constraintSubspace (K := K) tau) := by
  rw [etauParam_eq_dualCoannihilator]
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (K := K) (V := ParamSpace K) (constraintSubspace (K := K) tau)
  have h9 : Module.finrank K (ParamSpace K) = 9 := by
    simp [ParamSpace]
  lia


/-! ## Elementary properties of `L₀` and `L₁` -/

lemma l0Lin_eq_zero_iff (t : Vec7 K) :
    l0Lin t = 0 ↔ t 2 = 0 ∧ t 3 = 0 ∧ t 5 = 0 ∧ t 6 = 0 := by
  constructor
  · intro h
    have h0 := LinearMap.congr_fun h (Pi.single 0 (1 : K))
    have h1 := LinearMap.congr_fun h (Pi.single 1 (1 : K))
    have h2 := LinearMap.congr_fun h (Pi.single 2 (1 : K))
    have h3 := LinearMap.congr_fun h (Pi.single 3 (1 : K))
    simp [l0Lin_apply, l0Coeff] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h2, h3, h5, h6⟩
    apply LinearMap.ext
    intro p
    simp [l0Lin_apply, l0Coeff, h2, h3, h5, h6]

lemma l0_l1_joint_zero (t : Vec7 K) (h0 : l0Lin t = 0) (h1 : l1Lin t = 0) :
    t = 0 := by
  obtain ⟨h2, h3, h5, h6⟩ := (l0Lin_eq_zero_iff t).mp h0
  have e4 := LinearMap.congr_fun h1 (Pi.single 4 (1 : K))
  have e5 := LinearMap.congr_fun h1 (Pi.single 5 (1 : K))
  have e8 := LinearMap.congr_fun h1 (Pi.single 8 (1 : K))
  simp [l1Lin_apply, l1Coeff] at e4 e5 e8
  -- `e4 : t 0 = 0`, `e5 : t 1 = 0`, `e8 : t 4 = 0`
  funext i
  fin_cases i <;> simp [h2, h3, h5, h6, e4, e5, e8]

lemma l1Lin_ne_zero_of_ne_zero {t : Vec7 K} (ht : t ≠ 0)
    (h0 : l0Lin t = 0) : l1Lin t ≠ 0 := by
  intro h1
  exact ht (l0_l1_joint_zero t h0 h1)

/-- If `L₀(t)` is nonzero, then `L₀(t)` and `L₁(t)` are linearly
independent linear forms. -/
lemma l0Lin_l1Lin_indep (t : Vec7 K) (hL0 : l0Lin t ≠ 0) :
    ∀ a b : K, a • l0Lin t + b • l1Lin t = 0 → a = 0 ∧ b = 0 := by
  intro a b h
  have heval : ∀ p : ParamSpace K, a * l0Lin t p + b * l1Lin t p = 0 := by
    intro p
    have hp := LinearMap.congr_fun h p
    simpa using hp
  by_cases hb : b = 0
  · subst hb
    refine ⟨?_, rfl⟩
    by_contra ha
    have hlin : a • l0Lin t = 0 := by simpa using h
    have hzero : l0Lin t = 0 := by
      calc l0Lin t = a⁻¹ • (a • l0Lin t) := by
            rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        _ = a⁻¹ • (0 : Module.Dual K (ParamSpace K)) := by rw [hlin]
        _ = 0 := smul_zero _
    exact hL0 hzero
  · -- `b ≠ 0` leads to `t = 0`, contradicting `L₀(t) ≠ 0`.
    have ht0 : t 0 = 0 := by
      have e := heval (Pi.single 4 (1 : K))
      simp [l0Lin_apply, l1Lin_apply, l0Coeff, l1Coeff] at e
      exact e.resolve_left hb
    have ht1 : t 1 = 0 := by
      have e := heval (Pi.single 5 (1 : K))
      simp [l0Lin_apply, l1Lin_apply, l0Coeff, l1Coeff] at e
      exact e.resolve_left hb
    have ht2 : t 2 = 0 := by
      have e := heval (Pi.single 6 (1 : K))
      simp [l0Lin_apply, l1Lin_apply, l0Coeff, l1Coeff] at e
      exact e.resolve_left hb
    have ht3 : t 3 = 0 := by
      have e := heval (Pi.single 7 (1 : K))
      simp [l0Lin_apply, l1Lin_apply, l0Coeff, l1Coeff] at e
      exact e.resolve_left hb
    have ht4 : t 4 = 0 := by
      have e := heval (Pi.single 8 (1 : K))
      simp [l0Lin_apply, l1Lin_apply, l0Coeff, l1Coeff] at e
      exact e.resolve_left hb
    have ht5 : t 5 = 0 := by
      have e := heval (Pi.single 0 (1 : K))
      simp [l0Lin_apply, l1Lin_apply, l0Coeff, l1Coeff, ht2] at e
      exact e.resolve_left hb
    have ht6 : t 6 = 0 := by
      have e := heval (Pi.single 1 (1 : K))
      simp [l0Lin_apply, l1Lin_apply, l0Coeff, l1Coeff, ht3] at e
      exact e.resolve_left hb
    have hl0 : l0Lin t = 0 := (l0Lin_eq_zero_iff t).mpr ⟨ht2, ht3, ht5, ht6⟩
    exact absurd hl0 hL0

/-! ## Dimensions of the constraint subspace -/

lemma constraintSubspace_ne_bot {tau : Submodule K (Vec7 K)} (htau : tau ≠ ⊥) :
    constraintSubspace (K := K) tau ≠ ⊥ := by
  obtain ⟨t, ht, htne⟩ := (Submodule.ne_bot_iff tau).mp htau
  by_cases h0 : l0Lin t = 0
  · have h1 : l1Lin t ≠ 0 := l1Lin_ne_zero_of_ne_zero htne h0
    intro hbot
    have hmem : l1Lin t ∈ constraintSubspace (K := K) tau :=
      l1Lin_mem_constraintSubspace ht
    rw [hbot, Submodule.mem_bot] at hmem
    exact h1 hmem
  · intro hbot
    have hmem : l0Lin t ∈ constraintSubspace (K := K) tau :=
      l0Lin_mem_constraintSubspace ht
    rw [hbot, Submodule.mem_bot] at hmem
    exact h0 hmem

lemma one_le_finrank_constraintSubspace {tau : Submodule K (Vec7 K)}
    (htau : tau ≠ ⊥) :
    1 ≤ Module.finrank K (constraintSubspace (K := K) tau) := by
  have hne := constraintSubspace_ne_bot (K := K) htau
  by_contra hlt
  have h0 : Module.finrank K (constraintSubspace (K := K) tau) = 0 := by lia
  exact hne ((Submodule.finrank_eq_zero).mp h0)

/-- Two linearly independent linear forms inside a subspace force dimension
at least two. -/
lemma two_le_finrank_of_pair {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E]
    {W : Submodule K (Module.Dual K E)} {f g : Module.Dual K E}
    (hf : f ∈ W) (hg : g ∈ W)
    (hind : ∀ a b : K, a • f + b • g = 0 → a = 0 ∧ b = 0) :
    2 ≤ Module.finrank K W := by
  let F : Fin 2 → Module.Dual K E := ![f, g]
  have hF : ∀ i : Fin 2, F i ∈ W := by
    intro i
    fin_cases i
    · simpa [F] using hf
    · simpa [F] using hg
  have hli : LinearIndependent K F := by
    rw [linearIndependent_fin2]
    constructor
    · intro hg0
      have hg' : g = 0 := by simpa [F] using hg0
      have hrel : (0 : K) • f + (1 : K) • g = 0 := by
        rw [hg']
        simp only [smul_zero, add_zero, zero_smul]
      exact absurd (hind 0 1 hrel).2 one_ne_zero
    · intro a ha
      have ha' : a • g = f := by simpa [F] using ha
      have hrel : (1 : K) • f + (-a) • g = 0 := by
        rw [one_smul, ← ha', ← add_smul, add_neg_cancel, zero_smul]
      exact absurd (hind 1 (-a) hrel).1 one_ne_zero
  have hspan : Submodule.span K (Set.range F) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hF i
  have hcard := finrank_span_eq_card hli
  have hdimspan : Module.finrank K (Submodule.span K (Set.range F)) = 2 := by
    simpa [F] using hcard
  have hle := Submodule.finrank_mono hspan
  lia

lemma constraintSubspace_finrank_ge_two_of_two_le_finrank_tau
    {tau : Submodule K (Vec7 K)} (htau : 2 ≤ Module.finrank K tau) :
    2 ≤ Module.finrank K (constraintSubspace (K := K) tau) := by
  by_cases hL0 : ∃ t : Vec7 K, t ∈ tau ∧ l0Lin t ≠ 0
  · obtain ⟨t, ht, ht0⟩ := hL0
    exact two_le_finrank_of_pair
      (l0Lin_mem_constraintSubspace ht) (l1Lin_mem_constraintSubspace ht)
      (l0Lin_l1Lin_indep t ht0)
  · push_neg at hL0
    -- All `L₀(t)` vanish on `τ`; then `L₁` is injective on `τ` and its range
    -- has dimension `dim τ ≥ 2`.
    have hrange0 : LinearMap.range (l0Tau (K := K) tau) = ⊥ := by
      apply le_antisymm _ bot_le
      intro f hf
      rw [LinearMap.mem_range] at hf
      obtain ⟨t, rfl⟩ := hf
      rw [Submodule.mem_bot]
      exact hL0 t.1 t.2
    have hinj : Function.Injective (l1Tau (K := K) tau) := by
      intro t u htu
      apply Subtype.ext
      have hmem : t.1 - u.1 ∈ tau := tau.sub_mem t.2 u.2
      have h0 : l0Lin (t.1 - u.1) = 0 := hL0 (t.1 - u.1) hmem
      have h1 : l1Lin (t.1 - u.1) = 0 := by
        change l1Tau (K := K) tau (t - u) = 0
        have hsub := map_sub (l1Tau (K := K) tau) t u
        rw [hsub, htu, sub_self]
      have hzero := l0_l1_joint_zero (t.1 - u.1) h0 h1
      exact sub_eq_zero.mp hzero
    have hrange : constraintSubspace (K := K) tau = LinearMap.range (l1Tau (K := K) tau) := by
      rw [constraintSubspace, hrange0, bot_sup_eq]
    rw [hrange, LinearMap.finrank_range_of_inj hinj]
    simpa using htau


/-! ## Dimension bounds and the exceptional case for `E_τ` -/

lemma finrank_dual_paramSpace :
    Module.finrank K (Module.Dual K (ParamSpace K)) = 9 := by
  rw [Subspace.dual_finrank_eq]
  simp [ParamSpace]

lemma finrank_constraintSubspace_le_nine (tau : Submodule K (Vec7 K)) :
    Module.finrank K (constraintSubspace (K := K) tau) ≤ 9 := by
  have h := Submodule.finrank_le (constraintSubspace (K := K) tau)
  rw [finrank_dual_paramSpace] at h
  exact h

lemma etau_finrank_le_eight {tau : Submodule K (Vec7 K)} (htau : tau ≠ ⊥) :
    Module.finrank K (Etau K tau) ≤ 8 := by
  rw [finrank_Etau_eq_etauParam, finrank_etauParam]
  have h1 := one_le_finrank_constraintSubspace (K := K) htau
  have hle := finrank_constraintSubspace_le_nine (K := K) tau
  lia

/-- If `E_τ` has dimension `8`, then `τ` is a line spanned by a vector
`t` with `t₂ = t₃ = t₅ = t₆ = 0`. -/
lemma etau_finrank_eq_eight_imp {tau : Submodule K (Vec7 K)} (htau : tau ≠ ⊥)
    (h8 : Module.finrank K (Etau K tau) = 8) :
    ∃ t : Vec7 K, t ≠ 0 ∧ tau = Submodule.span K {t} ∧
      t 2 = 0 ∧ t 3 = 0 ∧ t 5 = 0 ∧ t 6 = 0 := by
  have hp8 : Module.finrank K (etauParam (K := K) tau) = 8 := by
    rw [← finrank_Etau_eq_etauParam]
    exact h8
  have hS : Module.finrank K (constraintSubspace (K := K) tau) = 1 := by
    rw [finrank_etauParam] at hp8
    have hle := finrank_constraintSubspace_le_nine (K := K) tau
    have h1 := one_le_finrank_constraintSubspace (K := K) htau
    lia
  have hL0zero : ∀ t : Vec7 K, t ∈ tau → l0Lin t = 0 := by
    intro t ht
    by_contra hne
    have h2 := two_le_finrank_of_pair
      (l0Lin_mem_constraintSubspace ht) (l1Lin_mem_constraintSubspace ht)
      (l0Lin_l1Lin_indep t hne)
    lia
  have hrange0 : LinearMap.range (l0Tau (K := K) tau) = ⊥ := by
    apply le_antisymm _ bot_le
    intro f hf
    rw [LinearMap.mem_range] at hf
    obtain ⟨t, rfl⟩ := hf
    rw [Submodule.mem_bot]
    exact hL0zero t.1 t.2
  have hinj : Function.Injective (l1Tau (K := K) tau) := by
    intro t u htu
    apply Subtype.ext
    have hmem : t.1 - u.1 ∈ tau := tau.sub_mem t.2 u.2
    have h0 : l0Lin (t.1 - u.1) = 0 := hL0zero (t.1 - u.1) hmem
    have h1 : l1Lin (t.1 - u.1) = 0 := by
      change l1Tau (K := K) tau (t - u) = 0
      have hsub := map_sub (l1Tau (K := K) tau) t u
      rw [hsub, htu, sub_self]
    have hzero := l0_l1_joint_zero (t.1 - u.1) h0 h1
    exact sub_eq_zero.mp hzero
  have hrange : constraintSubspace (K := K) tau = LinearMap.range (l1Tau (K := K) tau) := by
    rw [constraintSubspace, hrange0, bot_sup_eq]
  have htau1 : Module.finrank K tau = 1 := by
    have hfin := LinearMap.finrank_range_of_inj hinj
    rw [← hrange, hS] at hfin
    exact hfin.symm
  obtain ⟨t, ht, htne⟩ := (Submodule.ne_bot_iff tau).mp htau
  refine ⟨t, htne, ?_, ?_⟩
  · -- `τ` has dimension `1` and contains the nonzero vector `t`.
    exact eq_span_singleton_of_mem_of_finrank_eq_one htau1 ht htne
  · have h0 : l0Lin t = 0 := hL0zero t ht
    exact (l0Lin_eq_zero_iff t).mp h0

/-- In the exceptional case, `E_τ` is cut out inside `K₅` by the single
linear equation `t₀ M₀₁ + t₁ M₁₁ + t₄ M₄₁ = 0`. -/
lemma etau_mem_iff_exceptional {tau : Submodule K (Vec7 K)} {t : Vec7 K}
    (htau : tau = Submodule.span K {t})
    (h2 : t 2 = 0) (h3 : t 3 = 0) (h5 : t 5 = 0) (h6 : t 6 = 0)
    (M : Mat72 K) :
    M ∈ Etau K tau ↔
      M ∈ K5 K ∧ t 0 * M 0 1 + t 1 * M 1 1 + t 4 * M 4 1 = 0 := by
  constructor
  · intro hM
    refine ⟨hM.1, ?_⟩
    have hsum := (hM.2 t (by rw [htau]; exact Submodule.subset_span (Set.mem_singleton t))).2
    simpa [Fin.sum_univ_seven, h2, h3, h5, h6] using hsum
  · rintro ⟨hM5, hform⟩
    have hz := (mem_K5_iff_entries (K := K) M).mp hM5
    refine ⟨hM5, ?_⟩
    intro s hs
    rw [htau] at hs
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
    constructor
    · -- First column constraint is automatic because `M ∈ K₅` and the
      -- coefficients `t₂,t₃,t₅,t₆` vanish.
      have hzero : (∑ i : Fin 7, t i * M i 0) = 0 := by
        simp [Fin.sum_univ_seven, h2, h3, h5, h6, hz.1, hz.2.1, hz.2.2.1]
      have hc : (∑ i : Fin 7, (c • t) i * M i 0) = c * ∑ i : Fin 7, t i * M i 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hc, hzero, mul_zero]
    · have hc : (∑ i : Fin 7, (c • t) i * M i 1) = c * ∑ i : Fin 7, t i * M i 1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have ht0 : (∑ i : Fin 7, t i * M i 1) =
          t 0 * M 0 1 + t 1 * M 1 1 + t 4 * M 4 1 := by
        simp [Fin.sum_univ_seven, h2, h3, h5, h6]
      rw [hc, ht0, hform, mul_zero]


/-! ## Rank-one matrices span `E_τ` in the exceptional case -/

/-- A parameter vector supported on the last five coordinates (so that its
first four coordinates vanish) gives a rank-one matrix in `K₅`: its first
column is zero. -/
lemma isRankOne_K5Param_of_first_four_zero (q : ParamSpace K)
    (h0 : q 0 = 0) (h1 : q 1 = 0) (h2 : q 2 = 0) (h3 : q 3 = 0) :
    IsRankOne K (K5Param K q) := by
  refine ⟨fun i : Fin 7 => ![
      q 4, q 5, q 6, q 7, q 8, 0, 0] i,
    fun j : Fin 2 => if j.val = 0 then (0 : K) else 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K5Param, h0, h1, h2, h3]

/-- The four rank-one matrices of `K₅` supported on column `0` or coming from
the `a`- and `b`-directions are rank-one. -/
lemma k5RankOne_isRankOne_of_mem {r : Fin 9}
    (hr : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) :
    IsRankOne K (k5RankOne (K := K) r) := by
  rcases hr with rfl | rfl | rfl | rfl
  · -- `r = 5`: single entry at `(5,0)`
    refine ⟨Pi.single 5 (1 : K), Pi.single 0 (1 : K), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k5RankOne, K5Param, k5ParamVec]
  · -- `r = 6`: single entry at `(6,0)`
    refine ⟨Pi.single 6 (1 : K), Pi.single 0 (1 : K), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k5RankOne, K5Param, k5ParamVec]
  · -- `r = 7`: columns both equal to `e₂ - e₅`
    refine ⟨fun i : Fin 7 => (if i.val = 2 then (1 : K) else 0) -
        (if i.val = 5 then (1 : K) else 0),
      fun _ : Fin 2 => (1 : K), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k5RankOne, K5Param, k5ParamVec]
  · -- `r = 8`: columns both equal to `e₃ - e₆`
    refine ⟨fun i : Fin 7 => (if i.val = 3 then (1 : K) else 0) -
        (if i.val = 6 then (1 : K) else 0),
      fun _ : Fin 2 => (1 : K), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k5RankOne, K5Param, k5ParamVec]

lemma k5RankOne_mem_Etau_of_exceptional {tau : Submodule K (Vec7 K)} {t : Vec7 K}
    (htau : tau = Submodule.span K {t})
    (h2 : t 2 = 0) (h3 : t 3 = 0) (h5 : t 5 = 0) (h6 : t 6 = 0)
    {r : Fin 9} (hr : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) :
    k5RankOne (K := K) r ∈ Etau K tau := by
  rw [etau_mem_iff_exceptional htau h2 h3 h5 h6]
  refine ⟨k5RankOne_mem (K := K) r, ?_⟩
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp [k5RankOne, K5Param, k5ParamVec]

/-- In the exceptional case, the rank-one matrices of `E_τ` span `E_τ`. -/
lemma span_rankOne_Etau_of_exceptional {tau : Submodule K (Vec7 K)} {t : Vec7 K}
    (htau : tau = Submodule.span K {t})
    (h2 : t 2 = 0) (h3 : t 3 = 0) (h5 : t 5 = 0) (h6 : t 6 = 0) :
    Submodule.span K {M : Mat72 K | M ∈ Etau K tau ∧ IsRankOne K M} =
      Etau K tau := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro M ⟨hM, -⟩
    exact hM
  · intro M hM
    rw [etau_mem_iff_exceptional htau h2 h3 h5 h6 M] at hM
    obtain ⟨hM5, hform⟩ := hM
    -- Write `M = K5Param p` with parameter vector `p`.
    let p : ParamSpace K := K5Inv K M
    have hval : K5Param K p = M := by
      obtain ⟨q, hq⟩ := hM5
      have hp : p = q := by
        change K5Inv K M = q
        rw [← hq]
        simpa [K5ParamLin] using K5Inv_K5Param (K := K) q
      rw [← hq, hp]
      rfl
    have hconstraint : t 0 * p 4 + t 1 * p 5 + t 4 * p 8 = 0 := by
      have h := hform
      rw [← hval] at h
      simpa [K5Param] using h
    -- The `U`-type part of the parameter vector (first four coordinates zero).
    let q : ParamSpace K := fun i =>
      match i.val with
      | 0 => 0
      | 1 => 0
      | 2 => 0
      | 3 => 0
      | 4 => p 4
      | 5 => p 5
      | 6 => p 6 - p 0
      | 7 => p 7 - p 1
      | _ => p 8
    have hq0 : q 0 = 0 := rfl
    have hq1 : q 1 = 0 := rfl
    have hq2 : q 2 = 0 := rfl
    have hq3 : q 3 = 0 := rfl
    have hqconstraint : t 0 * q 4 + t 1 * q 5 + t 4 * q 8 = 0 := by
      simpa [q] using hconstraint
    have hQrank : IsRankOne K (K5Param K q) :=
      isRankOne_K5Param_of_first_four_zero q hq0 hq1 hq2 hq3
    have hQmem : K5Param K q ∈ Etau K tau := by
      rw [etau_mem_iff_exceptional htau h2 h3 h5 h6]
      refine ⟨?_, ?_⟩
      · exact ⟨q, rfl⟩
      · simpa [K5Param] using hqconstraint
    have hQspan : K5Param K q ∈
        Submodule.span K {M : Mat72 K | M ∈ Etau K tau ∧ IsRankOne K M} :=
      Submodule.subset_span ⟨hQmem, hQrank⟩
    have h5mem := k5RankOne_mem_Etau_of_exceptional htau h2 h3 h5 h6
      (r := 5) (Or.inl rfl)
    have h6mem := k5RankOne_mem_Etau_of_exceptional htau h2 h3 h5 h6
      (r := 6) (Or.inr (Or.inl rfl))
    have h7mem := k5RankOne_mem_Etau_of_exceptional htau h2 h3 h5 h6
      (r := 7) (Or.inr (Or.inr (Or.inl rfl)))
    have h8mem := k5RankOne_mem_Etau_of_exceptional htau h2 h3 h5 h6
      (r := 8) (Or.inr (Or.inr (Or.inr rfl)))
    have h5rank := k5RankOne_isRankOne_of_mem (K := K) (r := 5)
      (Or.inl rfl)
    have h6rank := k5RankOne_isRankOne_of_mem (K := K) (r := 6)
      (Or.inr (Or.inl rfl))
    have h7rank := k5RankOne_isRankOne_of_mem (K := K) (r := 7)
      (Or.inr (Or.inr (Or.inl rfl)))
    have h8rank := k5RankOne_isRankOne_of_mem (K := K) (r := 8)
      (Or.inr (Or.inr (Or.inr rfl)))
    have h5span : k5RankOne (K := K) 5 ∈
        Submodule.span K {M : Mat72 K | M ∈ Etau K tau ∧ IsRankOne K M} :=
      Submodule.subset_span ⟨h5mem, h5rank⟩
    have h6span : k5RankOne (K := K) 6 ∈
        Submodule.span K {M : Mat72 K | M ∈ Etau K tau ∧ IsRankOne K M} :=
      Submodule.subset_span ⟨h6mem, h6rank⟩
    have h7span : k5RankOne (K := K) 7 ∈
        Submodule.span K {M : Mat72 K | M ∈ Etau K tau ∧ IsRankOne K M} :=
      Submodule.subset_span ⟨h7mem, h7rank⟩
    have h8span : k5RankOne (K := K) 8 ∈
        Submodule.span K {M : Mat72 K | M ∈ Etau K tau ∧ IsRankOne K M} :=
      Submodule.subset_span ⟨h8mem, h8rank⟩
    -- Parameter expansion of `p`.
    have hpdecomp : p = q + p 0 • k5ParamVec (K := K) 7 +
        p 1 • k5ParamVec (K := K) 8 +
        (p 2 + p 0) • k5ParamVec (K := K) 5 +
        (p 3 + p 1) • k5ParamVec (K := K) 6 := by
      funext i
      fin_cases i <;>
        simp [q, k5ParamVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    have hMdecomp : M = K5Param K q + p 0 • k5RankOne (K := K) 7 +
        p 1 • k5RankOne (K := K) 8 +
        (p 2 + p 0) • k5RankOne (K := K) 5 +
        (p 3 + p 1) • k5RankOne (K := K) 6 := by
      rw [← hval]
      have h := congrArg (K5ParamLin K) hpdecomp
      simpa [K5ParamLin_apply, k5RankOne, map_add, map_smul] using h
    rw [hMdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ hQspan
        (Submodule.smul_mem _ _ h7span))
        (Submodule.smul_mem _ _ h8span))
        (Submodule.smul_mem _ _ h5span))
        (Submodule.smul_mem _ _ h6span)


/-- Lemma `lem:Etau` of the paper. -/
theorem lem_Etau : lem_Etau_statement (K := K) := by
  intro tau htau
  refine ⟨etau_finrank_le_eight (K := K) htau, ?_, ?_⟩
  · intro h8
    obtain ⟨t, htne, htau_span, h2, h3, h5, h6⟩ :=
      etau_finrank_eq_eight_imp (K := K) htau h8
    refine ⟨t, htne, htau_span, h2, h3, h5, h6, ?_⟩
    exact etau_mem_iff_exceptional (K := K) htau_span h2 h3 h5 h6
  · intro h8
    obtain ⟨t, htne, htau_span, h2, h3, h5, h6⟩ :=
      etau_finrank_eq_eight_imp (K := K) htau h8
    exact span_rankOne_Etau_of_exceptional (K := K) htau_span h2 h3 h5 h6

end ZpdAffine.A5
