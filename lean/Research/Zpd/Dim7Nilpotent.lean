import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# Nilpotent seven-dimensional algebras: trilinear form reduction

This file formalizes the linear-algebra core of the proof of
`lem:nilpotent-model` in `zpd-affine-rank-dim7.tex` (equations (3.9)--(3.13)).
It works with a two-dimensional coordinate space `V2 K = Fin 2 → K`, covectors
`V2 K →ₗ[K] K`, and trilinear forms `V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K`.

The main results are:
* `pure_tensor_of_factorizations`: a nonzero trilinear form whose left and
  right contraction images have dimension at most one is a pure tensor
  `m ⊗ n ⊗ l`.
* `pure_tensor_classification`: every pure tensor with nonzero factors is
  equivalent under `GL(V)` and a nonzero overall scalar to exactly one of the
  five canonical forms `formAll`, `formMN`, `formML`, `formNL`, `formDist`,
  selected by the equality pattern of the projective points `[m],[n],[l]`.
-/

namespace ZpdDim7Nil

variable {K : Type*} [Field K]

/-- The two-dimensional coordinate space used in the trilinear model. -/
abbrev V2 (K : Type*) := Fin 2 → K

/-- The first coordinate covector on `V2 K`. -/
def e0c : V2 K →ₗ[K] K := LinearMap.proj 0

/-- The second coordinate covector on `V2 K`. -/
def e1c : V2 K →ₗ[K] K := LinearMap.proj 1

/-- The bilinear tensor product `n ⊗ l` of two covectors, as a map
`V →ₗ V →ₗ K`. -/
def pure2 (n l : V2 K →ₗ[K] K) : V2 K →ₗ[K] V2 K →ₗ[K] K :=
  (LinearMap.toSpanSingleton K (V2 K →ₗ[K] K) l).comp n

/-- The pure trilinear tensor `m ⊗ n ⊗ l`. -/
def pure3 (m n l : V2 K →ₗ[K] K) :
    V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K :=
  (LinearMap.toSpanSingleton K (V2 K →ₗ[K] V2 K →ₗ[K] K) (pure2 n l)).comp m

@[simp] lemma pure2_apply (n l : V2 K →ₗ[K] K) (v w : V2 K) :
    pure2 n l v w = n v * l w := by
  simp only [pure2, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
    LinearMap.smul_apply, smul_eq_mul]

@[simp] lemma pure3_apply (m n l : V2 K →ₗ[K] K) (u v w : V2 K) :
    pure3 m n l u v w = m u * n v * l w := by
  simp only [pure3, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
    LinearMap.smul_apply, smul_eq_mul, pure2_apply]
  ring

/-- Projective equality of two covectors: one is a nonzero scalar multiple of
the other. -/
def PropEq (m n : V2 K →ₗ[K] K) : Prop :=
  ∃ a : K, a ≠ 0 ∧ m = a • n

lemma PropEq.symm {m n : V2 K →ₗ[K] K} (h : PropEq m n) : PropEq n m := by
  obtain ⟨a, ha, hm⟩ := h
  refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
  apply LinearMap.ext
  intro v
  have hv : m v = a * n v := by
    have h' := congrArg (fun f : V2 K →ₗ[K] K => f v) hm
    simpa only [LinearMap.smul_apply, smul_eq_mul] using h'
  calc
    n v = (a⁻¹ * a) * n v := by rw [inv_mul_cancel₀ ha, one_mul]
    _ = a⁻¹ * (a * n v) := by ring
    _ = a⁻¹ * m v := by rw [hv]
    _ = (a⁻¹ • m) v := by simp only [LinearMap.smul_apply, smul_eq_mul]

lemma PropEq.trans {m n l : V2 K →ₗ[K] K} (h1 : PropEq m n) (h2 : PropEq n l) :
    PropEq m l := by
  obtain ⟨a, ha, hm⟩ := h1
  obtain ⟨b, hb, hn⟩ := h2
  refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
  rw [hm, hn, smul_smul]

lemma PropEq.of_scale_left {a : K} (ha : a ≠ 0) {m n : V2 K →ₗ[K] K}
    (h : PropEq (a • m) n) : PropEq m n := by
  obtain ⟨b, hb, hbm⟩ := h
  refine ⟨a⁻¹ * b, mul_ne_zero (inv_ne_zero ha) hb, ?_⟩
  calc
    m = a⁻¹ • (a • m) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    _ = a⁻¹ • (b • n) := by rw [hbm]
    _ = (a⁻¹ * b) • n := by rw [smul_smul]

lemma PropEq.of_scale_right {a : K} (ha : a ≠ 0) {m n : V2 K →ₗ[K] K}
    (h : PropEq m (a • n)) : PropEq m n := by
  have h' : PropEq (a • n) n := ⟨a, ha, rfl⟩
  exact h.trans h'

lemma exists_apply_ne_zero {f : V2 K →ₗ[K] K} (hf : f ≠ 0) :
    ∃ v : V2 K, f v ≠ 0 := by
  by_contra h
  apply hf
  apply LinearMap.ext
  intro v
  by_contra hv
  exact h ⟨v, hv⟩

/-- Coordinates of a pair of covectors `m,n`, as a linear endomorphism of
`V2 K`. -/
def coordMap (m n : V2 K →ₗ[K] K) : V2 K →ₗ[K] V2 K :=
  LinearMap.pi ![m, n]

lemma coordMap_apply (m n : V2 K →ₗ[K] K) (v : V2 K) :
    coordMap m n v = ![m v, n v] := by
  funext i
  fin_cases i <;> rfl

@[simp] lemma coordMap_zero (m n : V2 K →ₗ[K] K) (v : V2 K) :
    coordMap m n v 0 = m v := by
  rw [coordMap_apply]
  rfl

@[simp] lemma coordMap_one (m n : V2 K →ₗ[K] K) (v : V2 K) :
    coordMap m n v 1 = n v := by
  rw [coordMap_apply]
  rfl

lemma linearIndependent_pair_of_not_PropEq {m n : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (h : ¬ PropEq m n) :
    LinearIndependent K ![m, n] := by
  rw [LinearIndependent.pair_iff' hm]
  intro a ha
  by_cases ha0 : a = 0
  · rw [ha0, zero_smul] at ha
    exact hn ha.symm
  · apply h
    refine ⟨a⁻¹, inv_ne_zero ha0, ?_⟩
    have h' : a • m = n := ha
    apply LinearMap.ext
    intro v
    have hv := congrArg (fun f : V2 K →ₗ[K] K => f v) h'
    simp only [LinearMap.smul_apply, smul_eq_mul] at hv
    calc
      m v = (a⁻¹ * a) * m v := by rw [inv_mul_cancel₀ ha0, one_mul]
      _ = a⁻¹ * (a * m v) := by ring
      _ = a⁻¹ * (n v) := by rw [hv]
      _ = (a⁻¹ • n) v := by simp only [LinearMap.smul_apply, smul_eq_mul]

lemma coordMap_injective_of_independent {m n : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (h : ¬ PropEq m n) :
    Function.Injective (coordMap m n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hlin := linearIndependent_pair_of_not_PropEq hm hn h
  have hcard : Fintype.card (Fin 2) = Module.finrank K (Module.Dual K (V2 K)) := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
    norm_num
  have hspan : Submodule.span K (Set.range ![m, n]) = ⊤ :=
    hlin.span_eq_top_of_card_eq_finrank' hcard
  have hmv : m v = 0 := by
    have h0 := congrFun hv 0
    simpa only [coordMap_zero, Pi.zero_apply] using h0
  have hnv : n v = 0 := by
    have h1 := congrFun hv 1
    simpa only [coordMap_one, Pi.zero_apply] using h1
  apply (Module.forall_dual_apply_eq_zero_iff K v).mp
  intro φ
  have hmem : φ ∈ Submodule.span K (Set.range ![m, n]) := by
    rw [hspan]
    exact Submodule.mem_top
  rw [show Set.range ![m, n] = ({m, n} : Set (V2 K →ₗ[K] K)) by
    ext f
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; rfl
      · right; rfl
    · intro hf
      rcases hf with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩] at hmem
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  have hφ : φ = a • m + b • n := hab.symm
  rw [hφ]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hmv, hnv,
    mul_zero, zero_add]

noncomputable def coordEquiv (m n : V2 K →ₗ[K] K)
    (hm : m ≠ 0) (hn : n ≠ 0) (h : ¬ PropEq m n) : V2 K ≃ₗ[K] V2 K :=
  LinearEquiv.ofInjectiveEndo (coordMap m n) (coordMap_injective_of_independent hm hn h)

@[simp] lemma coordEquiv_e0 (m n : V2 K →ₗ[K] K)
    (hm : m ≠ 0) (hn : n ≠ 0) (h : ¬ PropEq m n) (u : V2 K) :
    e0c (coordEquiv m n hm hn h u) = m u := by
  change coordMap m n u 0 = m u
  exact coordMap_zero m n u

@[simp] lemma coordEquiv_e1 (m n : V2 K →ₗ[K] K)
    (hm : m ≠ 0) (hn : n ≠ 0) (h : ¬ PropEq m n) (u : V2 K) :
    e1c (coordEquiv m n hm hn h u) = n u := by
  change coordMap m n u 1 = n u
  exact coordMap_one m n u

/-- Pure-tensor reduction (equation (3.12)).  A nonzero trilinear form which
factors through a single left covector and a single right covector is a pure
tensor `m ⊗ n ⊗ l` with all three factors nonzero. -/
theorem pure_tensor_of_factorizations
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (hT : ∃ u v w : V2 K, T u v w ≠ 0)
    (hleft : ∃ (m : V2 K →ₗ[K] K) (C : V2 K →ₗ[K] V2 K →ₗ[K] K),
      ∀ u v w : V2 K, T u v w = m u * C v w)
    (hright : ∃ (l : V2 K →ₗ[K] K) (B : V2 K →ₗ[K] V2 K →ₗ[K] K),
      ∀ u v w : V2 K, T u v w = B u v * l w) :
    ∃ m n l : V2 K →ₗ[K] K,
      m ≠ 0 ∧ n ≠ 0 ∧ l ≠ 0 ∧ T = pure3 m n l := by
  obtain ⟨m, C, hC⟩ := hleft
  obtain ⟨l, B, hB⟩ := hright
  obtain ⟨u₀, v₀, w₀, hTne⟩ := hT
  have hm_ne : m ≠ 0 := by
    intro hm0
    apply hTne
    rw [hC u₀ v₀ w₀, hm0, LinearMap.zero_apply, zero_mul]
  have hl_ne : l ≠ 0 := by
    intro hl0
    apply hTne
    rw [hB u₀ v₀ w₀, hl0, LinearMap.zero_apply, mul_zero]
  obtain ⟨um, hum⟩ := exists_apply_ne_zero hm_ne
  have hEq0 : m um * C v₀ w₀ = B um v₀ * l w₀ := by
    calc
      m um * C v₀ w₀ = T um v₀ w₀ := (hC um v₀ w₀).symm
      _ = B um v₀ * l w₀ := hB um v₀ w₀
  have hCfun : ∀ v w : V2 K,
      C v w = ((m um)⁻¹ * B um v) * l w := by
    intro v w
    have hEq : m um * C v w = B um v * l w := by
      calc
        m um * C v w = T um v w := (hC um v w).symm
        _ = B um v * l w := hB um v w
    calc
      C v w = (m um)⁻¹ * (m um * C v w) := by
        rw [← mul_assoc, inv_mul_cancel₀ hum, one_mul]
      _ = (m um)⁻¹ * (B um v * l w) := by rw [hEq]
      _ = ((m um)⁻¹ * B um v) * l w := by ring
  let n : V2 K →ₗ[K] K := (m um)⁻¹ • B um
  have hn_apply : ∀ v : V2 K, n v = (m um)⁻¹ * B um v := by
    intro v
    simp only [n, LinearMap.smul_apply, smul_eq_mul]
  have hTpure : ∀ u v w : V2 K, T u v w = pure3 m n l u v w := by
    intro u v w
    rw [pure3_apply]
    calc
      T u v w = m u * C v w := hC u v w
      _ = m u * (((m um)⁻¹ * B um v) * l w) := by rw [hCfun]
      _ = m u * (n v * l w) := by rw [hn_apply]
      _ = m u * n v * l w := by ring
  have hn_ne : n ≠ 0 := by
    intro hn0
    apply hTne
    rw [hTpure u₀ v₀ w₀]
    simp only [pure3_apply, hn0, LinearMap.zero_apply, mul_zero, zero_mul]
  refine ⟨m, n, l, hm_ne, hn_ne, hl_ne, ?_⟩
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  exact hTpure u v w


/-- The first standard coordinate vector of `V2 K`. -/
def v0 : V2 K := Pi.single 0 (1 : K)

/-- The second standard coordinate vector of `V2 K`. -/
def v1 : V2 K := Pi.single 1 (1 : K)

lemma v0_zero : v0 (K := K) 0 = 1 := by
  simp only [v0, Pi.single_eq_same]

lemma v0_one : v0 (K := K) 1 = 0 := by
  simp only [v0, Pi.single_eq_of_ne (by norm_num : (1 : Fin 2) ≠ 0)]

lemma v1_zero : v1 (K := K) 0 = 0 := by
  simp only [v1, Pi.single_eq_of_ne (by norm_num : (0 : Fin 2) ≠ 1)]

lemma v1_one : v1 (K := K) 1 = 1 := by
  simp only [v1, Pi.single_eq_same]

lemma apply_eq_coord (f : V2 K →ₗ[K] K) (v : V2 K) :
    f v = v 0 * f v0 + v 1 * f v1 := by
  have hv : v = v 0 • v0 + v 1 • v1 := by
    funext i
    fin_cases i
    · change v 0 = v 0 * v0 0 + v 1 * v1 0
      rw [v0_zero, v1_zero]
      ring
    · change v 1 = v 0 * v0 1 + v 1 * v1 1
      rw [v0_one, v1_one]
      ring
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp only [smul_eq_mul]

lemma e0c_ne_zero : (e0c : V2 K →ₗ[K] K) ≠ 0 := by
  intro h
  have h' := congrArg (fun f : V2 K →ₗ[K] K => f v0) h
  simp only [e0c, LinearMap.proj_apply, LinearMap.zero_apply, v0_zero] at h'
  exact one_ne_zero h'

lemma e1c_ne_zero : (e1c : V2 K →ₗ[K] K) ≠ 0 := by
  intro h
  have h' := congrArg (fun f : V2 K →ₗ[K] K => f v1) h
  simp only [e1c, LinearMap.proj_apply, LinearMap.zero_apply, v1_one] at h'
  exact one_ne_zero h'

lemma not_PropEq_e0c_e1c : ¬ PropEq (e0c : V2 K →ₗ[K] K) e1c := by
  intro h
  obtain ⟨a, ha, heq⟩ := h
  have hv := congrArg (fun f : V2 K →ₗ[K] K => f v0) heq
  simp only [e0c, e1c, LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul,
    v0_zero, v0_one, mul_zero] at hv
  exact one_ne_zero hv

lemma not_PropEq_e1c_e0c : ¬ PropEq (e1c : V2 K →ₗ[K] K) e0c := by
  intro h
  exact not_PropEq_e0c_e1c h.symm

/-- Every nonzero covector is the pullback of the first coordinate under some
linear equivalence of `V2 K`. -/
lemma exists_coordEquiv_single {m : V2 K →ₗ[K] K} (hm : m ≠ 0) :
    ∃ g : V2 K ≃ₗ[K] V2 K, ∀ u : V2 K, e0c (g u) = m u := by
  by_cases h0 : m v0 = 0
  · have hm1 : m v1 ≠ 0 := by
      intro hmv1
      apply hm
      apply LinearMap.ext
      intro v
      change m v = 0
      have hv := apply_eq_coord m v
      rw [h0, hmv1] at hv
      simpa only [mul_zero, zero_add] using hv
    have hnot : ¬ PropEq m e0c := by
      intro heq
      obtain ⟨a, ha, hma⟩ := heq
      have hv := congrArg (fun f : V2 K →ₗ[K] K => f v1) hma
      simp only [e0c, LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul,
        v1_zero, mul_zero] at hv
      exact hm1 hv
    refine ⟨coordEquiv m e0c hm e0c_ne_zero hnot, ?_⟩
    intro u
    exact coordEquiv_e0 m e0c hm e0c_ne_zero hnot u
  · have hnot : ¬ PropEq m e1c := by
      intro heq
      obtain ⟨a, ha, hma⟩ := heq
      have hv := congrArg (fun f : V2 K →ₗ[K] K => f v0) hma
      simp only [e1c, LinearMap.proj_apply, LinearMap.smul_apply, smul_eq_mul,
        v0_one, mul_zero] at hv
      exact h0 hv
    refine ⟨coordEquiv m e1c hm e1c_ne_zero hnot, ?_⟩
    intro u
    exact coordEquiv_e0 m e1c hm e1c_ne_zero hnot u

/-- If two covectors satisfy a nontrivial proportional product identity
pointwise, they are projectively equal. -/
lemma PropEq.of_forall_mul_eq {F G : V2 K →ₗ[K] K} {k e : K}
    (hk : k ≠ 0) (he : e ≠ 0) (h : ∀ u : V2 K, F u * k = e * G u) :
    PropEq F G := by
  refine ⟨e * k⁻¹, mul_ne_zero he (inv_ne_zero hk), ?_⟩
  apply LinearMap.ext
  intro u
  calc
    F u = (F u * k) * k⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hk, mul_one]
    _ = (e * G u) * k⁻¹ := by rw [h u]
    _ = (e * k⁻¹) * G u := by ring
    _ = ((e * k⁻¹) • G) u := by simp only [LinearMap.smul_apply, smul_eq_mul]

/-- Projective equality is preserved and reflected by precomposition with a
linear equivalence. -/
lemma PropEq.comp_equiv_iff (g : V2 K ≃ₗ[K] V2 K) {f h : V2 K →ₗ[K] K} :
    PropEq (f.comp (g : V2 K →ₗ[K] V2 K)) (h.comp (g : V2 K →ₗ[K] V2 K)) ↔
      PropEq f h := by
  constructor
  · intro hfg
    obtain ⟨a, ha, hae⟩ := hfg
    refine ⟨a, ha, ?_⟩
    apply LinearMap.ext
    intro v
    have hv := congrArg
      (fun F : V2 K →ₗ[K] K => F (g.symm v)) hae
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at hv
    have hcancel : (g : V2 K →ₗ[K] V2 K) (g.symm v) = v := by
      change g (g.symm v) = v
      exact g.apply_symm_apply v
    rw [hcancel] at hv
    simpa only [LinearMap.smul_apply, smul_eq_mul] using hv
  · rintro ⟨a, ha, hae⟩
    refine ⟨a, ha, ?_⟩
    apply LinearMap.ext
    intro u
    have hv := congrArg
      (fun F : V2 K →ₗ[K] K => F ((g : V2 K →ₗ[K] V2 K) u)) hae
    simp only [LinearMap.smul_apply, smul_eq_mul] at hv
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] using hv

/-- If a nonzero pure tensor is compared with another pure tensor through a
linear equivalence and a nonzero scalar, each factor agrees projectively with
the corresponding pulled-back factor. -/
lemma propEq_comp_of_pure_scale {m n l m' n' l' : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0)
    (g : V2 K ≃ₗ[K] V2 K) {c : K} (hc : c ≠ 0)
    (h : ∀ u v w : V2 K,
      m' (g u) * n' (g v) * l' (g w) = c * (m u * n v * l w)) :
    PropEq (m'.comp (g : V2 K →ₗ[K] V2 K)) m ∧
      PropEq (n'.comp (g : V2 K →ₗ[K] V2 K)) n ∧
      PropEq (l'.comp (g : V2 K →ₗ[K] V2 K)) l := by
  obtain ⟨u0, hu0⟩ := exists_apply_ne_zero hm
  obtain ⟨v0, hv0⟩ := exists_apply_ne_zero hn
  obtain ⟨w0, hw0⟩ := exists_apply_ne_zero hl
  have h0 := h u0 v0 w0
  have h0ne : c * (m u0 * n v0 * l w0) ≠ 0 :=
    mul_ne_zero hc (mul_ne_zero (mul_ne_zero hu0 hv0) hw0)
  have hleft_ne : m' (g u0) * n' (g v0) * l' (g w0) ≠ 0 := by
    rw [h0]
    exact h0ne
  have hBC1 : n' (g v0) * l' (g w0) ≠ 0 := by
    intro hBC
    apply hleft_ne
    calc
      m' (g u0) * n' (g v0) * l' (g w0)
          = m' (g u0) * (n' (g v0) * l' (g w0)) := by ring
      _ = 0 := by rw [hBC, mul_zero]
  have hfirst : PropEq (m'.comp (g : V2 K →ₗ[K] V2 K)) m := by
    apply PropEq.of_forall_mul_eq (F := m'.comp (g : V2 K →ₗ[K] V2 K))
      (G := m) (k := n' (g v0) * l' (g w0))
      (e := c * (n v0 * l w0)) hBC1 (mul_ne_zero hc (mul_ne_zero hv0 hw0))
    intro u
    have hu := h u v0 w0
    simp only [LinearMap.comp_apply]
    calc
      m' (g u) * (n' (g v0) * l' (g w0))
          = m' (g u) * n' (g v0) * l' (g w0) := by ring
      _ = c * (m u * n v0 * l w0) := hu
      _ = c * (n v0 * l w0) * m u := by ring
  have hAC : m' (g u0) * l' (g w0) ≠ 0 := by
    intro hAC
    apply hleft_ne
    calc
      m' (g u0) * n' (g v0) * l' (g w0)
          = (m' (g u0) * l' (g w0)) * n' (g v0) := by ring
      _ = 0 := by rw [hAC, zero_mul]
  have hsecond : PropEq (n'.comp (g : V2 K →ₗ[K] V2 K)) n := by
    apply PropEq.of_forall_mul_eq (F := n'.comp (g : V2 K →ₗ[K] V2 K))
      (G := n) (k := m' (g u0) * l' (g w0))
      (e := c * (m u0 * l w0)) hAC (mul_ne_zero hc (mul_ne_zero hu0 hw0))
    intro v
    have hv := h u0 v w0
    simp only [LinearMap.comp_apply]
    calc
      n' (g v) * (m' (g u0) * l' (g w0))
          = m' (g u0) * (n' (g v) * l' (g w0)) := by ring
      _ = m' (g u0) * n' (g v) * l' (g w0) := by ring
      _ = c * (m u0 * n v * l w0) := hv
      _ = c * (m u0 * l w0) * n v := by ring
  have hAB : m' (g u0) * n' (g v0) ≠ 0 := by
    intro hAB
    apply hleft_ne
    calc
      m' (g u0) * n' (g v0) * l' (g w0)
          = (m' (g u0) * n' (g v0)) * l' (g w0) := by ring
      _ = 0 := by rw [hAB, zero_mul]
  have hthird : PropEq (l'.comp (g : V2 K →ₗ[K] V2 K)) l := by
    apply PropEq.of_forall_mul_eq (F := l'.comp (g : V2 K →ₗ[K] V2 K))
      (G := l) (k := m' (g u0) * n' (g v0))
      (e := c * (m u0 * n v0)) hAB (mul_ne_zero hc (mul_ne_zero hu0 hv0))
    intro w
    have hw := h u0 v0 w
    simp only [LinearMap.comp_apply]
    calc
      l' (g w) * (m' (g u0) * n' (g v0))
          = m' (g u0) * n' (g v0) * l' (g w) := by ring
      _ = c * (m u0 * n v0 * l w) := hw
      _ = c * (m u0 * n v0) * l w := by ring
  exact ⟨hfirst, hsecond, hthird⟩



/-- Equivalence of trilinear forms under a linear change of coordinates in
`GL(V)` and a nonzero overall scalar. -/
def FormEquiv (T T' : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) : Prop :=
  ∃ (g : V2 K ≃ₗ[K] V2 K) (c : K), c ≠ 0 ∧
    ∀ u v w : V2 K, T' (g u) (g v) (g w) = c * T u v w

lemma FormEquiv.refl (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) :
    FormEquiv T T := by
  refine ⟨LinearEquiv.refl K (V2 K), 1, one_ne_zero, ?_⟩
  intro u v w
  simp only [LinearEquiv.refl_apply, one_mul]

lemma FormEquiv.symm {T T' : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K}
    (h : FormEquiv T T') : FormEquiv T' T := by
  obtain ⟨g, c, hc, hg⟩ := h
  refine ⟨g.symm, c⁻¹, inv_ne_zero hc, ?_⟩
  intro u v w
  have hh := hg (g.symm u) (g.symm v) (g.symm w)
  have hu : g (g.symm u) = u := g.apply_symm_apply u
  have hv : g (g.symm v) = v := g.apply_symm_apply v
  have hw : g (g.symm w) = w := g.apply_symm_apply w
  rw [hu, hv, hw] at hh
  calc
    T (g.symm u) (g.symm v) (g.symm w)
        = c⁻¹ * (c * T (g.symm u) (g.symm v) (g.symm w)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    _ = c⁻¹ * T' u v w := by rw [hh]

lemma FormEquiv.trans {T T' T'' : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K}
    (h1 : FormEquiv T T') (h2 : FormEquiv T' T'') : FormEquiv T T'' := by
  obtain ⟨g1, c1, hc1, hg1⟩ := h1
  obtain ⟨g2, c2, hc2, hg2⟩ := h2
  refine ⟨g1.trans g2, c2 * c1, mul_ne_zero hc2 hc1, ?_⟩
  intro u v w
  have h2' := hg2 (g1 u) (g1 v) (g1 w)
  have h1' := hg1 u v w
  calc
    T'' (g1.trans g2 u) (g1.trans g2 v) (g1.trans g2 w)
        = T'' (g2 (g1 u)) (g2 (g1 v)) (g2 (g1 w)) := by rfl
    _ = c2 * T' (g1 u) (g1 v) (g1 w) := h2'
    _ = c2 * (c1 * T u v w) := by rw [h1']
    _ = (c2 * c1) * T u v w := by ring

/-- The five projective equality patterns of an ordered triple of nonzero
covectors. -/
def PatternAll (m n l : V2 K →ₗ[K] K) : Prop :=
  PropEq m n ∧ PropEq m l

def PatternMN (m n l : V2 K →ₗ[K] K) : Prop :=
  PropEq m n ∧ ¬ PropEq m l

def PatternML (m n l : V2 K →ₗ[K] K) : Prop :=
  PropEq m l ∧ ¬ PropEq m n

def PatternNL (m n l : V2 K →ₗ[K] K) : Prop :=
  PropEq n l ∧ ¬ PropEq m n

def PatternDist (m n l : V2 K →ₗ[K] K) : Prop :=
  ¬ PropEq m n ∧ ¬ PropEq m l ∧ ¬ PropEq n l

lemma pattern_cases (m n l : V2 K →ₗ[K] K) :
    PatternAll m n l ∨ PatternMN m n l ∨ PatternML m n l ∨
      PatternNL m n l ∨ PatternDist m n l := by
  by_cases hmn : PropEq m n
  · by_cases hml : PropEq m l
    · exact Or.inl ⟨hmn, hml⟩
    · exact Or.inr (Or.inl ⟨hmn, hml⟩)
  · by_cases hml : PropEq m l
    · exact Or.inr (Or.inr (Or.inl ⟨hml, hmn⟩))
    · by_cases hnl : PropEq n l
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hnl, hmn⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hmn, hml, hnl⟩)))

lemma pattern_mutually_exclusive (m n l : V2 K →ₗ[K] K) :
    (PatternAll m n l → ¬ PatternMN m n l ∧ ¬ PatternML m n l ∧
      ¬ PatternNL m n l ∧ ¬ PatternDist m n l) ∧
    (PatternMN m n l → ¬ PatternML m n l ∧ ¬ PatternNL m n l ∧
      ¬ PatternDist m n l) ∧
    (PatternML m n l → ¬ PatternNL m n l ∧ ¬ PatternDist m n l) ∧
    (PatternNL m n l → ¬ PatternDist m n l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hmn, hml⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨_, hnot⟩; exact hnot hml
    · rintro ⟨_, hnot⟩; exact hnot hmn
    · rintro ⟨_, hnot⟩; exact hnot hmn
    · rintro ⟨hnot, _, _⟩; exact hnot hmn
  · rintro ⟨hmn, hmlnot⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hml, _⟩; exact hmlnot hml
    · rintro ⟨_, hmnnot⟩; exact hmnnot hmn
    · rintro ⟨hmnnot, _, _⟩; exact hmnnot hmn
  · rintro ⟨hml, hmnnot⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨hnl, _⟩; exact hmnnot (hml.trans hnl.symm)
    · rintro ⟨_, hmlnot, _⟩; exact hmlnot hml
  · rintro ⟨hnl, hmnnot⟩
    rintro ⟨_, _, hnlnot⟩; exact hnlnot hnl

/-- The five canonical pure tensors on `K^2`. -/
def formAll : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K :=
  pure3 e0c e0c e0c

def formMN : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K :=
  pure3 e0c e0c e1c

def formML : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K :=
  pure3 e0c e1c e0c

def formNL : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K :=
  pure3 e1c e0c e0c

def formDist : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K :=
  pure3 e0c e1c (e0c + e1c)

/-- Any covector on `K^2` is a linear combination of two linearly independent
covectors. -/
lemma exists_eq_smul_add_of_independent {m n f : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (h : ¬ PropEq m n) :
    ∃ a b : K, f = a • m + b • n := by
  have hlin := linearIndependent_pair_of_not_PropEq hm hn h
  have hcard : Fintype.card (Fin 2) = Module.finrank K (Module.Dual K (V2 K)) := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
    norm_num
  have hspan : Submodule.span K (Set.range ![m, n]) = ⊤ :=
    hlin.span_eq_top_of_card_eq_finrank' hcard
  have hmem : f ∈ Submodule.span K (Set.range ![m, n]) := by
    rw [hspan]
    exact Submodule.mem_top
  rw [show Set.range ![m, n] = ({m, n} : Set (V2 K →ₗ[K] K)) by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; rfl
      · right; rfl
    · intro hz
      rcases hz with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩] at hmem
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  exact ⟨a, b, hab.symm⟩

lemma equiv_all_of_pattern {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hpat : PatternAll m n l) :
    FormEquiv (pure3 m n l) formAll := by
  obtain ⟨hmn, hml⟩ := hpat
  obtain ⟨b, hb, hbn⟩ := hmn.symm
  obtain ⟨c, hc, hcl⟩ := hml.symm
  obtain ⟨g, hg⟩ := exists_coordEquiv_single hm
  refine ⟨g, (b * c)⁻¹, inv_ne_zero (mul_ne_zero hb hc), ?_⟩
  have hbn' : ∀ v : V2 K, n v = b * m v := by
    intro v
    have hv := congrArg (fun F : V2 K →ₗ[K] K => F v) hbn
    simpa only [LinearMap.smul_apply, smul_eq_mul] using hv
  have hcl' : ∀ v : V2 K, l v = c * m v := by
    intro v
    have hv := congrArg (fun F : V2 K →ₗ[K] K => F v) hcl
    simpa only [LinearMap.smul_apply, smul_eq_mul] using hv
  intro u v w
  simp only [formAll, pure3_apply]
  rw [hg u, hg v, hg w, hbn' v, hcl' w]
  calc
    m u * m v * m w = 1 * (m u * m v * m w) := by rw [one_mul]
    _ = ((b * c) * (b * c)⁻¹) * (m u * m v * m w) := by
      rw [mul_inv_cancel₀ (mul_ne_zero hb hc)]
    _ = (b * c)⁻¹ * (m u * (b * m v) * (c * m w)) := by ring

lemma equiv_MN_of_pattern {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hl : l ≠ 0) (hpat : PatternMN m n l) :
    FormEquiv (pure3 m n l) formMN := by
  obtain ⟨hmn, hmlnot⟩ := hpat
  obtain ⟨b, hb, hbn⟩ := hmn.symm
  let g : V2 K ≃ₗ[K] V2 K := coordEquiv m l hm hl hmlnot
  have hg0 : ∀ u : V2 K, e0c (g u) = m u :=
    coordEquiv_e0 m l hm hl hmlnot
  have hg1 : ∀ u : V2 K, e1c (g u) = l u :=
    coordEquiv_e1 m l hm hl hmlnot
  refine ⟨g, b⁻¹, inv_ne_zero hb, ?_⟩
  have hbn' : ∀ v : V2 K, n v = b * m v := by
    intro v
    have hv := congrArg (fun F : V2 K →ₗ[K] K => F v) hbn
    simpa only [LinearMap.smul_apply, smul_eq_mul] using hv
  intro u v w
  simp only [formMN, pure3_apply]
  rw [hg0 u, hg0 v, hg1 w, hbn' v]
  calc
    m u * m v * l w = 1 * (m u * m v * l w) := by rw [one_mul]
    _ = (b⁻¹ * b) * (m u * m v * l w) := by rw [inv_mul_cancel₀ hb]
    _ = b⁻¹ * (m u * (b * m v) * l w) := by ring

lemma equiv_ML_of_pattern {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hpat : PatternML m n l) :
    FormEquiv (pure3 m n l) formML := by
  obtain ⟨hml, hmnnot⟩ := hpat
  obtain ⟨c, hc, hcl⟩ := hml.symm
  let g : V2 K ≃ₗ[K] V2 K := coordEquiv m n hm hn hmnnot
  have hg0 : ∀ u : V2 K, e0c (g u) = m u :=
    coordEquiv_e0 m n hm hn hmnnot
  have hg1 : ∀ u : V2 K, e1c (g u) = n u :=
    coordEquiv_e1 m n hm hn hmnnot
  refine ⟨g, c⁻¹, inv_ne_zero hc, ?_⟩
  have hcl' : ∀ v : V2 K, l v = c * m v := by
    intro v
    have hv := congrArg (fun F : V2 K →ₗ[K] K => F v) hcl
    simpa only [LinearMap.smul_apply, smul_eq_mul] using hv
  intro u v w
  simp only [formML, pure3_apply]
  rw [hg0 u, hg1 v, hg0 w, hcl' w]
  calc
    m u * n v * m w = 1 * (m u * n v * m w) := by rw [one_mul]
    _ = (c⁻¹ * c) * (m u * n v * m w) := by rw [inv_mul_cancel₀ hc]
    _ = c⁻¹ * (m u * n v * (c * m w)) := by ring

lemma equiv_NL_of_pattern {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hpat : PatternNL m n l) :
    FormEquiv (pure3 m n l) formNL := by
  obtain ⟨hnl, hmnnot⟩ := hpat
  obtain ⟨c, hc, hcn⟩ := hnl.symm
  have hnmnot : ¬ PropEq n m := fun h => hmnnot h.symm
  let g : V2 K ≃ₗ[K] V2 K := coordEquiv n m hn hm hnmnot
  have hg0 : ∀ u : V2 K, e0c (g u) = n u :=
    coordEquiv_e0 n m hn hm hnmnot
  have hg1 : ∀ u : V2 K, e1c (g u) = m u :=
    coordEquiv_e1 n m hn hm hnmnot
  refine ⟨g, c⁻¹, inv_ne_zero hc, ?_⟩
  have hcn' : ∀ v : V2 K, l v = c * n v := by
    intro v
    have hv := congrArg (fun F : V2 K →ₗ[K] K => F v) hcn
    simpa only [LinearMap.smul_apply, smul_eq_mul] using hv
  intro u v w
  simp only [formNL, pure3_apply]
  rw [hg1 u, hg0 v, hg0 w, hcn' w]
  calc
    m u * n v * n w = 1 * (m u * n v * n w) := by rw [one_mul]
    _ = (c⁻¹ * c) * (m u * n v * n w) := by rw [inv_mul_cancel₀ hc]
    _ = c⁻¹ * (m u * n v * (c * n w)) := by ring

lemma equiv_dist_of_pattern {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0) (hpat : PatternDist m n l) :
    FormEquiv (pure3 m n l) formDist := by
  obtain ⟨hmnnot, hmlnot, hnlnot⟩ := hpat
  obtain ⟨a, b, hlab⟩ := exists_eq_smul_add_of_independent hm hn hmnnot
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_smul, zero_add] at hlab
    by_cases hb0 : b = 0
    · rw [hb0, zero_smul] at hlab
      exact hl hlab
    · exact hnlnot (PropEq.symm ⟨b, hb0, hlab⟩)
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_smul, add_zero] at hlab
    exact hmlnot (PropEq.symm ⟨a, ha, hlab⟩)
  have ham : a • m ≠ 0 := smul_ne_zero ha hm
  have hbn : b • n ≠ 0 := smul_ne_zero hb hn
  have hnotscale : ¬ PropEq (a • m) (b • n) := by
    intro h
    exact hmnnot ((h.of_scale_right hb).of_scale_left ha)
  let g : V2 K ≃ₗ[K] V2 K :=
    coordEquiv (a • m) (b • n) ham hbn hnotscale
  have hg0 : ∀ u : V2 K, e0c (g u) = a * m u := by
    intro u
    have hu := coordEquiv_e0 (a • m) (b • n) ham hbn hnotscale u
    simpa only [LinearMap.smul_apply, smul_eq_mul] using hu
  have hg1 : ∀ u : V2 K, e1c (g u) = b * n u := by
    intro u
    have hu := coordEquiv_e1 (a • m) (b • n) ham hbn hnotscale u
    simpa only [LinearMap.smul_apply, smul_eq_mul] using hu
  refine ⟨g, a * b, mul_ne_zero ha hb, ?_⟩
  have hlab' : ∀ v : V2 K, l v = a * m v + b * n v := by
    intro v
    have hv := congrArg (fun F : V2 K →ₗ[K] K => F v) hlab
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using hv
  intro u v w
  simp only [formDist, pure3_apply, LinearMap.add_apply]
  rw [hg0 u, hg1 v, hg0 w, hg1 w, hlab' w]
  ring

/-- Classification of nonzero pure trilinear tensors by the equality pattern
of their three projective factors (equation (3.13)). -/
theorem pure_tensor_classification {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0) :
    (PatternAll m n l ∧ FormEquiv (pure3 m n l) formAll) ∨
    (PatternMN m n l ∧ FormEquiv (pure3 m n l) formMN) ∨
    (PatternML m n l ∧ FormEquiv (pure3 m n l) formML) ∨
    (PatternNL m n l ∧ FormEquiv (pure3 m n l) formNL) ∨
    (PatternDist m n l ∧ FormEquiv (pure3 m n l) formDist) := by
  rcases pattern_cases m n l with h | h | h | h | h
  · exact Or.inl ⟨h, equiv_all_of_pattern hm h⟩
  · exact Or.inr (Or.inl ⟨h, equiv_MN_of_pattern hm hl h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, equiv_ML_of_pattern hm hn h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, equiv_NL_of_pattern hm hn h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, equiv_dist_of_pattern hm hn hl h⟩)))



lemma PropEq.refl (m : V2 K →ₗ[K] K) : PropEq m m := by
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul]

lemma not_PropEq_e0c_add : ¬ PropEq (e0c : V2 K →ₗ[K] K) (e0c + e1c) := by
  intro h
  obtain ⟨a, ha, heq⟩ := h
  have hv := congrArg (fun f : V2 K →ₗ[K] K => f v1) heq
  simp only [e0c, e1c, LinearMap.proj_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, v1_zero, v1_one, zero_add, mul_one] at hv
  exact ha hv.symm

lemma not_PropEq_e1c_add : ¬ PropEq (e1c : V2 K →ₗ[K] K) (e0c + e1c) := by
  intro h
  obtain ⟨a, ha, heq⟩ := h
  have hv := congrArg (fun f : V2 K →ₗ[K] K => f v0) heq
  simp only [e0c, e1c, LinearMap.proj_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, v0_zero, v0_one, add_zero, mul_one] at hv
  exact ha hv.symm

lemma e0c_add_e1c_ne_zero : (e0c + e1c : V2 K →ₗ[K] K) ≠ 0 := by
  intro h
  have hv := congrArg (fun f : V2 K →ₗ[K] K => f v0) h
  simp only [LinearMap.add_apply, e0c, e1c, LinearMap.proj_apply,
    LinearMap.zero_apply, v0_zero, v0_one, add_zero] at hv
  exact one_ne_zero hv

lemma pattern_formAll : PatternAll (e0c : V2 K →ₗ[K] K) e0c e0c := by
  exact ⟨PropEq.refl e0c, PropEq.refl e0c⟩

lemma pattern_formMN : PatternMN (e0c : V2 K →ₗ[K] K) e0c e1c := by
  exact ⟨PropEq.refl e0c, not_PropEq_e0c_e1c⟩

lemma pattern_formML : PatternML (e0c : V2 K →ₗ[K] K) e1c e0c := by
  exact ⟨PropEq.refl e0c, not_PropEq_e0c_e1c⟩

lemma pattern_formNL : PatternNL (e1c : V2 K →ₗ[K] K) e0c e0c := by
  exact ⟨PropEq.refl e0c, not_PropEq_e1c_e0c⟩

lemma pattern_formDist : PatternDist (e0c : V2 K →ₗ[K] K) e1c (e0c + e1c) := by
  exact ⟨not_PropEq_e0c_e1c, not_PropEq_e0c_add, not_PropEq_e1c_add⟩

lemma propEq_iff_of_aux {a b c d : V2 K →ₗ[K] K}
    (h1 : PropEq a c) (h2 : PropEq b d) :
    PropEq c d ↔ PropEq a b := by
  constructor
  · intro hcd
    exact h1.trans (hcd.trans h2.symm)
  · intro hab
    exact h1.symm.trans (hab.trans h2)

lemma pattern_relations_of_formEquiv {m n l m' n' l' : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0)
    (hm' : m' ≠ 0) (hn' : n' ≠ 0) (hl' : l' ≠ 0)
    (h : FormEquiv (pure3 m n l) (pure3 m' n' l')) :
    (PropEq m n ↔ PropEq m' n') ∧
      (PropEq m l ↔ PropEq m' l') ∧
      (PropEq n l ↔ PropEq n' l') := by
  obtain ⟨g, c, hc, hg⟩ := h
  have hpoint : ∀ u v w : V2 K,
      m' (g u) * n' (g v) * l' (g w) = c * (m u * n v * l w) := by
    intro u v w
    have hu := hg u v w
    simpa only [pure3_apply] using hu
  obtain ⟨hmg, hng, hlg⟩ := propEq_comp_of_pure_scale hm hn hl g hc hpoint
  have hmn_comp : PropEq m n ↔ PropEq (m'.comp (g : V2 K →ₗ[K] V2 K))
      (n'.comp (g : V2 K →ₗ[K] V2 K)) :=
    propEq_iff_of_aux hmg hng
  have hml_comp : PropEq m l ↔ PropEq (m'.comp (g : V2 K →ₗ[K] V2 K))
      (l'.comp (g : V2 K →ₗ[K] V2 K)) :=
    propEq_iff_of_aux hmg hlg
  have hnl_comp : PropEq n l ↔ PropEq (n'.comp (g : V2 K →ₗ[K] V2 K))
      (l'.comp (g : V2 K →ₗ[K] V2 K)) :=
    propEq_iff_of_aux hng hlg
  refine ⟨?_, ?_, ?_⟩
  · exact hmn_comp.trans (PropEq.comp_equiv_iff g (f := m') (h := n'))
  · exact hml_comp.trans (PropEq.comp_equiv_iff g (f := m') (h := l'))
  · exact hnl_comp.trans (PropEq.comp_equiv_iff g (f := n') (h := l'))

lemma pattern_all_of_formEquiv {m n l m' n' l' : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0)
    (hm' : m' ≠ 0) (hn' : n' ≠ 0) (hl' : l' ≠ 0)
    (h : FormEquiv (pure3 m n l) (pure3 m' n' l'))
    (hpat : PatternAll m n l) : PatternAll m' n' l' := by
  obtain ⟨hmn, hml⟩ := hpat
  obtain ⟨hmn_iff, hml_iff, _⟩ :=
    pattern_relations_of_formEquiv hm hn hl hm' hn' hl' h
  exact ⟨hmn_iff.mp hmn, hml_iff.mp hml⟩

lemma pattern_MN_of_formEquiv {m n l m' n' l' : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0)
    (hm' : m' ≠ 0) (hn' : n' ≠ 0) (hl' : l' ≠ 0)
    (h : FormEquiv (pure3 m n l) (pure3 m' n' l'))
    (hpat : PatternMN m n l) : PatternMN m' n' l' := by
  obtain ⟨hmn, hmlnot⟩ := hpat
  obtain ⟨hmn_iff, hml_iff, _⟩ :=
    pattern_relations_of_formEquiv hm hn hl hm' hn' hl' h
  exact ⟨hmn_iff.mp hmn, fun hml' => hmlnot (hml_iff.mpr hml')⟩

lemma pattern_ML_of_formEquiv {m n l m' n' l' : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0)
    (hm' : m' ≠ 0) (hn' : n' ≠ 0) (hl' : l' ≠ 0)
    (h : FormEquiv (pure3 m n l) (pure3 m' n' l'))
    (hpat : PatternML m n l) : PatternML m' n' l' := by
  obtain ⟨hml, hmnnot⟩ := hpat
  obtain ⟨hmn_iff, hml_iff, _⟩ :=
    pattern_relations_of_formEquiv hm hn hl hm' hn' hl' h
  exact ⟨hml_iff.mp hml, fun hmn' => hmnnot (hmn_iff.mpr hmn')⟩

lemma pattern_NL_of_formEquiv {m n l m' n' l' : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0)
    (hm' : m' ≠ 0) (hn' : n' ≠ 0) (hl' : l' ≠ 0)
    (h : FormEquiv (pure3 m n l) (pure3 m' n' l'))
    (hpat : PatternNL m n l) : PatternNL m' n' l' := by
  obtain ⟨hnl, hmnnot⟩ := hpat
  obtain ⟨hmn_iff, _, hnl_iff⟩ :=
    pattern_relations_of_formEquiv hm hn hl hm' hn' hl' h
  exact ⟨hnl_iff.mp hnl, fun hmn' => hmnnot (hmn_iff.mpr hmn')⟩

lemma pattern_dist_of_formEquiv {m n l m' n' l' : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0)
    (hm' : m' ≠ 0) (hn' : n' ≠ 0) (hl' : l' ≠ 0)
    (h : FormEquiv (pure3 m n l) (pure3 m' n' l'))
    (hpat : PatternDist m n l) : PatternDist m' n' l' := by
  obtain ⟨hmn, hml, hnl⟩ := hpat
  obtain ⟨hmn_iff, hml_iff, hnl_iff⟩ :=
    pattern_relations_of_formEquiv hm hn hl hm' hn' hl' h
  exact ⟨fun h' => hmn (hmn_iff.mpr h'), fun h' => hml (hml_iff.mpr h'),
    fun h' => hnl (hnl_iff.mpr h')⟩

lemma not_equiv_all_MN : ¬ FormEquiv (formAll (K := K)) formMN := by
  intro h
  have hp := pattern_all_of_formEquiv e0c_ne_zero e0c_ne_zero e0c_ne_zero
    e0c_ne_zero e0c_ne_zero e1c_ne_zero h pattern_formAll
  exact not_PropEq_e0c_e1c hp.2

lemma not_equiv_all_ML : ¬ FormEquiv (formAll (K := K)) formML := by
  intro h
  have hp := pattern_all_of_formEquiv e0c_ne_zero e0c_ne_zero e0c_ne_zero
    e0c_ne_zero e1c_ne_zero e0c_ne_zero h pattern_formAll
  exact not_PropEq_e0c_e1c hp.1

lemma not_equiv_all_NL : ¬ FormEquiv (formAll (K := K)) formNL := by
  intro h
  have hp := pattern_all_of_formEquiv e0c_ne_zero e0c_ne_zero e0c_ne_zero
    e1c_ne_zero e0c_ne_zero e0c_ne_zero h pattern_formAll
  exact not_PropEq_e1c_e0c hp.1

lemma not_equiv_all_dist : ¬ FormEquiv (formAll (K := K)) formDist := by
  intro h
  have hp := pattern_all_of_formEquiv e0c_ne_zero e0c_ne_zero e0c_ne_zero
    e0c_ne_zero e1c_ne_zero e0c_add_e1c_ne_zero h pattern_formAll
  exact not_PropEq_e0c_e1c hp.1

lemma not_equiv_MN_ML : ¬ FormEquiv (formMN (K := K)) formML := by
  intro h
  have hp := pattern_MN_of_formEquiv e0c_ne_zero e0c_ne_zero e1c_ne_zero
    e0c_ne_zero e1c_ne_zero e0c_ne_zero h pattern_formMN
  exact not_PropEq_e0c_e1c hp.1

lemma not_equiv_MN_NL : ¬ FormEquiv (formMN (K := K)) formNL := by
  intro h
  have hp := pattern_MN_of_formEquiv e0c_ne_zero e0c_ne_zero e1c_ne_zero
    e1c_ne_zero e0c_ne_zero e0c_ne_zero h pattern_formMN
  exact not_PropEq_e1c_e0c hp.1

lemma not_equiv_MN_dist : ¬ FormEquiv (formMN (K := K)) formDist := by
  intro h
  have hp := pattern_MN_of_formEquiv e0c_ne_zero e0c_ne_zero e1c_ne_zero
    e0c_ne_zero e1c_ne_zero e0c_add_e1c_ne_zero h pattern_formMN
  exact not_PropEq_e0c_e1c hp.1

lemma not_equiv_ML_NL : ¬ FormEquiv (formML (K := K)) formNL := by
  intro h
  have hp := pattern_ML_of_formEquiv e0c_ne_zero e1c_ne_zero e0c_ne_zero
    e1c_ne_zero e0c_ne_zero e0c_ne_zero h pattern_formML
  exact not_PropEq_e1c_e0c hp.1

lemma not_equiv_ML_dist : ¬ FormEquiv (formML (K := K)) formDist := by
  intro h
  have hp := pattern_ML_of_formEquiv e0c_ne_zero e1c_ne_zero e0c_ne_zero
    e0c_ne_zero e1c_ne_zero e0c_add_e1c_ne_zero h pattern_formML
  exact not_PropEq_e0c_add hp.1

lemma not_equiv_NL_dist : ¬ FormEquiv (formNL (K := K)) formDist := by
  intro h
  have hp := pattern_NL_of_formEquiv e1c_ne_zero e0c_ne_zero e0c_ne_zero
    e0c_ne_zero e1c_ne_zero e0c_add_e1c_ne_zero h pattern_formNL
  exact not_PropEq_e1c_add hp.1

/-- The five canonical forms are pairwise inequivalent. -/
theorem canonical_pairwise_not_formEquiv :
    ¬ FormEquiv (formAll (K := K)) (formMN (K := K)) ∧
    ¬ FormEquiv (formAll (K := K)) (formML (K := K)) ∧
    ¬ FormEquiv (formAll (K := K)) (formNL (K := K)) ∧
    ¬ FormEquiv (formAll (K := K)) (formDist (K := K)) ∧
    ¬ FormEquiv (formMN (K := K)) (formML (K := K)) ∧
    ¬ FormEquiv (formMN (K := K)) (formNL (K := K)) ∧
    ¬ FormEquiv (formMN (K := K)) (formDist (K := K)) ∧
    ¬ FormEquiv (formML (K := K)) (formNL (K := K)) ∧
    ¬ FormEquiv (formML (K := K)) (formDist (K := K)) ∧
    ¬ FormEquiv (formNL (K := K)) (formDist (K := K)) :=
  ⟨not_equiv_all_MN, not_equiv_all_ML, not_equiv_all_NL, not_equiv_all_dist,
    not_equiv_MN_ML, not_equiv_MN_NL, not_equiv_MN_dist,
    not_equiv_ML_NL, not_equiv_ML_dist, not_equiv_NL_dist⟩



/-- Coordinate expansion of a vector in the standard basis `v0,v1`. -/
lemma vec_eq_coord (u : V2 K) : u = u 0 • v0 + u 1 • v1 := by
  funext i
  fin_cases i
  · change u 0 = u 0 * v0 0 + u 1 * v1 0
    rw [v0_zero, v1_zero]
    ring
  · change u 1 = u 0 * v0 1 + u 1 * v1 1
    rw [v0_one, v1_one]
    ring

/-- Standard basis vectors of `V2 K`, indexed by `Fin 2`. -/
def stdV : Fin 2 → V2 K
  | 0 => v0
  | 1 => v1

@[simp] lemma stdV_zero : stdV (K := K) 0 = v0 := rfl
@[simp] lemma stdV_one : stdV (K := K) 1 = v1 := rfl

/-- Expansion of a trilinear form in its first two arguments. -/
lemma trilinear_expand_left (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (u v w : V2 K) :
    T u v w = ∑ i : Fin 2, ∑ j : Fin 2,
      u i * v j * T (stdV i) (stdV j) w := by
  conv_lhs => rw [vec_eq_coord u, vec_eq_coord v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, Fin.sum_univ_two, stdV_zero, stdV_one]
  ring

/-- Expansion of a trilinear form in its last two arguments. -/
lemma trilinear_expand_right (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (u v w : V2 K) :
    T u v w = ∑ i : Fin 2, ∑ j : Fin 2,
      v i * w j * T u (stdV i) (stdV j) := by
  conv_lhs => rw [vec_eq_coord v, vec_eq_coord w]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, Fin.sum_univ_two, stdV_zero, stdV_one]
  ring

/-- The four-dimensional space of `2 x 2` coordinate matrices. -/
abbrev B2 (K : Type*) := Fin 2 × Fin 2 → K

/-- Coordinates of the seven-dimensional nilpotent model: degree-one part
`V`, degree-two part `B = V ⊗ V`, and the one-dimensional top power. -/
abbrev N7 (K : Type*) := V2 K × (B2 K × K)

/-- The tensor `u ⊗ v` as a `2 x 2` coordinate matrix. -/
def outer (u v : V2 K) : B2 K :=
  fun p => u p.1 * v p.2

/-- Contraction of a degree-two element `B` with the first factor of a
trilinear form `T`. -/
noncomputable def contractLeft (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (u : V2 K) (B : B2 K) : K :=
  ∑ p : Fin 2 × Fin 2, B p * T u (stdV p.1) (stdV p.2)

/-- Contraction of a degree-two element `A` with the last factor of a
trilinear form `T`. -/
noncomputable def contractRight (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (A : B2 K) (v : V2 K) : K :=
  ∑ p : Fin 2 × Fin 2, A p * T (stdV p.1) (stdV p.2) v

/-- The associative algebra associated with a trilinear form, equation (3.9). -/
noncomputable def nilMul (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (x y : N7 K) : N7 K :=
  (0, (outer x.1 y.1,
    contractLeft T x.1 y.2.1 + contractRight T x.2.1 y.1))

@[simp] lemma outer_zero_left (v : V2 K) : outer (0 : V2 K) v = 0 := by
  funext p
  simp only [outer, Pi.zero_apply, zero_mul]

@[simp] lemma outer_zero_right (u : V2 K) : outer u (0 : V2 K) = 0 := by
  funext p
  simp only [outer, Pi.zero_apply, mul_zero]

@[simp] lemma contractLeft_zero_left
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (B : B2 K) :
    contractLeft T 0 B = 0 := by
  simp only [contractLeft, map_zero, LinearMap.zero_apply, mul_zero, Finset.sum_const_zero]

@[simp] lemma contractRight_zero_right
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (A : B2 K) :
    contractRight T A 0 = 0 := by
  simp only [contractRight, map_zero, mul_zero, Finset.sum_const_zero]

lemma contractRight_outer (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (u v w : V2 K) : contractRight T (outer u v) w = T u v w := by
  simp only [contractRight, outer]
  rw [Fintype.sum_prod_type]
  exact (trilinear_expand_left T u v w).symm

lemma contractLeft_outer (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (u v w : V2 K) : contractLeft T u (outer v w) = T u v w := by
  simp only [contractLeft, outer]
  rw [Fintype.sum_prod_type]
  exact (trilinear_expand_right T u v w).symm

/-- Associativity of the multiplication attached to any trilinear form. -/
lemma nilMul_assoc (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (x y z : N7 K) : nilMul T (nilMul T x y) z = nilMul T x (nilMul T y z) := by
  rcases x with ⟨u, A, s⟩
  rcases y with ⟨v, B, t⟩
  rcases z with ⟨w, C, r⟩
  simp only [nilMul, outer_zero_left, outer_zero_right, contractLeft_zero_left,
    contractRight_zero_right, contractRight_outer, contractLeft_outer,
    zero_add, add_zero]



lemma exists_coord_ne_zero {f : V2 K →ₗ[K] K} (hf : f ≠ 0) :
    ∃ i : Fin 2, f (stdV i) ≠ 0 := by
  by_contra h
  apply hf
  apply LinearMap.ext
  intro u
  have h0 : f (stdV (0 : Fin 2)) = 0 := by
    by_contra h0
    exact h ⟨0, h0⟩
  have h1 : f (stdV (1 : Fin 2)) = 0 := by
    by_contra h1
    exact h ⟨1, h1⟩
  have hu := apply_eq_coord f u
  rw [show f v0 = 0 from by simpa only [stdV_zero] using h0,
    show f v1 = 0 from by simpa only [stdV_one] using h1] at hu
  simpa only [LinearMap.zero_apply, mul_zero, add_zero] using hu

lemma outer_forall_right_eq_zero {u : V2 K}
    (h : ∀ v : V2 K, outer u v = 0) : u = 0 := by
  have h0 := congrFun (h v0) ((0 : Fin 2), (0 : Fin 2))
  have h1 := congrFun (h v0) ((1 : Fin 2), (0 : Fin 2))
  simp only [outer, Pi.zero_apply, v0_zero, mul_one] at h0 h1
  funext i
  fin_cases i
  · exact h0
  · exact h1

lemma outer_forall_left_eq_zero {v : V2 K}
    (h : ∀ u : V2 K, outer u v = 0) : v = 0 := by
  have h0 := congrFun (h v0) ((0 : Fin 2), (0 : Fin 2))
  have h1 := congrFun (h v0) ((0 : Fin 2), (1 : Fin 2))
  simp only [outer, Pi.zero_apply, v0_zero, v0_one, one_mul, zero_mul] at h0 h1
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- Linear functional on `B2 K` given by contraction with two covectors. -/
noncomputable def coeffMN (m n : V2 K →ₗ[K] K) : B2 K →ₗ[K] K where
  toFun A := ∑ p : Fin 2 × Fin 2,
    A p * (m (stdV p.1) * n (stdV p.2))
  map_add' A B := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [RingHom.id_apply]

lemma coeffMN_ne_zero {m n : V2 K →ₗ[K] K} (hm : m ≠ 0) (hn : n ≠ 0) :
    coeffMN m n ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hm
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hn
  intro hzero
  have hval := congrArg
    (fun F : B2 K →ₗ[K] K => F (Pi.single (i, j) (1 : K))) hzero
  simp only [coeffMN, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.zero_apply] at hval
  rw [Fintype.sum_eq_single (i, j)] at hval
  · simp only [Pi.single_eq_same, one_mul] at hval
    exact mul_ne_zero hi hj hval
  · intro p hp
    simp only [Pi.single_eq_of_ne hp, zero_mul]

noncomputable def coeffNL (n l : V2 K →ₗ[K] K) : B2 K →ₗ[K] K where
  toFun B := ∑ p : Fin 2 × Fin 2,
    B p * (n (stdV p.1) * l (stdV p.2))
  map_add' A B := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [RingHom.id_apply]

lemma contractRight_pure (m n l : V2 K →ₗ[K] K) (A : B2 K) (v : V2 K) :
    contractRight (pure3 m n l) A v = coeffMN m n A * l v := by
  simp only [contractRight, coeffMN, LinearMap.coe_mk, AddHom.coe_mk, pure3_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  ring

lemma contractLeft_pure (m n l : V2 K →ₗ[K] K) (u : V2 K) (B : B2 K) :
    contractLeft (pure3 m n l) u B = m u * coeffNL n l B := by
  simp only [contractLeft, coeffNL, LinearMap.coe_mk, AddHom.coe_mk, pure3_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

lemma mem_leftAnn_pure (m n l : V2 K →ₗ[K] K) (hl : l ≠ 0) (x : N7 K) :
    (∀ y : N7 K, nilMul (pure3 m n l) x y = 0) ↔
      x.1 = 0 ∧ coeffMN m n x.2.1 = 0 := by
  constructor
  · intro hx
    have houter : ∀ v : V2 K, outer x.1 v = 0 := by
      intro v
      have hy := hx (v, (0, 0))
      have hB := congrArg (fun z : N7 K => z.2.1) hy
      have hz : (0 : N7 K).2.1 = (0 : B2 K) := rfl
      simp only [nilMul, contractLeft_zero_left, add_zero, hz] at hB
      exact hB
    have hx1 : x.1 = 0 := outer_forall_right_eq_zero houter
    have hscalar : ∀ v : V2 K,
        contractLeft (pure3 m n l) x.1 0 +
          contractRight (pure3 m n l) x.2.1 v = 0 := by
      intro v
      have hy := hx (v, (0, 0))
      have hS := congrArg (fun z : N7 K => z.2.2) hy
      have hz : (0 : N7 K).2.2 = (0 : K) := rfl
      simp only [nilMul, hz] at hS
      exact hS
    have hright : ∀ v : V2 K, coeffMN m n x.2.1 * l v = 0 := by
      intro v
      have hv := hscalar v
      rw [hx1, contractLeft_zero_left, zero_add, contractRight_pure] at hv
      exact hv
    obtain ⟨v0l, hv0l⟩ := exists_apply_ne_zero hl
    have hprod := hright v0l
    exact ⟨hx1, (mul_eq_zero.mp hprod).resolve_right hv0l⟩
  · rintro ⟨hx1, hcoef⟩ y
    rcases y with ⟨v, B, t⟩
    simp only [nilMul, hx1, outer_zero_left, contractLeft_zero_left,
      contractRight_pure, hcoef, zero_mul, add_zero]
    rfl
  
lemma mem_rightAnn_pure (m n l : V2 K →ₗ[K] K) (hm : m ≠ 0) (y : N7 K) :
    (∀ x : N7 K, nilMul (pure3 m n l) x y = 0) ↔
      y.1 = 0 ∧ coeffNL n l y.2.1 = 0 := by
  constructor
  · intro hy
    have houter : ∀ u : V2 K, outer u y.1 = 0 := by
      intro u
      have hx := hy (u, (0, 0))
      have hB := congrArg (fun z : N7 K => z.2.1) hx
      have hz : (0 : N7 K).2.1 = (0 : B2 K) := rfl
      simp only [nilMul, contractRight_zero_right, add_zero, hz] at hB
      exact hB
    have hy1 : y.1 = 0 := outer_forall_left_eq_zero houter
    have hscalar : ∀ u : V2 K,
        contractLeft (pure3 m n l) u y.2.1 +
          contractRight (pure3 m n l) 0 y.1 = 0 := by
      intro u
      have hx := hy (u, (0, 0))
      have hS := congrArg (fun z : N7 K => z.2.2) hx
      have hz : (0 : N7 K).2.2 = (0 : K) := rfl
      simp only [nilMul, hz] at hS
      exact hS
    have hleft : ∀ u : V2 K, m u * coeffNL n l y.2.1 = 0 := by
      intro u
      have hu := hscalar u
      rw [hy1, contractRight_zero_right, add_zero, contractLeft_pure] at hu
      exact hu
    obtain ⟨u0m, hu0m⟩ := exists_apply_ne_zero hm
    have hprod := hleft u0m
    exact ⟨hy1, (mul_eq_zero.mp hprod).resolve_left hu0m⟩
  · rintro ⟨hy1, hcoef⟩ x
    rcases x with ⟨u, A, s⟩
    simp only [nilMul, hy1, outer_zero_right, contractRight_zero_right,
      contractLeft_pure, hcoef, mul_zero, add_zero]
    rfl



lemma exists_apply_ne_zero_gen {M : Type*} [AddCommGroup M] [Module K M]
    {f : M →ₗ[K] K} (hf : f ≠ 0) : ∃ x : M, f x ≠ 0 := by
  by_contra h
  apply hf
  apply LinearMap.ext
  intro x
  by_contra hx
  exact h ⟨x, hx⟩

/-- Projection of the seven-dimensional model to its degree-one component. -/
def fstV : N7 K →ₗ[K] V2 K where
  toFun x := x.1
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

/-- Projection of the seven-dimensional model to its degree-two component. -/
def sndB : N7 K →ₗ[K] B2 K where
  toFun x := x.2.1
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

noncomputable def leftProj (m n : V2 K →ₗ[K] K) : N7 K →ₗ[K] (V2 K × K) :=
  LinearMap.prod fstV ((coeffMN m n).comp sndB)

noncomputable def rightProj (n l : V2 K →ₗ[K] K) : N7 K →ₗ[K] (V2 K × K) :=
  LinearMap.prod fstV ((coeffNL n l).comp sndB)

@[simp] lemma leftProj_apply (m n : V2 K →ₗ[K] K) (x : N7 K) :
    leftProj m n x = (x.1, coeffMN m n x.2.1) := rfl

@[simp] lemma rightProj_apply (n l : V2 K →ₗ[K] K) (x : N7 K) :
    rightProj n l x = (x.1, coeffNL n l x.2.1) := rfl

lemma coeffMN_surjective {m n : V2 K →ₗ[K] K} (hm : m ≠ 0) (hn : n ≠ 0) :
    Function.Surjective (coeffMN m n) := by
  intro c
  obtain ⟨A0, hA0⟩ := exists_apply_ne_zero_gen (coeffMN_ne_zero hm hn)
  refine ⟨(c * (coeffMN m n A0)⁻¹) • A0, ?_⟩
  simp only [map_smul, smul_eq_mul]
  calc
    c * (coeffMN m n A0)⁻¹ * coeffMN m n A0
        = c * ((coeffMN m n A0)⁻¹ * coeffMN m n A0) := by ring
    _ = c := by rw [inv_mul_cancel₀ hA0, mul_one]

lemma coeffNL_ne_zero {n l : V2 K →ₗ[K] K} (hn : n ≠ 0) (hl : l ≠ 0) :
    coeffNL n l ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hn
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hl
  intro hzero
  have hval := congrArg
    (fun F : B2 K →ₗ[K] K => F (Pi.single (i, j) (1 : K))) hzero
  simp only [coeffNL, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.zero_apply] at hval
  rw [Fintype.sum_eq_single (i, j)] at hval
  · simp only [Pi.single_eq_same, one_mul] at hval
    exact mul_ne_zero hi hj hval
  · intro p hp
    simp only [Pi.single_eq_of_ne hp, zero_mul]

lemma coeffNL_surjective {n l : V2 K →ₗ[K] K} (hn : n ≠ 0) (hl : l ≠ 0) :
    Function.Surjective (coeffNL n l) := by
  intro c
  obtain ⟨A0, hA0⟩ := exists_apply_ne_zero_gen (coeffNL_ne_zero hn hl)
  refine ⟨(c * (coeffNL n l A0)⁻¹) • A0, ?_⟩
  simp only [map_smul, smul_eq_mul]
  calc
    c * (coeffNL n l A0)⁻¹ * coeffNL n l A0
        = c * ((coeffNL n l A0)⁻¹ * coeffNL n l A0) := by ring
    _ = c := by rw [inv_mul_cancel₀ hA0, mul_one]

lemma leftProj_surjective {m n : V2 K →ₗ[K] K} (hm : m ≠ 0) (hn : n ≠ 0) :
    Function.Surjective (leftProj m n) := by
  intro p
  rcases p with ⟨v, c⟩
  obtain ⟨A, hA⟩ := coeffMN_surjective hm hn c
  refine ⟨(v, (A, 0)), ?_⟩
  simp only [leftProj_apply, hA]

lemma rightProj_surjective {n l : V2 K →ₗ[K] K} (hn : n ≠ 0) (hl : l ≠ 0) :
    Function.Surjective (rightProj n l) := by
  intro p
  rcases p with ⟨v, c⟩
  obtain ⟨A, hA⟩ := coeffNL_surjective hn hl c
  refine ⟨(v, (A, 0)), ?_⟩
  simp only [rightProj_apply, hA]

lemma finrank_N7 : Module.finrank K (N7 K) = 7 := by
  simp only [N7, Module.finrank_prod, V2, B2, Module.finrank_pi,
    Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin]
  norm_num

lemma finrank_codomain_proj : Module.finrank K (V2 K × K) = 3 := by
  simp only [Module.finrank_prod, V2, Module.finrank_fin_fun]
  norm_num

lemma finrank_ker_leftProj {m n : V2 K →ₗ[K] K} (hm : m ≠ 0) (hn : n ≠ 0) :
    Module.finrank K ↥(LinearMap.ker (leftProj m n)) = 4 := by
  let f := leftProj m n
  have hsurj := leftProj_surjective hm hn
  have htop : f.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hfr : Module.finrank K ↥f.range = 3 := by
    rw [htop, finrank_top]
    exact finrank_codomain_proj
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hfr, finrank_N7] at hrn
  linarith

lemma finrank_ker_rightProj {n l : V2 K →ₗ[K] K} (hn : n ≠ 0) (hl : l ≠ 0) :
    Module.finrank K ↥(LinearMap.ker (rightProj n l)) = 4 := by
  let f := rightProj n l
  have hsurj := rightProj_surjective hn hl
  have htop : f.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hfr : Module.finrank K ↥f.range = 3 := by
    rw [htop, finrank_top]
    exact finrank_codomain_proj
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hfr, finrank_N7] at hrn
  linarith

lemma mem_ker_leftProj_iff {m n : V2 K →ₗ[K] K} (x : N7 K) :
    x ∈ LinearMap.ker (leftProj m n) ↔
      x.1 = 0 ∧ coeffMN m n x.2.1 = 0 := by
  rw [LinearMap.mem_ker, leftProj_apply]
  change (x.1, coeffMN m n x.2.1) = ((0 : V2 K), (0 : K)) ↔
    x.1 = (0 : V2 K) ∧ coeffMN m n x.2.1 = (0 : K)
  rw [Prod.mk.injEq]

lemma mem_ker_rightProj_iff {n l : V2 K →ₗ[K] K} (y : N7 K) :
    y ∈ LinearMap.ker (rightProj n l) ↔
      y.1 = 0 ∧ coeffNL n l y.2.1 = 0 := by
  rw [LinearMap.mem_ker, rightProj_apply]
  change (y.1, coeffNL n l y.2.1) = ((0 : V2 K), (0 : K)) ↔
    y.1 = (0 : V2 K) ∧ coeffNL n l y.2.1 = (0 : K)
  rw [Prod.mk.injEq]

lemma leftAnn_iff_mem_ker_leftProj (m n l : V2 K →ₗ[K] K) (hl : l ≠ 0)
    (x : N7 K) :
    (∀ y : N7 K, nilMul (pure3 m n l) x y = 0) ↔
      x ∈ LinearMap.ker (leftProj m n) := by
  rw [mem_leftAnn_pure m n l hl x, mem_ker_leftProj_iff x]

lemma rightAnn_iff_mem_ker_rightProj (m n l : V2 K →ₗ[K] K) (hm : m ≠ 0)
    (y : N7 K) :
    (∀ x : N7 K, nilMul (pure3 m n l) x y = 0) ↔
      y ∈ LinearMap.ker (rightProj n l) := by
  rw [mem_rightAnn_pure m n l hm y, mem_ker_rightProj_iff y]

/-- For a pure nonzero trilinear tensor, the left annihilator in the
constructed seven-dimensional algebra has dimension four. -/
theorem finrank_leftAnn_pure {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0) :
    Module.finrank K ↥(LinearMap.ker (leftProj m n)) = 4 :=
  finrank_ker_leftProj hm hn

/-- For a pure nonzero trilinear tensor, the right annihilator in the
constructed seven-dimensional algebra has dimension four. -/
theorem finrank_rightAnn_pure {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0) :
    Module.finrank K ↥(LinearMap.ker (rightProj n l)) = 4 :=
  finrank_ker_rightProj hn hl



@[simp] lemma contractRight_zero_left
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (v : V2 K) :
    contractRight T 0 v = 0 := by
  simp only [contractRight, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

/-- A product of three elements lies in the one-dimensional top component
(the degree-one and degree-two components vanish). -/
lemma nilMul_three_top (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (x y z : N7 K) :
    (nilMul T (nilMul T x y) z).1 = 0 ∧
      (nilMul T (nilMul T x y) z).2.1 = 0 := by
  simp only [nilMul, outer_zero_left]
  exact ⟨trivial, trivial⟩

/-- A product of four elements in the algebra attached to any trilinear form
vanishes, i.e. `A^4 = 0`. -/
theorem nilMul_four_zero (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (x y z w : N7 K) :
    nilMul T (nilMul T (nilMul T x y) z) w = 0 := by
  obtain ⟨hV, hB⟩ := nilMul_three_top T x y z
  simp only [nilMul, hV, hB, outer_zero_left, contractLeft_zero_left,
    contractRight_zero_left, add_zero]
  rfl



/-- For a pure tensor with nonzero factors, some triple product in the
constructed algebra is nonzero; since every triple product lies in the
one-dimensional top component, this gives `dim A^3 = 1`. -/
theorem exists_nilMul_three_ne_zero_pure {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0) :
    ∃ x y z : N7 K,
      nilMul (pure3 m n l) (nilMul (pure3 m n l) x y) z ≠ 0 := by
  obtain ⟨um, hum⟩ := exists_apply_ne_zero hm
  obtain ⟨vn, hvn⟩ := exists_apply_ne_zero hn
  obtain ⟨wl, hwl⟩ := exists_apply_ne_zero hl
  let x : N7 K := (um, (0, 0))
  let y : N7 K := (vn, (0, 0))
  let z : N7 K := (wl, (0, 0))
  refine ⟨x, y, z, ?_⟩
  intro hzero
  have hscalar : (nilMul (pure3 m n l)
      (nilMul (pure3 m n l) x y) z).2.2 = m um * n vn * l wl := by
    simp only [x, y, z, nilMul, contractLeft_zero_left, contractRight_zero_left,
      zero_add, contractRight_outer, pure3_apply]
  have hcomp := congrArg (fun w : N7 K => w.2.2) hzero
  have hz : (0 : N7 K).2.2 = (0 : K) := rfl
  rw [hz, hscalar] at hcomp
  exact mul_ne_zero (mul_ne_zero hum hvn) hwl hcomp



/-- Standard coordinate matrix unit in `B2 K`. -/
def unitB (i j : Fin 2) : B2 K := Pi.single (i, j) (1 : K)

lemma coeffMN_unitB (m n : V2 K →ₗ[K] K) (i j : Fin 2) :
    coeffMN m n (unitB i j) = m (stdV i) * n (stdV j) := by
  simp only [coeffMN, LinearMap.coe_mk, AddHom.coe_mk, unitB]
  rw [Fintype.sum_eq_single (i, j)]
  · simp only [Pi.single_eq_same, one_mul]
  · intro p hp
    simp only [Pi.single_eq_of_ne hp, zero_mul]

lemma coeffNL_unitB (n l : V2 K →ₗ[K] K) (i j : Fin 2) :
    coeffNL n l (unitB i j) = n (stdV i) * l (stdV j) := by
  simp only [coeffNL, LinearMap.coe_mk, AddHom.coe_mk, unitB]
  rw [Fintype.sum_eq_single (i, j)]
  · simp only [Pi.single_eq_same, one_mul]
  · intro p hp
    simp only [Pi.single_eq_of_ne hp, zero_mul]

@[simp] lemma e0c_stdV_zero : e0c (stdV (0 : Fin 2)) = (1 : K) := by
  simp only [e0c, LinearMap.proj_apply, stdV_zero, v0_zero]

@[simp] lemma e0c_stdV_one : e0c (stdV (1 : Fin 2)) = (0 : K) := by
  simp only [e0c, LinearMap.proj_apply, stdV_zero, stdV_one, v1_zero]

@[simp] lemma e1c_stdV_zero : e1c (stdV (0 : Fin 2)) = (0 : K) := by
  simp only [e1c, LinearMap.proj_apply, stdV_zero, stdV_one, v0_one]

@[simp] lemma e1c_stdV_one : e1c (stdV (1 : Fin 2)) = (1 : K) := by
  simp only [e1c, LinearMap.proj_apply, stdV_zero, stdV_one, v1_one]

noncomputable def pairProj (m n l : V2 K →ₗ[K] K) : B2 K →ₗ[K] (K × K) :=
  LinearMap.prod (coeffMN m n) (coeffNL n l)

@[simp] lemma pairProj_apply (m n l : V2 K →ₗ[K] K) (A : B2 K) :
    pairProj m n l A = (coeffMN m n A, coeffNL n l A) := rfl

noncomputable def twoProj (m n l : V2 K →ₗ[K] K) :
    N7 K →ₗ[K] (V2 K × (K × K)) :=
  LinearMap.prod fstV ((pairProj m n l).comp sndB)

@[simp] lemma twoProj_apply (m n l : V2 K →ₗ[K] K) (x : N7 K) :
    twoProj m n l x =
      (x.1, (coeffMN m n x.2.1, coeffNL n l x.2.1)) := rfl

lemma pairProj_surjective_MN :
    Function.Surjective (pairProj (e0c (K := K)) e0c e1c) := by
  intro p
  rcases p with ⟨c, d⟩
  refine ⟨c • unitB 0 0 + d • unitB 0 1, ?_⟩
  simp only [pairProj_apply, map_add, map_smul, coeffMN_unitB, coeffNL_unitB,
    e0c_stdV_zero, e0c_stdV_one, e1c_stdV_zero, e1c_stdV_one, smul_eq_mul,
    Prod.smul_mk, Prod.mk_add_mk, mul_one, mul_zero, one_mul, zero_mul,
    add_zero, zero_add]

lemma pairProj_surjective_ML :
    Function.Surjective (pairProj (e0c (K := K)) e1c e0c) := by
  intro p
  rcases p with ⟨c, d⟩
  refine ⟨c • unitB 0 1 + d • unitB 1 0, ?_⟩
  simp only [pairProj_apply, map_add, map_smul, coeffMN_unitB, coeffNL_unitB,
    e0c_stdV_zero, e0c_stdV_one, e1c_stdV_zero, e1c_stdV_one, smul_eq_mul,
    Prod.smul_mk, Prod.mk_add_mk, mul_one, mul_zero, one_mul, zero_mul,
    add_zero, zero_add]

lemma pairProj_surjective_NL :
    Function.Surjective (pairProj (e1c (K := K)) e0c e0c) := by
  intro p
  rcases p with ⟨c, d⟩
  refine ⟨c • unitB 1 0 + d • unitB 0 0, ?_⟩
  simp only [pairProj_apply, map_add, map_smul, coeffMN_unitB, coeffNL_unitB,
    e0c_stdV_zero, e0c_stdV_one, e1c_stdV_zero, e1c_stdV_one, smul_eq_mul,
    Prod.smul_mk, Prod.mk_add_mk, mul_one, mul_zero, one_mul, zero_mul,
    add_zero, zero_add]

lemma pairProj_surjective_dist :
    Function.Surjective (pairProj (e0c (K := K)) e1c (e0c + e1c)) := by
  intro p
  rcases p with ⟨c, d⟩
  refine ⟨c • unitB 0 1 + d • unitB 1 0, ?_⟩
  simp only [pairProj_apply, map_add, map_smul, coeffMN_unitB, coeffNL_unitB,
    LinearMap.add_apply, e0c_stdV_zero, e0c_stdV_one, e1c_stdV_zero, e1c_stdV_one,
    smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, mul_one, mul_zero, one_mul, zero_mul,
    add_zero, zero_add]

lemma twoProj_surjective_of_pair {m n l : V2 K →ₗ[K] K}
    (h : Function.Surjective (pairProj m n l)) :
    Function.Surjective (twoProj m n l) := by
  intro p
  rcases p with ⟨v, cd⟩
  obtain ⟨A, hA⟩ := h cd
  refine ⟨(v, (A, 0)), ?_⟩
  rw [twoProj_apply]
  change (v, pairProj m n l A) = (v, cd)
  rw [hA]

lemma finrank_twoCodomain :
    Module.finrank K (V2 K × (K × K)) = 4 := by
  simp only [Module.finrank_prod, V2, Module.finrank_fin_fun]
  norm_num

lemma finrank_ker_twoProj_of_pair_surjective {m n l : V2 K →ₗ[K] K}
    (h : Function.Surjective (pairProj m n l)) :
    Module.finrank K ↥(LinearMap.ker (twoProj m n l)) = 3 := by
  let f := twoProj m n l
  have hsurj := twoProj_surjective_of_pair h
  have htop : f.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hfr : Module.finrank K ↥f.range = 4 := by
    rw [htop, finrank_top]
    exact finrank_twoCodomain
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hfr, finrank_N7] at hrn
  linarith

lemma mem_twoAnn_pure (m n l : V2 K →ₗ[K] K)
    (hm : m ≠ 0) (hl : l ≠ 0) (x : N7 K) :
    ((∀ y : N7 K, nilMul (pure3 m n l) x y = 0) ∧
      (∀ y : N7 K, nilMul (pure3 m n l) y x = 0)) ↔
      x.1 = 0 ∧ coeffMN m n x.2.1 = 0 ∧ coeffNL n l x.2.1 = 0 := by
  rw [mem_leftAnn_pure m n l hl x, mem_rightAnn_pure m n l hm x]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩

lemma coeffNL_e0_e0_eq_MN : coeffNL (e0c (K := K)) e0c = coeffMN e0c e0c := by
  apply LinearMap.ext
  intro A
  simp only [coeffMN, coeffNL, LinearMap.coe_mk, AddHom.coe_mk]

lemma ker_twoProj_all_eq_ker_leftProj :
    LinearMap.ker (twoProj (e0c (K := K)) e0c e0c) =
      LinearMap.ker (leftProj e0c e0c) := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, twoProj_apply, leftProj_apply]
  change (x.1, (coeffMN e0c e0c x.2.1, coeffNL e0c e0c x.2.1)) =
      ((0 : V2 K), ((0 : K), (0 : K))) ↔
    (x.1, coeffMN e0c e0c x.2.1) = ((0 : V2 K), (0 : K))
  rw [coeffNL_e0_e0_eq_MN]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2, h2⟩

theorem finrank_twoAnn_formAll :
    Module.finrank K ↥(LinearMap.ker (twoProj (e0c (K := K)) e0c e0c)) = 4 := by
  rw [ker_twoProj_all_eq_ker_leftProj]
  exact finrank_leftAnn_pure e0c_ne_zero e0c_ne_zero e0c_ne_zero

theorem finrank_twoAnn_formMN :
    Module.finrank K ↥(LinearMap.ker (twoProj (e0c (K := K)) e0c e1c)) = 3 :=
  finrank_ker_twoProj_of_pair_surjective pairProj_surjective_MN

theorem finrank_twoAnn_formML :
    Module.finrank K ↥(LinearMap.ker (twoProj (e0c (K := K)) e1c e0c)) = 3 :=
  finrank_ker_twoProj_of_pair_surjective pairProj_surjective_ML

theorem finrank_twoAnn_formNL :
    Module.finrank K ↥(LinearMap.ker (twoProj (e1c (K := K)) e0c e0c)) = 3 :=
  finrank_ker_twoProj_of_pair_surjective pairProj_surjective_NL

theorem finrank_twoAnn_formDist :
    Module.finrank K ↥(LinearMap.ker (twoProj (e0c (K := K)) e1c (e0c + e1c))) = 3 :=
  finrank_ker_twoProj_of_pair_surjective pairProj_surjective_dist

/-- Contraction with a zero degree-two element vanishes. -/
@[simp] lemma contractLeft_zero_right
    (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (u : V2 K) :
    contractLeft T u 0 = 0 := by
  simp only [contractLeft, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero]

/-- Span of pairwise products in the algebra attached to `T` (the square
`A^2`). -/
noncomputable def nilSquareSpan (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) :
    Submodule K (N7 K) :=
  Submodule.span K {z : N7 K | ∃ x y : N7 K, z = nilMul T x y}

/-- Span of triple products in the algebra attached to `T` (the cube
`A^3`). -/
noncomputable def nilCubeSpan (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) :
    Submodule K (N7 K) :=
  Submodule.span K {z : N7 K | ∃ x y w : N7 K,
    z = nilMul T (nilMul T x y) w}

/-- Span of quadruple products in the algebra attached to `T` (`A^4`). -/
noncomputable def nilQuarticSpan (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) :
    Submodule K (N7 K) :=
  Submodule.span K {z : N7 K | ∃ x y w v : N7 K,
    z = nilMul T (nilMul T (nilMul T x y) w) v}

lemma nilMul_first_zero (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (x y : N7 K) : (nilMul T x y).1 = 0 := rfl

lemma B_eq_sum_outer_std (B : B2 K) :
    B = ∑ i : Fin 2, ∑ j : Fin 2,
      B (i, j) • outer (stdV i) (stdV j) := by
  funext p
  obtain ⟨r, s⟩ := p
  fin_cases r <;> fin_cases s <;>
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, outer, stdV_zero, stdV_one, Fin.zero_eta, Fin.mk_one,
      v0_zero, v0_one, v1_zero, v1_one,
      mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]

lemma nilMul_std_std (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (i j : Fin 2) :
    nilMul T (stdV i, (0, 0)) (stdV j, (0, 0)) =
      (0, (outer (stdV i) (stdV j), 0)) := by
  simp only [nilMul, contractLeft_zero_right, contractRight_zero_left, add_zero]

lemma nilMul_vec_B (m n l : V2 K →ₗ[K] K) (u : V2 K) (B : B2 K) :
    nilMul (pure3 m n l) (u, (0, 0)) (0, (B, 0)) =
      (0, ((0 : B2 K), m u * coeffNL n l B)) := by
  simp only [nilMul, outer_zero_right, contractLeft_pure,
    contractRight_zero_left, add_zero]

lemma nilMul_std_std_mem (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) (i j : Fin 2) :
    (0, (outer (stdV i) (stdV j), 0)) ∈ nilSquareSpan T := by
  apply Submodule.subset_span
  refine ⟨(stdV i, (0, 0)), (stdV j, (0, 0)), ?_⟩
  rw [nilMul_std_std]

lemma zero_B_mem_nilSquareSpan (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K)
    (B : B2 K) : (0, (B, 0)) ∈ nilSquareSpan T := by
  have hsum : (0, (B, 0)) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        B (i, j) • ((0 : V2 K), (outer (stdV i) (stdV j), (0 : K))) := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, smul_zero,
        Finset.sum_const_zero]
    · apply Prod.ext
      · simp only [Prod.snd_sum, Prod.smul_snd, Prod.fst_sum, Prod.smul_fst,
          Prod.fst_zero, smul_zero, Finset.sum_const_zero]
        exact B_eq_sum_outer_std B
      · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, smul_zero,
          Finset.sum_const_zero]
  rw [hsum]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.smul_mem _ _ (nilMul_std_std_mem T i j)

lemma scalar_mem_nilSquareSpan_pure {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0) (s : K) :
    (0, ((0 : B2 K), s)) ∈ nilSquareSpan (pure3 m n l) := by
  obtain ⟨u, hu⟩ := exists_apply_ne_zero hm
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hn
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hl
  let c : K := m u * coeffNL n l (unitB i j)
  have hc : c ≠ 0 := by
    have hcoef : coeffNL n l (unitB i j) = n (stdV i) * l (stdV j) :=
      coeffNL_unitB n l i j
    exact mul_ne_zero hu (by rw [hcoef]; exact mul_ne_zero hi hj)
  have hprod : ((0 : V2 K), ((0 : B2 K), c)) ∈ nilSquareSpan (pure3 m n l) := by
    apply Submodule.subset_span
    refine ⟨(u, (0, 0)), (0, (unitB i j, 0)), ?_⟩
    rw [nilMul_vec_B]
  have hscaled : (s * c⁻¹) • ((0 : V2 K), ((0 : B2 K), c)) =
      ((0 : V2 K), ((0 : B2 K), s)) := by
    apply Prod.ext
    · simp only [Prod.smul_fst, Prod.fst_zero, smul_zero]
    · apply Prod.ext
      · simp only [Prod.smul_snd, Prod.smul_fst, Prod.fst_zero, smul_zero]
      · simp only [Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
        calc
          s * c⁻¹ * c = s * (c⁻¹ * c) := by ring
          _ = s := by rw [inv_mul_cancel₀ hc, mul_one]
  rw [← hscaled]
  exact Submodule.smul_mem _ _ hprod

lemma ker_fstV_le_nilSquareSpan_pure {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0) :
    LinearMap.ker (fstV (K := K)) ≤ nilSquareSpan (pure3 m n l) := by
  intro x hx
  have hx1 : x.1 = 0 := by
    have hmem : x ∈ LinearMap.ker (fstV (K := K)) := hx
    exact LinearMap.mem_ker.mp hmem
  rcases x with ⟨u, A, s⟩
  simp only at hx1
  subst hx1
  have hB : ((0 : V2 K), (A, (0 : K))) ∈ nilSquareSpan (pure3 m n l) :=
    zero_B_mem_nilSquareSpan _ A
  have hS : ((0 : V2 K), ((0 : B2 K), s)) ∈ nilSquareSpan (pure3 m n l) :=
    scalar_mem_nilSquareSpan_pure hm hn hl s
  have hsum : ((0 : V2 K), (A, (0 : K))) + ((0 : V2 K), ((0 : B2 K), s)) =
      ((0 : V2 K), (A, s)) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_zero, add_zero]
    · apply Prod.ext
      · simp only [Prod.snd_add, Prod.fst_add, Prod.fst_zero, add_zero]
      · simp only [Prod.snd_add, Prod.snd_zero, zero_add]
  rw [← hsum]
  exact Submodule.add_mem _ hB hS

lemma nilSquareSpan_le_ker_fstV (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) :
    nilSquareSpan T ≤ LinearMap.ker (fstV (K := K)) := by
  apply Submodule.span_le.mpr
  rintro z ⟨x, y, rfl⟩
  change nilMul T x y ∈ LinearMap.ker (fstV (K := K))
  rw [LinearMap.mem_ker]
  change (nilMul T x y).1 = (0 : V2 K)
  rw [nilMul_first_zero]

lemma finrank_ker_fstV : Module.finrank K ↥(LinearMap.ker (fstV (K := K))) = 5 := by
  let f := fstV (K := K)
  have hsurj : Function.Surjective f := by
    intro v
    exact ⟨(v, (0, 0)), rfl⟩
  have htop : f.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hfr : Module.finrank K ↥f.range = 2 := by
    rw [htop, finrank_top]
    simp only [V2, Module.finrank_fin_fun]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hfr, finrank_N7] at hrn
  linarith

/-- For a pure nonzero tensor, the square of the constructed algebra is the
five-dimensional hyperplane `{v = 0}`, so `dim A^2 = 5`. -/
theorem finrank_nilSquareSpan_pure {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0) :
    Module.finrank K ↥(nilSquareSpan (pure3 m n l)) = 5 := by
  have heq : nilSquareSpan (pure3 m n l) = LinearMap.ker (fstV (K := K)) :=
    le_antisymm (nilSquareSpan_le_ker_fstV _) (ker_fstV_le_nilSquareSpan_pure hm hn hl)
  rw [heq]
  exact finrank_ker_fstV

/-- The projection onto the degree-one plus degree-two components. -/
def topProj : N7 K →ₗ[K] (V2 K × B2 K) :=
  LinearMap.prod fstV sndB

@[simp] lemma topProj_apply (x : N7 K) : topProj x = (x.1, x.2.1) := rfl

lemma mem_topProj_ker_iff (x : N7 K) :
    x ∈ LinearMap.ker (topProj (K := K)) ↔ x.1 = 0 ∧ x.2.1 = 0 := by
  change topProj x = 0 ↔ x.1 = 0 ∧ x.2.1 = 0
  rw [topProj_apply]
  change (x.1, x.2.1) = ((0 : V2 K), (0 : B2 K)) ↔
    x.1 = (0 : V2 K) ∧ x.2.1 = (0 : B2 K)
  rw [Prod.mk.injEq]

lemma finrank_ker_topProj : Module.finrank K ↥(LinearMap.ker (topProj (K := K))) = 1 := by
  let f := topProj (K := K)
  have hsurj : Function.Surjective f := by
    intro p
    rcases p with ⟨v, B⟩
    exact ⟨(v, (B, 0)), rfl⟩
  have htop : f.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hfr : Module.finrank K ↥f.range = 6 := by
    rw [htop, finrank_top]
    simp only [Module.finrank_prod, V2, B2, Module.finrank_pi,
      Module.finrank_fin_fun, Fintype.card_prod, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hfr, finrank_N7] at hrn
  linarith

lemma nilCubeSpan_le_ker_topProj {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0) :
    nilCubeSpan (pure3 m n l) ≤ LinearMap.ker (topProj (K := K)) := by
  apply Submodule.span_le.mpr
  rintro z ⟨x, y, w, rfl⟩
  change nilMul (pure3 m n l) (nilMul (pure3 m n l) x y) w ∈
    LinearMap.ker (topProj (K := K))
  rw [mem_topProj_ker_iff]
  exact nilMul_three_top (pure3 m n l) x y w

lemma ker_topProj_le_nilCubeSpan_pure {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0) :
    LinearMap.ker (topProj (K := K)) ≤ nilCubeSpan (pure3 m n l) := by
  obtain ⟨x, y, w, hzw⟩ := exists_nilMul_three_ne_zero_pure hm hn hl
  let z : N7 K := nilMul (pure3 m n l) (nilMul (pure3 m n l) x y) w
  have hzmem : z ∈ LinearMap.ker (topProj (K := K)) := by
    rw [mem_topProj_ker_iff]
    exact nilMul_three_top (pure3 m n l) x y w
  have hzV : z.1 = 0 := (mem_topProj_ker_iff z).mp hzmem |>.1
  have hzB : z.2.1 = 0 := (mem_topProj_ker_iff z).mp hzmem |>.2
  have hzs : z.2.2 ≠ 0 := by
    intro hzs0
    apply hzw
    apply Prod.ext
    · exact hzV
    · apply Prod.ext
      · exact hzB
      · simpa only [Prod.snd_zero] using hzs0
  have hzspan : z ∈ nilCubeSpan (pure3 m n l) := by
    apply Submodule.subset_span
    exact ⟨x, y, w, rfl⟩
  intro y hy
  have hyV : y.1 = 0 := (mem_topProj_ker_iff y).mp hy |>.1
  have hyB : y.2.1 = 0 := (mem_topProj_ker_iff y).mp hy |>.2
  have hy_eq : y = (y.2.2 * z.2.2⁻¹) • z := by
    apply Prod.ext
    · simp only [hyV, hzV, Prod.smul_fst, Prod.fst_zero, smul_zero]
    · apply Prod.ext
      · simp only [hyB, hzB, Prod.smul_snd, Prod.smul_fst, Prod.fst_zero, smul_zero]
      · simp only [Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
        have hz_eq : z = (0, ((0 : B2 K), z.2.2)) := by
          apply Prod.ext
          · exact hzV
          · apply Prod.ext
            · exact hzB
            · rfl
        have hy_eq' : y = (0, ((0 : B2 K), y.2.2)) := by
          apply Prod.ext
          · exact hyV
          · apply Prod.ext
            · exact hyB
            · rfl
        rw [hy_eq', hz_eq]
        simp only [Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
        calc
          y.2.2 = y.2.2 * 1 := by rw [mul_one]
          _ = y.2.2 * (z.2.2⁻¹ * z.2.2) := by rw [inv_mul_cancel₀ hzs]
          _ = y.2.2 * z.2.2⁻¹ * z.2.2 := by ring
  rw [hy_eq]
  exact Submodule.smul_mem _ _ hzspan

/-- For a pure nonzero tensor, the cube of the constructed algebra is the
one-dimensional top component, so `dim A^3 = 1`. -/
theorem finrank_nilCubeSpan_pure {m n l : V2 K →ₗ[K] K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hl : l ≠ 0) :
    Module.finrank K ↥(nilCubeSpan (pure3 m n l)) = 1 := by
  have heq : nilCubeSpan (pure3 m n l) = LinearMap.ker (topProj (K := K)) :=
    le_antisymm (nilCubeSpan_le_ker_topProj hm hn hl)
      (ker_topProj_le_nilCubeSpan_pure hm hn hl)
  rw [heq]
  exact finrank_ker_topProj

/-- For any trilinear form, the span of quadruple products vanishes (`A^4 = 0`). -/
theorem nilQuarticSpan_eq_bot (T : V2 K →ₗ[K] V2 K →ₗ[K] V2 K →ₗ[K] K) :
    nilQuarticSpan T = ⊥ := by
  rw [eq_bot_iff]
  apply Submodule.span_le.mpr
  rintro z ⟨x, y, w, v, rfl⟩
  rw [nilMul_four_zero]
  exact Submodule.zero_mem _

end ZpdDim7Nil
