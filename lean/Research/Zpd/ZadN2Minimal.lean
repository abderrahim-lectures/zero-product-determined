import Research.Zpd.ZadBase

open Research.Zpd

/-!
# The zero algebra `N₂`: minimal failure dimension four

This file formalizes Proposition `prop:n2-first-failure` for the zero
`K`-algebra `N₂` with basis `x,y` and all products zero.

* `isZAD_of_finrank_le_three`: every finite-dimensional `N₂`-module of
  dimension at most three is zero action determined, over an arbitrary field.
* `betaM4`, `actM4`: the explicit four-dimensional `N₂`-module `M₄` with
  basis `q₀,q₁,w₀,w₁` and action `x q₀ = w₀`, `x q₁ = w₁`, `y q₀ = w₁`.
* `prop_n2_first_failure_explicit`: `M₄` has `dim K = 6`, `dim Z = 5`,
  defect `1`, and is not zero action determined.
-/

open scoped TensorProduct
open LinearMap

namespace Zpd
namespace Zad
namespace N2

variable {K : Type*} [Field K]


/-- The span of all pure zero-action tensors for a scalar bilinear form. -/
private noncomputable def zeroTmulSpan {X Y : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (b : X →ₗ[K] Y →ₗ[K] K) :
    Submodule K (X ⊗[K] Y) :=
  Submodule.span K {t : X ⊗[K] Y | ∃ x y, b x y = 0 ∧ t = x ⊗ₜ[K] y}

/-- Extracting a scalar from the left tensor factor. -/
private lemma tmul_scale_left {X Y : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (r : K) (x : X) (y : Y) :
    (r • x) ⊗ₜ[K] y = r • (x ⊗ₜ[K] y) := by
  rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul]

/-- Kernel of a scalar bilinear form is spanned by pure zero-action tensors. -/
private lemma ker_lift_bilin_le_span {X Y : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (b : X →ₗ[K] Y →ₗ[K] K) :
    LinearMap.ker (TensorProduct.lift b) ≤ zeroTmulSpan (K := K) b := by
  classical
  by_cases hb : ∃ x y, b x y ≠ 0
  · obtain ⟨x0, y0, hne⟩ := hb
    have hw_ex : ∃ w : X, b w y0 = 1 := by
      refine ⟨(b x0 y0)⁻¹ • x0, ?_⟩
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hne
    obtain ⟨w, hw⟩ := hw_ex
    have key : ∀ (x : X) (y : Y),
        x ⊗ₜ[K] y - b x y • (w ⊗ₜ[K] y0) ∈ zeroTmulSpan (K := K) b := by
      intro x y
      set a : K := b x y0
      set d : K := b w y
      set xx : X := x - a • w
      set yy : Y := y - d • y0
      have hxx_y0 : b xx y0 = 0 := by
        have hxx : xx = x - a • w := rfl
        calc
          b xx y0 = b (x - a • w) y0 := by rw [hxx]
          _ = b x y0 - b (a • w) y0 := by rw [map_sub, LinearMap.sub_apply]
          _ = a - a * b w y0 := by
                rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
          _ = 0 := by rw [hw]; ring
      have hxb_yy : b w yy = 0 := by
        have hyy : yy = y - d • y0 := rfl
        calc
          b w yy = b w (y - d • y0) := by rw [hyy]
          _ = b w y - b w (d • y0) := by rw [map_sub]
          _ = d - d * b w y0 := by
                rw [map_smul, smul_eq_mul]
          _ = 0 := by rw [hw]; ring
      set e : K := b xx yy
      have hval0 : b (xx + w) (yy + (-e) • y0) = 0 := by
        calc
          b (xx + w) (yy + (-e) • y0)
              = b xx (yy + (-e) • y0) + b w (yy + (-e) • y0) := by
                  rw [map_add b xx w, LinearMap.add_apply]
          _ = (b xx yy + b xx ((-e) • y0)) + (b w yy + b w ((-e) • y0)) := by
                  rw [map_add (b xx) yy ((-e) • y0), map_add (b w) yy ((-e) • y0)]
          _ = (b xx yy + (-e) * b xx y0) + (b w yy + (-e) * b w y0) := by
                  rw [map_smul (b xx) (-e) y0, map_smul (b w) (-e) y0,
                    smul_eq_mul, smul_eq_mul]
          _ = 0 := by
                  rw [show b xx yy = e from rfl, hxx_y0, hxb_yy, hw]
                  ring
      have hmem0 : (xx + w) ⊗ₜ[K] (yy + (-e) • y0) ∈ zeroTmulSpan (K := K) b :=
        Submodule.subset_span ⟨xx + w, yy + (-e) • y0, hval0, rfl⟩
      have hmem_xxy0 : xx ⊗ₜ[K] y0 ∈ zeroTmulSpan (K := K) b :=
        Submodule.subset_span ⟨xx, y0, hxx_y0, rfl⟩
      have hmem_xbyy : w ⊗ₜ[K] yy ∈ zeroTmulSpan (K := K) b :=
        Submodule.subset_span ⟨w, yy, hxb_yy, rfl⟩
      have hexp : (xx + w) ⊗ₜ[K] (yy + (-e) • y0) =
          xx ⊗ₜ[K] yy + (-e) • (xx ⊗ₜ[K] y0) + w ⊗ₜ[K] yy +
            (-e) • (w ⊗ₜ[K] y0) := by
        calc
          (xx + w) ⊗ₜ[K] (yy + (-e) • y0)
              = xx ⊗ₜ[K] (yy + (-e) • y0) + w ⊗ₜ[K] (yy + (-e) • y0) :=
                  TensorProduct.add_tmul _ _ _
          _ = (xx ⊗ₜ[K] yy + xx ⊗ₜ[K] ((-e) • y0)) +
                (w ⊗ₜ[K] yy + w ⊗ₜ[K] ((-e) • y0)) := by
                  rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
          _ = (xx ⊗ₜ[K] yy + (-e) • (xx ⊗ₜ[K] y0)) +
                (w ⊗ₜ[K] yy + (-e) • (w ⊗ₜ[K] y0)) := by
                  rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul]
          _ = xx ⊗ₜ[K] yy + (-e) • (xx ⊗ₜ[K] y0) + w ⊗ₜ[K] yy +
                (-e) • (w ⊗ₜ[K] y0) := by
                  abel
      have hmain : xx ⊗ₜ[K] yy - e • (w ⊗ₜ[K] y0) ∈ zeroTmulSpan (K := K) b := by
        have h1 : (-e) • (xx ⊗ₜ[K] y0) ∈ zeroTmulSpan (K := K) b :=
          Submodule.smul_mem _ _ hmem_xxy0
        have hsub := Submodule.sub_mem _ hmem0 h1
        have hsub2 := Submodule.sub_mem _ hsub hmem_xbyy
        have heq : (xx + w) ⊗ₜ[K] (yy + (-e) • y0) -
            (-e) • (xx ⊗ₜ[K] y0) - w ⊗ₜ[K] yy =
            xx ⊗ₜ[K] yy - e • (w ⊗ₜ[K] y0) := by
          rw [hexp]
          rw [neg_smul e (w ⊗ₜ[K] y0)]
          abel
        rwa [heq] at hsub2
      have hxdec : x = a • w + xx := by
        have hxx : xx = x - a • w := rfl
        rw [hxx]
        abel
      have hydec : y = d • y0 + yy := by
        have hyy : yy = y - d • y0 := rfl
        rw [hyy]
        abel
      have hbxy : b x y = a * d + e := by
        conv_lhs => rw [hxdec, hydec]
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
          smul_eq_mul]
        rw [hw, show b w yy = 0 from hxb_yy,
          show b xx y0 = 0 from hxx_y0, show b xx yy = e from rfl]
        ring
      have hxy : x ⊗ₜ[K] y =
          a • (w ⊗ₜ[K] yy) + d • (xx ⊗ₜ[K] y0) + (xx ⊗ₜ[K] yy) +
            (a * d) • (w ⊗ₜ[K] y0) := by
        conv_lhs => rw [hxdec, hydec]
        calc
          (a • w + xx) ⊗ₜ[K] (d • y0 + yy)
              = (a • w) ⊗ₜ[K] (d • y0 + yy) + xx ⊗ₜ[K] (d • y0 + yy) :=
                  TensorProduct.add_tmul _ _ _
          _ = ((a • w) ⊗ₜ[K] (d • y0) + (a • w) ⊗ₜ[K] yy) +
                (xx ⊗ₜ[K] (d • y0) + xx ⊗ₜ[K] yy) := by
                  rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
          _ = ((a * d) • (w ⊗ₜ[K] y0) + a • (w ⊗ₜ[K] yy)) +
                (d • (xx ⊗ₜ[K] y0) + xx ⊗ₜ[K] yy) := by
                  rw [TensorProduct.smul_tmul_smul, tmul_scale_left,
                    TensorProduct.tmul_smul]
          _ = a • (w ⊗ₜ[K] yy) + d • (xx ⊗ₜ[K] y0) + (xx ⊗ₜ[K] yy) +
                (a * d) • (w ⊗ₜ[K] y0) := by
                  abel
      have hmem_a : a • (w ⊗ₜ[K] yy) ∈ zeroTmulSpan (K := K) b :=
        Submodule.smul_mem _ _ hmem_xbyy
      have hmem_d : d • (xx ⊗ₜ[K] y0) ∈ zeroTmulSpan (K := K) b :=
        Submodule.smul_mem _ _ hmem_xxy0
      have hsum : a • (w ⊗ₜ[K] yy) + d • (xx ⊗ₜ[K] y0) +
          (xx ⊗ₜ[K] yy - e • (w ⊗ₜ[K] y0)) ∈ zeroTmulSpan (K := K) b :=
        Submodule.add_mem _ (Submodule.add_mem _ hmem_a hmem_d) hmain
      have heq2 : x ⊗ₜ[K] y - b x y • (w ⊗ₜ[K] y0) =
          a • (w ⊗ₜ[K] yy) + d • (xx ⊗ₜ[K] y0) +
            (xx ⊗ₜ[K] yy - e • (w ⊗ₜ[K] y0)) := by
        rw [hbxy, hxy, add_smul]
        abel
      rwa [heq2]
    intro t ht
    have hlin : ∀ t : X ⊗[K] Y,
        t - (TensorProduct.lift b) t • (w ⊗ₜ[K] y0) ∈ zeroTmulSpan (K := K) b := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul x y =>
          simpa only [TensorProduct.lift.tmul] using key x y
      | add s u hs hu =>
          have hbadd : (TensorProduct.lift b) (s + u) =
              (TensorProduct.lift b) s + (TensorProduct.lift b) u := map_add _ _ _
          have heq : s + u - (TensorProduct.lift b) (s + u) • (w ⊗ₜ[K] y0) =
              (s - (TensorProduct.lift b) s • (w ⊗ₜ[K] y0)) +
                (u - (TensorProduct.lift b) u • (w ⊗ₜ[K] y0)) := by
            rw [hbadd, add_smul]
            abel
          rw [heq]
          exact Submodule.add_mem _ hs hu
    have hzero : (TensorProduct.lift b) t = 0 := ht
    have hteq : t - (TensorProduct.lift b) t • (w ⊗ₜ[K] y0) = t := by
      rw [hzero, zero_smul, sub_zero]
    rw [← hteq]
    exact hlin t
  · have hb0 : ∀ x y, b x y = 0 := by
      intro x y
      by_contra hxy
      exact hb ⟨x, y, hxy⟩
    have htop : zeroTmulSpan (K := K) b = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul x y => exact Submodule.subset_span ⟨x, y, hb0 x y, rfl⟩
      | add s u hs hu => exact Submodule.add_mem _ hs hu
    intro t _
    rw [htop]
    exact Submodule.mem_top



section GeneralN2

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A subspace of dimension at most one has an injective linear functional. -/
private lemma exists_injective_dual_of_finrank_le_one
    {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (h : Module.finrank K U ≤ 1) :
    ∃ φ : U →ₗ[K] K, Function.Injective φ := by
  obtain ⟨u0, hu0⟩ := finrank_le_one_iff.mp h
  by_cases hu : u0 = 0
  · refine ⟨0, ?_⟩
    intro x y _
    have hx : x = 0 := by
      obtain ⟨c, hc⟩ := hu0 x
      rw [← hc, hu, smul_zero]
    have hy : y = 0 := by
      obtain ⟨c, hc⟩ := hu0 y
      rw [← hc, hu, smul_zero]
    rw [hx, hy]
  · obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hu
    refine ⟨φ, ?_⟩
    intro x y hxy
    obtain ⟨c, hc⟩ := hu0 x
    obtain ⟨d, hd⟩ := hu0 y
    have hcφ : φ (c • u0) = c := by
      rw [map_smul, hφ, smul_eq_mul, mul_one]
    have hdφ : φ (d • u0) = d := by
      rw [map_smul, hφ, smul_eq_mul, mul_one]
    have hcd : c = d := by
      have hxy' : φ (c • u0) = φ (d • u0) := by
        rw [hc, hd]
        exact hxy
      rw [hcφ, hdφ] at hxy'
      exact hxy'
    rw [← hc, ← hd, hcd]

/-- When the right factor has dimension at most one, the kernel of any linear
map on the tensor product is spanned by pure zero-action tensors. -/
private lemma ker_tmul_le_span_of_finrank_le_one
    {X Q U0 : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Q] [Module K Q]
    [AddCommGroup U0] [Module K U0] [FiniteDimensional K Q]
    (f : X ⊗[K] Q →ₗ[K] U0) (hQ : Module.finrank K Q ≤ 1) :
    LinearMap.ker f ≤
      Submodule.span K {t : X ⊗[K] Q | ∃ x q, f (x ⊗ₜ[K] q) = 0 ∧ t = x ⊗ₜ[K] q} := by
  obtain ⟨q0, hq0⟩ := finrank_le_one_iff.mp hQ
  have hrep : ∀ t : X ⊗[K] Q, ∃ x : X, t = x ⊗ₜ[K] q0 := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x q =>
        obtain ⟨c, hc⟩ := hq0 q
        refine ⟨c • x, ?_⟩
        calc
          x ⊗ₜ[K] q = x ⊗ₜ[K] (c • q0) := by rw [hc]
          _ = c • (x ⊗ₜ[K] q0) := by rw [TensorProduct.tmul_smul]
          _ = (c • x) ⊗ₜ[K] q0 := by rw [tmul_scale_left]
    | add s u hs hu =>
        obtain ⟨xs, hxs⟩ := hs
        obtain ⟨xu, hxu⟩ := hu
        refine ⟨xs + xu, ?_⟩
        rw [hxs, hxu, TensorProduct.add_tmul]
  intro t ht
  obtain ⟨x, rfl⟩ := hrep t
  apply Submodule.subset_span
  refine ⟨x, q0, ?_, rfl⟩
  exact LinearMap.mem_ker.mp ht

/-- When the target has dimension at most one, the kernel of a linear map on
the tensor product is spanned by pure zero-action tensors. -/
private lemma ker_le_Z_of_finrank_le_one
    {X Q U : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Q] [Module K Q]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (beta : X ⊗[K] Q →ₗ[K] U) (hU : Module.finrank K U ≤ 1) :
    LinearMap.ker beta ≤
      Submodule.span K {t : X ⊗[K] Q | ∃ x q, beta (x ⊗ₜ[K] q) = 0 ∧ t = x ⊗ₜ[K] q} := by
  obtain ⟨φ, hφ⟩ := exists_injective_dual_of_finrank_le_one hU
  let b : X →ₗ[K] Q →ₗ[K] K := TensorProduct.curry (φ.comp beta)
  have hlift : TensorProduct.lift b = φ.comp beta := by
    apply TensorProduct.ext'
    intro x q
    rfl
  have hmain : ∀ s ∈ Submodule.span K {s : X ⊗[K] Q | ∃ x q, b x q = 0 ∧ s = x ⊗ₜ[K] q},
      s ∈ Submodule.span K {t : X ⊗[K] Q | ∃ x q, beta (x ⊗ₜ[K] q) = 0 ∧ t = x ⊗ₜ[K] q} := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
        obtain ⟨x, q, hbzero, rfl⟩ := hs
        apply Submodule.subset_span
        refine ⟨x, q, ?_, rfl⟩
        apply hφ
        have hbzero' : φ (beta (x ⊗ₜ[K] q)) = 0 := hbzero
        rw [hbzero', map_zero]
    | zero => exact Submodule.zero_mem _
    | add s1 s2 _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
    | smul c s _ ih => exact Submodule.smul_mem _ c ih
  intro t ht
  have ht0 : (TensorProduct.lift b) t = 0 := by
    rw [hlift, LinearMap.comp_apply, LinearMap.mem_ker.mp ht, map_zero]
  exact hmain t (ker_lift_bilin_le_span b ht0)

/-- Proposition `prop:n2-first-failure`, general part: every finite-dimensional
module of dimension at most three over the zero algebra `N₂` on two generators
is zero action determined. -/
theorem isZAD_of_finrank_le_three
    (act : (Fin 2 → K) →ₗ[K] V →ₗ[K] V)
    (hN2 : ∀ a b v, act a (act b v) = 0)
    [FiniteDimensional K V] (hV : Module.finrank K V ≤ 3) :
    IsZAD act := by
  rw [isZAD_iff_ker_eq]
  apply le_antisymm ?_ (zadZ_le_zadK act)
  let U : Submodule K V := LinearMap.range (actTensor act)
  have hU_kill : ∀ (a : Fin 2 → K) (u : V), u ∈ U → act a u = 0 := by
    intro a u hu
    obtain ⟨t, rfl⟩ := hu
    induction t using TensorProduct.inductionOn with
    | tmul b v => exact hN2 a b v
    | add s t hs ht =>
        rw [map_add, map_add, hs, ht, add_zero]
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl U
  let pQ : V →ₗ[K] Q := Q.projectionOnto U hQ.symm
  have hpQ_id : ∀ q : Q, pQ (q : V) = q := by
    intro q
    have h := LinearMap.congr_fun (Submodule.projectionOnto_comp_subtype (p := Q) (q := U) hQ.symm) q
    exact h
  have hu_mem : ∀ v : V, v - (pQ v : V) ∈ U := by
    intro v
    have h0 : pQ (v - (pQ v : V)) = 0 := by
      rw [map_sub, hpQ_id (pQ v), sub_self]
    rw [← Submodule.ker_projectionOnto (p := Q) (q := U) hQ.symm]
    exact LinearMap.mem_ker.mpr h0
  let r : (Fin 2 → K) ⊗[K] V →ₗ[K] (Fin 2 → K) ⊗[K] Q :=
    TensorProduct.map LinearMap.id pQ
  let j : (Fin 2 → K) ⊗[K] Q →ₗ[K] (Fin 2 → K) ⊗[K] V :=
    TensorProduct.map LinearMap.id Q.subtype
  let betaV : (Fin 2 → K) ⊗[K] Q →ₗ[K] V := (actTensor act).comp j
  let betaU : (Fin 2 → K) ⊗[K] Q →ₗ[K] U :=
    LinearMap.codRestrict U betaV (fun t => LinearMap.mem_range.mpr ⟨j t, rfl⟩)
  let ZQ : Submodule K ((Fin 2 → K) ⊗[K] Q) :=
    Submodule.span K {t : (Fin 2 → K) ⊗[K] Q |
      ∃ a q, betaU (a ⊗ₜ[K] q) = 0 ∧ t = a ⊗ₜ[K] q}
  have h_factor : ∀ t : (Fin 2 → K) ⊗[K] V,
      (betaU (r t) : V) = actTensor act t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a v =>
        have h1 : r (a ⊗ₜ[K] v) = a ⊗ₜ[K] pQ v := by
          rw [TensorProduct.map_tmul]
          rfl
        have h2 : j (a ⊗ₜ[K] pQ v) = a ⊗ₜ[K] (pQ v : V) := by
          rw [TensorProduct.map_tmul]
          rfl
        have h3 : act a v = act a (pQ v : V) := by
          have hv : v = (pQ v : V) + (v - (pQ v : V)) := by abel
          conv_lhs => rw [hv]
          rw [map_add, hU_kill a _ (hu_mem v), add_zero]
        calc
          (betaU (r (a ⊗ₜ[K] v)) : V) = act a (pQ v : V) := by
            rw [h1]
            change betaV (a ⊗ₜ[K] pQ v) = act a (pQ v : V)
            dsimp only [betaV]
            rw [LinearMap.comp_apply, h2, actTensor_tmul]
          _ = actTensor act (a ⊗ₜ[K] v) := by
            rw [← h3, actTensor_tmul]
    | add s u hs hu =>
        have hleft : (betaU (r (s + u)) : V) =
            (betaU (r s) : V) + (betaU (r u) : V) := by
          rw [map_add r s u, map_add]
          rfl
        rw [hleft, hs, hu, map_add]
  have hWU_zadZ :
      LinearMap.range (TensorProduct.map LinearMap.id U.subtype) ≤ zadZ act := by
    rintro t ⟨s, rfl⟩
    induction s using TensorProduct.inductionOn with
    | tmul a u =>
        change TensorProduct.map LinearMap.id U.subtype (a ⊗ₜ[K] u) ∈ zadZ act
        rw [TensorProduct.map_tmul]
        exact tmul_mem_zadZ act (hU_kill a (u : V) u.2)
    | add s1 s2 hs1 hs2 =>
        rw [map_add]
        exact Submodule.add_mem _ hs1 hs2
  have hjZ : ∀ tQ ∈ ZQ, j tQ ∈ zadZ act := by
    intro tQ ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨a, q, hzero, rfl⟩ := hx
        rw [show j (a ⊗ₜ[K] q) = a ⊗ₜ[K] (q : V) by
          rw [TensorProduct.map_tmul]; rfl]
        apply tmul_mem_zadZ act
        have hzeroV : betaV (a ⊗ₜ[K] q) = 0 := congrArg Subtype.val hzero
        dsimp only [betaV] at hzeroV
        rw [LinearMap.comp_apply,
          show j (a ⊗ₜ[K] q) = a ⊗ₜ[K] (q : V) by
            rw [TensorProduct.map_tmul]; rfl] at hzeroV
        rw [actTensor_tmul] at hzeroV
        exact hzeroV
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy ihx ihy =>
        rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | smul c x hx ih =>
        rw [map_smul]; exact Submodule.smul_mem _ c ih
  have h_decomp : ∀ t : (Fin 2 → K) ⊗[K] V,
      t - j (r t) ∈ LinearMap.range (TensorProduct.map LinearMap.id U.subtype) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a v =>
        have h1 : r (a ⊗ₜ[K] v) = a ⊗ₜ[K] pQ v := by
          rw [TensorProduct.map_tmul]; rfl
        have h2 : j (a ⊗ₜ[K] pQ v) = a ⊗ₜ[K] (pQ v : V) := by
          rw [TensorProduct.map_tmul]; rfl
        have heq : a ⊗ₜ[K] v - j (r (a ⊗ₜ[K] v)) =
            a ⊗ₜ[K] (v - (pQ v : V)) := by
          rw [h1, h2, TensorProduct.tmul_sub]
        rw [heq]
        refine ⟨a ⊗ₜ[K] ⟨v - (pQ v : V), hu_mem v⟩, ?_⟩
        rw [TensorProduct.map_tmul]
        rfl
    | add s u hs hu =>
        have h1 : r (s + u) = r s + r u := map_add r s u
        have h2 : j (r s + r u) = j (r s) + j (r u) := map_add j (r s) (r u)
        have heq : s + u - j (r (s + u)) =
            (s - j (r s)) + (u - j (r u)) := by
          rw [h1, h2]
          abel
        rw [heq]
        exact Submodule.add_mem _ hs hu
  have hdimsum : Module.finrank K U + Module.finrank K Q = Module.finrank K V :=
    Submodule.finrank_add_eq_of_isCompl hQ
  intro t ht
  have ht0 : actTensor act t = 0 := LinearMap.mem_ker.mp ht
  have hrtzero : betaU (r t) = 0 := by
    apply Subtype.ext
    change (betaU (r t) : V) = 0
    rw [h_factor t, ht0]
  have hrtker : r t ∈ LinearMap.ker betaU := LinearMap.mem_ker.mpr hrtzero
  by_cases hQle : Module.finrank K Q ≤ 1
  · have hQker : r t ∈ ZQ :=
      ker_tmul_le_span_of_finrank_le_one betaU hQle hrtker
    have hjmem : j (r t) ∈ zadZ act := hjZ (r t) hQker
    have hsub : t - j (r t) ∈ zadZ act := hWU_zadZ (h_decomp t)
    have hsum : (t - j (r t)) + j (r t) ∈ zadZ act :=
      Submodule.add_mem _ hsub hjmem
    have ht_eq : (t - j (r t)) + j (r t) = t := by abel
    rwa [ht_eq] at hsum
  · by_cases hUle : Module.finrank K U ≤ 1
    · have hUker : r t ∈ ZQ :=
        ker_le_Z_of_finrank_le_one betaU hUle hrtker
      have hjmem : j (r t) ∈ zadZ act := hjZ (r t) hUker
      have hsub : t - j (r t) ∈ zadZ act := hWU_zadZ (h_decomp t)
      have hsum : (t - j (r t)) + j (r t) ∈ zadZ act :=
        Submodule.add_mem _ hsub hjmem
      have ht_eq : (t - j (r t)) + j (r t) = t := by abel
      rwa [ht_eq] at hsum
    · exfalso
      have hQ2 : 2 ≤ Module.finrank K Q :=
        Nat.succ_le_of_lt (Nat.lt_of_not_le hQle)
      have hU2 : 2 ≤ Module.finrank K U :=
        Nat.succ_le_of_lt (Nat.lt_of_not_le hUle)
      have h4 : 4 ≤ Module.finrank K V := by
        calc
          4 = 2 + 2 := by norm_num
          _ ≤ Module.finrank K U + Module.finrank K Q := Nat.add_le_add hU2 hQ2
          _ = Module.finrank K V := hdimsum
      have h43 : (4 : ℕ) ≤ 3 := le_trans h4 hV
      exact absurd h43 (by norm_num)

end GeneralN2

section ProductBeta

variable {N Q U : Type*} [AddCommGroup N] [Module K N]
  [AddCommGroup Q] [Module K Q] [AddCommGroup U] [Module K U]

/-- The action `a · (q,u) = (0, β a q)` associated with a bilinear map
`β : N × Q → U`. -/
noncomputable def productBetaAction (beta : N →ₗ[K] Q →ₗ[K] U) :
    N →ₗ[K] (Q × U) →ₗ[K] (Q × U) :=
  LinearMap.mk₂ K (fun a x => ((0 : Q), beta a x.1))
    (by
      intro a1 a2 x
      ext
      · simp only [Prod.fst_add, add_zero]
      · simp only [Prod.snd_add, map_add, LinearMap.add_apply])
    (by
      intro c a x
      ext
      · simp only [Prod.smul_fst, smul_zero]
      · simp only [Prod.smul_snd, map_smul, LinearMap.smul_apply])
    (by
      intro a x1 x2
      ext
      · simp only [Prod.fst_add, add_zero]
      · simp only [Prod.snd_add, Prod.fst_add, map_add])
    (by
      intro c a x
      ext
      · simp only [Prod.smul_fst, smul_zero]
      · simp only [Prod.smul_snd, Prod.smul_fst, map_smul])

/-- The defining formula of `productBetaAction`. -/
@[simp] lemma productBetaAction_apply (beta : N →ₗ[K] Q →ₗ[K] U)
    (a : N) (x : Q × U) :
    productBetaAction beta a x = ((0 : Q), beta a x.1) := rfl

/-- The action tensor of a product-form module. -/
lemma actTensor_productBetaAction (beta : N →ₗ[K] Q →ₗ[K] U)
    (t : N ⊗[K] (Q × U)) :
    actTensor (productBetaAction beta) t =
      ((0 : Q), (TensorProduct.lift beta) (TensorProduct.prodRight K K N Q U t).1) := by
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
      rcases x with ⟨q, u⟩
      rw [actTensor_tmul, productBetaAction_apply]
      have h : TensorProduct.prodRight K K N Q U (a ⊗ₜ[K] (q, u)) =
          (a ⊗ₜ[K] q, a ⊗ₜ[K] u) := TensorProduct.prodRight_tmul K K N Q U a (q, u)
      rw [h]
      rfl
  | add s t hs ht =>
      calc
        actTensor (productBetaAction beta) (s + t)
            = actTensor (productBetaAction beta) s +
                actTensor (productBetaAction beta) t := map_add _ _ _
        _ = ((0 : Q), (TensorProduct.lift beta)
                (TensorProduct.prodRight K K N Q U s).1) +
              ((0 : Q), (TensorProduct.lift beta)
                (TensorProduct.prodRight K K N Q U t).1) := by rw [hs, ht]
        _ = ((0 : Q), (TensorProduct.lift beta)
                (TensorProduct.prodRight K K N Q U s).1 +
              (TensorProduct.lift beta)
                (TensorProduct.prodRight K K N Q U t).1) := by
              rw [Prod.mk_add_mk, zero_add]
        _ = ((0 : Q), (TensorProduct.lift beta)
                (TensorProduct.prodRight K K N Q U (s + t)).1) := by
              rw [map_add (TensorProduct.prodRight K K N Q U) s t,
                Prod.fst_add, map_add]

/-- The zero-action span of the bilinear map `β`. -/
noncomputable def betaZ (beta : N →ₗ[K] Q →ₗ[K] U) : Submodule K (N ⊗[K] Q) :=
  Submodule.span K {t : N ⊗[K] Q | ∃ a q, beta a q = 0 ∧ t = a ⊗ₜ[K] q}

/-- Under the tensor splitting, `Z` of a product-form module is
`Z(β) × (N ⊗ U)`. -/
lemma map_prodRight_zadZ_productBetaAction (beta : N →ₗ[K] Q →ₗ[K] U) :
    (zadZ (productBetaAction beta)).map
        (TensorProduct.prodRight K K N Q U).toLinearMap =
      (betaZ beta).prod ⊤ := by
  apply le_antisymm
  · rw [zadZ, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, x, hzero, rfl⟩, rfl⟩
    rcases x with ⟨q, u⟩
    have hqzero : beta a q = 0 := by
      have h := congrArg Prod.snd hzero
      change beta a q = (0 : Q × U).2 at h
      have h0 : (0 : Q × U).2 = (0 : U) := rfl
      rw [h0] at h
      exact h
    change (TensorProduct.prodRight K K N Q U (a ⊗ₜ[K] (q, u))) ∈ (betaZ beta).prod ⊤
    rw [TensorProduct.prodRight_tmul]
    exact Submodule.mem_prod.mpr
      ⟨Submodule.subset_span ⟨a, q, hqzero, rfl⟩, Submodule.mem_top⟩
  · rintro ⟨z, tU⟩ hp
    rcases Submodule.mem_prod.mp hp with ⟨hz, htU⟩
    have hz0 : ∀ z' ∈ betaZ beta,
        (z', (0 : N ⊗[K] U)) ∈
          (zadZ (productBetaAction beta)).map
            (TensorProduct.prodRight K K N Q U).toLinearMap := by
      intro z' hz'
      induction hz' using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨a, q, hqzero, rfl⟩ := hx
          refine ⟨a ⊗ₜ[K] (q, (0 : U)), ?_, ?_⟩
          · apply Submodule.subset_span
            refine ⟨a, (q, (0 : U)), ?_, rfl⟩
            rw [productBetaAction_apply]
            change ((0 : Q), beta a q) = ((0 : Q), (0 : U))
            rw [hqzero]
          · change (TensorProduct.prodRight K K N Q U) (a ⊗ₜ[K] (q, (0 : U))) =
                (a ⊗ₜ[K] q, (0 : N ⊗[K] U))
            rw [TensorProduct.prodRight_tmul K K N Q U a (q, (0 : U)),
              TensorProduct.tmul_zero]
      | zero => exact Submodule.zero_mem _
      | add x y _ _ ihx ihy =>
          have h := Submodule.add_mem _ ihx ihy
          simpa only [Prod.mk_add_mk, add_zero] using h
      | smul c x _ ih =>
          have h := Submodule.smul_mem _ c ih
          simpa only [Prod.smul_mk, smul_zero] using h
    have h0U : ∀ tU' : N ⊗[K] U,
        ((0 : N ⊗[K] Q), tU') ∈
          (zadZ (productBetaAction beta)).map
            (TensorProduct.prodRight K K N Q U).toLinearMap := by
      intro tU'
      induction tU' using TensorProduct.inductionOn with
      | tmul a u =>
          refine ⟨a ⊗ₜ[K] ((0 : Q), u), ?_, ?_⟩
          · apply Submodule.subset_span
            refine ⟨a, ((0 : Q), u), ?_, rfl⟩
            rw [productBetaAction_apply, map_zero]
            rfl
          · change (TensorProduct.prodRight K K N Q U) (a ⊗ₜ[K] ((0 : Q), u)) =
                ((0 : N ⊗[K] Q), a ⊗ₜ[K] u)
            rw [TensorProduct.prodRight_tmul K K N Q U a ((0 : Q), u),
              TensorProduct.tmul_zero]
      | add x y hx hy =>
          have h := Submodule.add_mem _ hx hy
          simpa only [Prod.mk_add_mk, add_zero] using h
    have hsum := Submodule.add_mem _ (hz0 z hz) (h0U tU)
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using hsum

/-- The zero-action span of a product-form module has dimension
`dim Z(β) + dim(N ⊗ U)`. -/
lemma finrank_zadZ_productBetaAction (beta : N →ₗ[K] Q →ₗ[K] U)
    [FiniteDimensional K N] [FiniteDimensional K Q] [FiniteDimensional K U] :
    Module.finrank K (zadZ (productBetaAction beta)) =
      Module.finrank K (betaZ beta) + Module.finrank K (N ⊗[K] U) := by
  have hmap := map_prodRight_zadZ_productBetaAction (K := K) beta
  calc
    Module.finrank K (zadZ (productBetaAction beta))
        = Module.finrank K ((zadZ (productBetaAction beta)).map
            (TensorProduct.prodRight K K N Q U).toLinearMap) :=
          (LinearEquiv.finrank_map_eq (TensorProduct.prodRight K K N Q U)
            (zadZ (productBetaAction beta))).symm
    _ = Module.finrank K ((betaZ beta).prod ⊤) := by rw [hmap]
    _ = Module.finrank K (betaZ beta × (⊤ : Submodule K (N ⊗[K] U))) := by
          rw [LinearEquiv.finrank_eq ((betaZ beta).prodEquiv ⊤)]
    _ = Module.finrank K (betaZ beta) + Module.finrank K (⊤ : Submodule K (N ⊗[K] U)) :=
          Module.finrank_prod
    _ = Module.finrank K (betaZ beta) + Module.finrank K (N ⊗[K] U) := by
          rw [finrank_top]

/-- The kernel of the action tensor of a product-form module has dimension
`dim ker β~ + dim(N ⊗ U)`. -/
lemma finrank_zadK_productBetaAction (beta : N →ₗ[K] Q →ₗ[K] U)
    [FiniteDimensional K N] [FiniteDimensional K Q] [FiniteDimensional K U] :
    Module.finrank K (zadK (productBetaAction beta)) =
      Module.finrank K (LinearMap.ker (TensorProduct.lift beta)) +
        Module.finrank K (N ⊗[K] U) := by
  let betaT : N ⊗[K] Q →ₗ[K] U := TensorProduct.lift beta
  let e := TensorProduct.prodRight K K N Q U
  have hKmap : (zadK (productBetaAction beta)).map e.toLinearMap =
      (LinearMap.ker betaT).prod ⊤ := by
    apply le_antisymm
    · intro x hx
      rw [Submodule.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      have ht0 : actTensor (productBetaAction beta) t = 0 := ht
      have h0 : betaT (e t).1 = 0 := by
        have h := actTensor_productBetaAction beta t
        rw [ht0] at h
        have h2 := congrArg Prod.snd h.symm
        change betaT (e t).1 = (0 : Q × U).2 at h2
        have hz : (0 : Q × U).2 = (0 : U) := rfl
        rw [hz] at h2
        exact h2
      exact Submodule.mem_prod.mpr ⟨h0, Submodule.mem_top⟩
    · intro x hx
      rw [Submodule.mem_prod] at hx
      obtain ⟨hx1, _⟩ := hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      change e.symm x ∈ LinearMap.ker (actTensor (productBetaAction beta))
      rw [LinearMap.mem_ker, actTensor_productBetaAction]
      have hsymm : e (e.symm x) = x := e.apply_symm_apply x
      have hfst : (e (e.symm x)).1 = x.1 := by rw [hsymm]
      have hx1' : betaT x.1 = 0 := hx1
      rw [hfst, hx1']
      rfl
  calc
    Module.finrank K (zadK (productBetaAction beta))
        = Module.finrank K ((zadK (productBetaAction beta)).map e.toLinearMap) :=
          (LinearEquiv.finrank_map_eq e (zadK (productBetaAction beta))).symm
    _ = Module.finrank K ((LinearMap.ker betaT).prod ⊤) := by rw [hKmap]
    _ = Module.finrank K (LinearMap.ker betaT × (⊤ : Submodule K (N ⊗[K] U))) := by
          rw [LinearEquiv.finrank_eq ((LinearMap.ker betaT).prodEquiv ⊤)]
    _ = Module.finrank K (LinearMap.ker betaT) + Module.finrank K (N ⊗[K] U) := by
          rw [Module.finrank_prod, finrank_top]


end ProductBeta

section ConcreteM4

/-- The bilinear map defining the `4`-dimensional module `M₄` over the zero
algebra `N₂`: in coordinates `(a₀,a₁)` and `(q₀,q₁)`,
`β(a,q) = (a₀ q₀, a₀ q₁ + a₁ q₀)`. -/
noncomputable def betaM4 (K : Type*) [Field K] :
    (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  LinearMap.mk₂ K
    (fun (a : Fin 2 → K) (q : Fin 2 → K) =>
      fun (l : Fin 2) => if l.val = 0 then a 0 * q 0 else a 0 * q 1 + a 1 * q 0)
    (by
      intro a b q
      funext l
      fin_cases l <;> norm_num <;> ring)
    (by
      intro c a q
      funext l
      fin_cases l <;> norm_num <;> ring)
    (by
      intro a q r
      funext l
      fin_cases l <;> norm_num <;> ring)
    (by
      intro c a q
      funext l
      fin_cases l <;> norm_num <;> ring)

/-- Coordinate formula for the bilinear map `betaM4`. -/
@[simp] lemma betaM4_apply (a q : Fin 2 → K) (l : Fin 2) :
    betaM4 K a q l = if l.val = 0 then a 0 * q 0 else a 0 * q 1 + a 1 * q 0 := rfl

/-- The explicit `4`-dimensional `N₂`-module `M₄`. -/
noncomputable def actM4 (K : Type*) [Field K] :
    (Fin 2 → K) →ₗ[K] ((Fin 2 → K) × (Fin 2 → K)) →ₗ[K] ((Fin 2 → K) × (Fin 2 → K)) :=
  productBetaAction (betaM4 K)

/-- `M₄` is an `N₂`-module: all products of two action operators vanish. -/
lemma actM4_N2 (a b : Fin 2 → K) (v : (Fin 2 → K) × (Fin 2 → K)) :
    actM4 K a (actM4 K b v) = 0 := by
  rw [actM4, productBetaAction_apply, productBetaAction_apply]
  apply Prod.ext
  · rfl
  · change betaM4 K a (0 : Fin 2 → K) = (0 : Fin 2 → K)
    exact map_zero (betaM4 K a)

/-- The coordinate space `Fin 2 → K` has dimension two. -/
lemma finrank_fin_two (K : Type*) [Field K] :
    Module.finrank K (Fin 2 → K) = 2 := by
  rw [Module.finrank_pi]
  norm_num

/-- The first standard coordinate vector is attained by `betaM4`. -/
lemma betaM4_ex_e0 :
    betaM4 K (Pi.single 0 (1 : K)) (Pi.single 0 (1 : K)) = Pi.single 0 (1 : K) := by
  funext l
  fin_cases l <;> simp only [betaM4_apply, Pi.single_apply] <;> norm_num

/-- The second standard coordinate vector is attained by `betaM4`. -/
lemma betaM4_ex_e1 :
    betaM4 K (Pi.single 0 (1 : K)) (Pi.single 1 (1 : K)) = Pi.single 1 (1 : K) := by
  funext l
  fin_cases l <;> simp only [betaM4_apply, Pi.single_apply] <;> norm_num

/-- The map `β~ : N₂ ⊗ K² → K²` of `M₄` is surjective. -/
lemma range_lift_betaM4_top :
    LinearMap.range (TensorProduct.lift (betaM4 K)) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro u
  refine ⟨u 0 • ((Pi.single 0 (1 : K) : Fin 2 → K) ⊗ₜ[K]
      (Pi.single 0 (1 : K) : Fin 2 → K)) +
    u 1 • ((Pi.single 0 (1 : K) : Fin 2 → K) ⊗ₜ[K]
      (Pi.single 1 (1 : K) : Fin 2 → K)), ?_⟩
  rw [map_add, map_smul, map_smul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
    betaM4_ex_e0, betaM4_ex_e1]
  funext l
  fin_cases l <;> simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul] <;> norm_num

/-- The kernel of `betaM4~` has dimension two. -/
lemma finrank_ker_lift_betaM4 :
    Module.finrank K (LinearMap.ker (TensorProduct.lift (betaM4 K))) = 2 := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (TensorProduct.lift (betaM4 K))
  rw [range_lift_betaM4_top, finrank_top, Module.finrank_tensorProduct,
    finrank_fin_two] at hrank
  have h4 : 2 + Module.finrank K (LinearMap.ker (TensorProduct.lift (betaM4 K))) = 4 := by
    simpa only [mul_two] using hrank
  have h4' : 2 + Module.finrank K (LinearMap.ker (TensorProduct.lift (betaM4 K))) = 2 + 2 := by
    rw [← show (4 : ℕ) = 2 + 2 by norm_num]
    exact h4
  exact Nat.add_left_cancel h4'

/-- The coefficient bilinear form `(a,q) ↦ a₁ q₁`. -/
noncomputable def coordBilin111 :
    (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] K :=
  LinearMap.mk₂ K (fun a q => a 1 * q 1)
    (by intro a b q; simp only [Pi.add_apply, add_mul])
    (by intro c a q; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intro a q r; simp only [Pi.add_apply, mul_add])
    (by intro c a q; simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The pure tensor `e₁ ⊗ e₁` is nonzero. -/
lemma e1_tmul_e1_ne_zero :
    ((Pi.single 1 (1 : K) : Fin 2 → K) ⊗ₜ[K]
      (Pi.single 1 (1 : K) : Fin 2 → K)) ≠ 0 := by
  intro hzero
  have heval := congrArg (TensorProduct.lift (coordBilin111 (K := K))) hzero
  have hval : (TensorProduct.lift (coordBilin111 (K := K)))
      ((Pi.single 1 (1 : K) : Fin 2 → K) ⊗ₜ[K]
        (Pi.single 1 (1 : K) : Fin 2 → K)) = 1 := by
    rw [TensorProduct.lift.tmul]
    change (Pi.single 1 (1 : K) : Fin 2 → K) 1 *
      (Pi.single 1 (1 : K) : Fin 2 → K) 1 = 1
    rw [Pi.single_eq_same]
    ring
  rw [hval, map_zero] at heval
  exact one_ne_zero heval

omit [Field K] in
/-- Coordinate equality helper for functions on `Fin 2`. -/
private lemma fin2_fun_ext {x y : Fin 2 → K} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  funext l
  fin_cases l
  · change x 0 = y 0
    exact h0
  · change x 1 = y 1
    exact h1

/-- The zero-action span `Z(betaM4)` is one-dimensional, spanned by `y ⊗ q₁`. -/
lemma betaZ_M4_eq :
    betaZ (betaM4 K) =
      Submodule.span K {((Pi.single 1 (1 : K) : Fin 2 → K) ⊗ₜ[K]
        (Pi.single 1 (1 : K) : Fin 2 → K))} := by
  let v : (Fin 2 → K) ⊗[K] (Fin 2 → K) :=
    (Pi.single 1 (1 : K) : Fin 2 → K) ⊗ₜ[K] (Pi.single 1 (1 : K) : Fin 2 → K)
  apply le_antisymm
  · rw [betaZ, Submodule.span_le]
    rintro t ⟨a, q, hzero, rfl⟩
    have h0 : a 0 * q 0 = 0 := by
      have h := congrFun hzero 0
      change betaM4 K a q 0 = (0 : Fin 2 → K) 0 at h
      rw [betaM4_apply] at h
      change a 0 * q 0 = (0 : Fin 2 → K) 0 at h
      rw [Pi.zero_apply] at h
      exact h
    have h1 : a 0 * q 1 + a 1 * q 0 = 0 := by
      have h := congrFun hzero 1
      change betaM4 K a q 1 = (0 : Fin 2 → K) 1 at h
      rw [betaM4_apply] at h
      change a 0 * q 1 + a 1 * q 0 = (0 : Fin 2 → K) 1 at h
      rw [Pi.zero_apply] at h
      exact h
    by_cases ha0 : a 0 = 0
    · rw [ha0, zero_mul, zero_add] at h1
      by_cases hq0 : q 0 = 0
      · have ha : a = a 1 • (Pi.single 1 (1 : K) : Fin 2 → K) := by
          apply fin2_fun_ext
          · rw [ha0, Pi.smul_apply, Pi.single_apply]
            norm_num
          · rw [Pi.smul_apply, Pi.single_apply]
            norm_num
        have hq : q = q 1 • (Pi.single 1 (1 : K) : Fin 2 → K) := by
          apply fin2_fun_ext
          · rw [hq0, Pi.smul_apply, Pi.single_apply]
            norm_num
          · rw [Pi.smul_apply, Pi.single_apply]
            norm_num
        rw [ha, hq, TensorProduct.smul_tmul_smul]
        apply Submodule.smul_mem
        exact Submodule.subset_span (Set.mem_singleton v)
      · have ha1 : a 1 = 0 := by
          rcases mul_eq_zero.mp h1 with h | h
          · exact h
          · exact absurd h hq0
        have ha : a = 0 := by
          apply fin2_fun_ext
          · rw [ha0, Pi.zero_apply]
          · rw [ha1, Pi.zero_apply]
        rw [ha, TensorProduct.zero_tmul]
        exact Submodule.zero_mem _
    · have hq0 : q 0 = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h ha0
        · exact h
      have hq1 : q 1 = 0 := by
        rw [hq0, mul_zero, add_zero] at h1
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h ha0
        · exact h
      have hq : q = 0 := by
        apply fin2_fun_ext
        ·           rw [hq0, Pi.zero_apply]
        ·           rw [hq1, Pi.zero_apply]
      rw [hq, TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    intro t ht
    rw [Set.mem_singleton_iff] at ht
    subst t
    apply Submodule.subset_span
    refine ⟨Pi.single 1 (1 : K), Pi.single 1 (1 : K), ?_, rfl⟩
    funext l
    fin_cases l <;> simp only [betaM4_apply, Pi.single_apply] <;> norm_num

/-- `Z(betaM4)` has dimension one. -/
lemma finrank_betaZ_M4 :
    Module.finrank K (betaZ (betaM4 K)) = 1 := by
  rw [betaZ_M4_eq]
  let v : (Fin 2 → K) ⊗[K] (Fin 2 → K) :=
    (Pi.single 1 (1 : K) : Fin 2 → K) ⊗ₜ[K] (Pi.single 1 (1 : K) : Fin 2 → K)
  have hspan : Submodule.span K ({v} : Set ((Fin 2 → K) ⊗[K] (Fin 2 → K))) =
      K ∙ v := rfl
  rw [show Submodule.span K {((Pi.single 1 (1 : K) : Fin 2 → K) ⊗ₜ[K]
        (Pi.single 1 (1 : K) : Fin 2 → K))} =
      Submodule.span K ({v} : Set ((Fin 2 → K) ⊗[K] (Fin 2 → K))) from rfl, hspan]
  exact finrank_span_singleton (K := K) e1_tmul_e1_ne_zero

/-- `dim K(N₂,M₄) = 6`. -/
lemma finrank_zadK_M4 :
    Module.finrank K (zadK (actM4 K)) = 6 := by
  rw [actM4, finrank_zadK_productBetaAction, finrank_ker_lift_betaM4]
  rw [Module.finrank_tensorProduct]
  simp only [finrank_fin_two]

/-- `dim Z(N₂,M₄) = 5`. -/
lemma finrank_zadZ_M4 :
    Module.finrank K (zadZ (actM4 K)) = 5 := by
  rw [actM4, finrank_zadZ_productBetaAction, finrank_betaZ_M4]
  rw [Module.finrank_tensorProduct]
  simp only [finrank_fin_two]

/-- `M₄` has defect `1`. -/
lemma zadDefect_M4 : zadDefect (actM4 K) = 1 := by
  unfold zadDefect
  rw [finrank_zadK_M4, finrank_zadZ_M4]
  norm_num

/-- `M₄` is not zero action determined. -/
lemma not_isZAD_M4 : ¬ IsZAD (actM4 K) := by
  intro h
  have h0 := (zadDefect_eq_zero_iff (actM4 K)).mpr h
  rw [zadDefect_M4] at h0
  exact absurd h0 (by norm_num)

/-- The underlying space of `M₄` has dimension four. -/
lemma finrank_M4_space :
    Module.finrank K ((Fin 2 → K) × (Fin 2 → K)) = 4 := by
  rw [Module.finrank_prod, finrank_fin_two]

/-- The explicit part of Proposition `prop:n2-first-failure`: `M₄` is a
four-dimensional `N₂`-module with `dim K = 6`, `dim Z = 5`, defect `1`, and is
not zero action determined. -/
theorem prop_n2_first_failure_explicit :
    Module.finrank K ((Fin 2 → K) × (Fin 2 → K)) = 4 ∧
    (∀ a b v, actM4 K a (actM4 K b v) = 0) ∧
    Module.finrank K (zadK (actM4 K)) = 6 ∧
    Module.finrank K (zadZ (actM4 K)) = 5 ∧
    zadDefect (actM4 K) = 1 ∧
    ¬ IsZAD (actM4 K) :=
  ⟨finrank_M4_space, actM4_N2, finrank_zadK_M4, finrank_zadZ_M4,
    zadDefect_M4, not_isZAD_M4⟩

end ConcreteM4

end N2
end Zad
end Zpd
