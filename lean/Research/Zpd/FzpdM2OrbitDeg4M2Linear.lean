import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Linear algebra for degree-four orbit counting

This module proves the kernel, range and quotient-dimension formulas used by the Burnside computation.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option maxHeartbeats 400000

namespace Zpd.FzpdM2.OrbitDeg4

open Classical

variable {F : Type*} [Field F]
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The permutation operator `v ↦ v ∘ τ` on functions `I → F`. -/
def permLM (τ : Equiv.Perm I) : (I → F) →ₗ[F] (I → F) where
  toFun v := fun i => v (τ i)
  map_add' v w := by ext i; rfl
  map_smul' c v := by ext i; rfl

@[simp] lemma permLM_apply (τ : Equiv.Perm I) (v : I → F) (i : I) :
    permLM τ v i = v (τ i) := rfl

/-- The linear map `P_τ - c · id` on functions `I → F`. -/
noncomputable def subMap (τ : Equiv.Perm I) (c : F) : (I → F) →ₗ[F] (I → F) :=
  (permLM τ) - (c • (LinearMap.id : (I → F) →ₗ[F] (I → F)))

@[simp] lemma subMap_apply (τ : Equiv.Perm I) (c : F) (v : I → F) :
    subMap τ c v = permLM τ v - c • v := rfl

/-- The line spanned by a coefficient vector. -/
def lineSub (s : I → F) : Submodule F (I → F) :=
  Submodule.span F {s}

lemma finrank_lineSub {s : I → F} (hs : s ≠ 0) :
    Module.finrank F (lineSub s) = 1 := by
  unfold lineSub
  exact finrank_span_singleton hs

/-- The image of a spanning vector under `permLM τ`. -/
lemma permLM_smul_vec (τ : Equiv.Perm I) (s : I → F) (μ : F)
    (hμ : permLM τ s = μ • s) (a : F) :
    permLM τ (a • s) = (a * μ) • s := by
  rw [map_smul, hμ, smul_smul]

/-- The line `F s` is invariant under `permLM τ` when `s` is an eigenvector. -/
lemma lineSub_le_comap_permLM (τ : Equiv.Perm I) (s : I → F) (μ : F)
    (hμ : permLM τ s = μ • s) :
    lineSub s ≤ (lineSub s).comap (permLM τ) := by
  intro x hx
  rw [lineSub, Submodule.mem_span_singleton] at hx
  rcases hx with ⟨a, rfl⟩
  rw [Submodule.mem_comap, permLM_smul_vec τ s μ hμ a]
  exact Submodule.smul_mem _ (a * μ) (Submodule.mem_span_singleton_self s)

/-- The map `T_c = P - c I` maps the line `F s` into itself. -/
lemma lineSub_le_comap_sub (τ : Equiv.Perm I) (s : I → F) (μ c : F)
    (hμ : permLM τ s = μ • s) :
    lineSub s ≤ (lineSub s).comap (subMap τ c) := by
  intro x hx
  rw [lineSub, Submodule.mem_span_singleton] at hx
  rcases hx with ⟨a, rfl⟩
  rw [Submodule.mem_comap, subMap_apply, permLM_smul_vec τ s μ hμ a, smul_smul,
    ← sub_smul]
  exact Submodule.smul_mem _ (a * μ - c * a) (Submodule.mem_span_singleton_self s)

/-- Restriction of `P` to the invariant line is the scalar `μ`. -/
lemma sub_apply_coeff (τ : Equiv.Perm I) (s : I → F) (μ c a : F)
    (hμ : permLM τ s = μ • s) :
    (subMap τ c) (a • s) = (a * μ - c * a) • s := by
  rw [subMap_apply, permLM_smul_vec τ s μ hμ a, smul_smul, ← sub_smul]

/-- The induced map on the quotient by the invariant line. -/
noncomputable def quotMap (τ : Equiv.Perm I) (s : I → F) (μ c : F)
    (hμ : permLM τ s = μ • s) :
    (I → F) ⧸ lineSub s →ₗ[F] (I → F) ⧸ lineSub s :=
  Submodule.mapQ (lineSub s) (lineSub s) (subMap τ c)
    (lineSub_le_comap_sub τ s μ c hμ)

lemma quotMap_apply (τ : Equiv.Perm I) (s : I → F) (μ c : F)
    (hμ : permLM τ s = μ • s) (v : I → F) :
    quotMap τ s μ c hμ (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (subMap τ c v) := rfl

/-- Key lemma, `c ≠ μ`: the kernel on the quotient is isomorphic to the
kernel on the full space. -/
theorem finrank_ker_quotMap_of_ne (τ : Equiv.Perm I) (s : I → F) (μ c : F)
    (hs : s ≠ 0) (hμ : permLM τ s = μ • s) (hne : c ≠ μ) :
    Module.finrank F (LinearMap.ker (quotMap τ s μ c hμ)) =
      Module.finrank F (LinearMap.ker (subMap τ c)) := by
  classical
  let T : (I → F) →ₗ[F] (I → F) := subMap τ c
  let L : Submodule F (I → F) := lineSub s
  let Φ : LinearMap.ker T →ₗ[F] LinearMap.ker (quotMap τ s μ c hμ) :=
  { toFun v := ⟨L.mkQ v.1, by
      change quotMap τ s μ c hμ (Submodule.Quotient.mk v.1) = 0
      rw [quotMap_apply, v.2]
      rfl⟩
    map_add' v w := by
      apply Subtype.ext
      change L.mkQ (v.1 + w.1) = L.mkQ v.1 + L.mkQ w.1
      exact map_add _ _ _
    map_smul' a v := by
      apply Subtype.ext
      change L.mkQ (a • v.1) = a • L.mkQ v.1
      exact map_smul _ _ _ }
  have hΦinj : Function.Injective Φ := by
    intro v w hvw
    apply Subtype.ext
    have hq : L.mkQ v.1 = L.mkQ w.1 := congrArg Subtype.val hvw
    have hdiff : v.1 - w.1 ∈ L := by
      have := congrArg (fun z => z) hq
      -- kernel of mkQ is L
      have hm : L.mkQ (v.1 - w.1) = 0 := by
        rw [map_sub, hq, sub_self]
      exact (Submodule.Quotient.mk_eq_zero L).mp (by
        simpa [Submodule.mkQ_apply] using hm)
    have hTdiff : T (v.1 - w.1) = 0 := by
      have hv : T v.1 = 0 := v.2
      have hw : T w.1 = 0 := w.2
      rw [map_sub, hv, hw, sub_zero]
    -- On L, T is multiplication by μ-c ≠ 0
    dsimp only [L, lineSub] at hdiff
    rw [Submodule.mem_span_singleton] at hdiff
    rcases hdiff with ⟨a, ha⟩
    have hTa : T (a • s) = (a * μ - c * a) • s := sub_apply_coeff τ s μ c a hμ
    rw [← ha] at hTdiff
    rw [hTa] at hTdiff
    have hcoef : a * μ - c * a = 0 := by
      have hsne : s ≠ 0 := hs
      have := congrArg (fun z : I → F => z) hTdiff
      -- (coef) • s = 0 -> coef = 0
      exact (smul_eq_zero.mp hTdiff).resolve_right hs
    have hac : a = 0 := by
      have hfac : a * (μ - c) = 0 := by
        calc a * (μ - c) = a * μ - c * a := by ring
          _ = 0 := hcoef
      exact (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr (Ne.symm hne))
    have hvw' : v.1 - w.1 = 0 := by
      rw [← ha, hac, zero_smul]
    exact sub_eq_zero.mp hvw'

  have hΦsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective L y.1
    have hTv : T v ∈ L := by
      have hy0 : quotMap τ s μ c hμ (L.mkQ v) = 0 := by
        rw [hv]; exact y.2
      change quotMap τ s μ c hμ (Submodule.Quotient.mk v) = 0 at hy0
      rw [quotMap_apply] at hy0
      exact (Submodule.Quotient.mk_eq_zero L).mp hy0
    dsimp only [L, lineSub] at hTv
    rw [Submodule.mem_span_singleton] at hTv
    rcases hTv with ⟨b, hb⟩
    -- solve (a*μ - c*a) = b
    have hcoef_ne : (μ - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    let a : F := b / (μ - c)
    have ha : a * μ - c * a = b := by
      have h1 : a * μ - c * a = a * (μ - c) := by ring
      rw [h1]
      exact div_mul_cancel₀ b hcoef_ne
    refine ⟨⟨v - a • s, ?_⟩, ?_⟩
    · change T (v - a • s) = 0
      rw [map_sub, sub_apply_coeff τ s μ c a hμ, ha, hb, sub_self]
    · apply Subtype.ext
      rw [← hv]
      change L.mkQ (v - a • s) = L.mkQ v
      rw [map_sub]
      have hmem : L.mkQ (a • s) = 0 := by
        rw [Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero L).mpr
          (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self s))
      rw [hmem, sub_zero]
  exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩)).symm


lemma subMap_s (τ : Equiv.Perm I) (s : I → F) (μ c : F)
    (hμ : permLM τ s = μ • s) :
    subMap τ c s = (μ - c) • s := by
  rw [subMap_apply, hμ, sub_smul]

lemma lineSub_le_ker_of_eigen (τ : Equiv.Perm I) (s : I → F) (μ : F)
    (hμ : permLM τ s = μ • s) :
    lineSub s ≤ LinearMap.ker (subMap τ μ) := by
  intro x hx
  rw [lineSub, Submodule.mem_span_singleton] at hx
  rcases hx with ⟨a, rfl⟩
  rw [LinearMap.mem_ker]
  have h := subMap_s τ s μ μ hμ
  rw [sub_self, zero_smul] at h
  rw [map_smul, h, smul_zero]

/-- Key lemma, `c = μ`: the quotient kernel has dimension
`finrank ker T - 1 + δ`, where `δ` records whether `s` lies in the range of
`T = P - μ I`. -/
theorem finrank_ker_quotMap_eq_mu (τ : Equiv.Perm I) (s : I → F) (μ : F)
    (hs : s ≠ 0) (hμ : permLM τ s = μ • s) :
    Module.finrank F (LinearMap.ker (quotMap τ s μ μ hμ)) + 1 =
      Module.finrank F (LinearMap.ker (subMap τ μ)) +
        (if s ∈ LinearMap.range (subMap τ μ) then 1 else 0) := by
  classical
  let T : (I → F) →ₗ[F] (I → F) := subMap τ μ
  let L : Submodule F (I → F) := lineSub s
  let S : Submodule F (I → F) := Submodule.comap T L
  have hLleS : L ≤ S := by
    intro x hx
    rw [Submodule.mem_comap]
    have hx' : T x = 0 := by
      exact (LinearMap.mem_ker (f := T)).mp (lineSub_le_ker_of_eigen τ s μ hμ hx)
    rw [hx']
    exact Submodule.zero_mem L
  have hker_le_S : LinearMap.ker T ≤ S := by
    intro x hx
    rw [Submodule.mem_comap]
    have hx' : T x = 0 := (LinearMap.mem_ker (f := T)).mp hx
    rw [hx']
    exact Submodule.zero_mem L
  -- Map S onto the quotient kernel
  let QB : (I → F) ⧸ lineSub s →ₗ[F] (I → F) ⧸ lineSub s := quotMap τ s μ μ hμ
  let ψ : S →ₗ[F] LinearMap.ker QB :=
  { toFun := fun x => ⟨L.mkQ x.1, by
      change quotMap τ s μ μ hμ (Submodule.Quotient.mk x.1) = 0
      rw [quotMap_apply]
      exact (Submodule.Quotient.mk_eq_zero L).mpr x.2⟩
    map_add' := fun x y => by
      apply Subtype.ext
      change L.mkQ (x.1 + y.1) = L.mkQ x.1 + L.mkQ y.1
      exact map_add _ _ _
    map_smul' := fun a x => by
      apply Subtype.ext
      change L.mkQ (a • x.1) = a • L.mkQ x.1
      exact map_smul _ _ _ }
  have hψsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective L y.1
    have hmem : v ∈ S := by
      rw [Submodule.mem_comap]
      have hy0 : QB (L.mkQ v) = 0 := by
        rw [hv]; exact y.2
      change quotMap τ s μ μ hμ (Submodule.Quotient.mk v) = 0 at hy0
      rw [quotMap_apply] at hy0
      exact (Submodule.Quotient.mk_eq_zero L).mp hy0
    refine ⟨⟨v, hmem⟩, ?_⟩
    apply Subtype.ext
    exact hv
  -- Kernel of ψ is isomorphic to L
  let kerψ : Submodule F S := LinearMap.ker ψ
  let eKer : kerψ ≃ₗ[F] L :=
  { toFun := fun x => ⟨x.1.1, by
      have hx' : ψ x.1 = 0 := x.2
      have hq : L.mkQ x.1.1 = 0 := congrArg Subtype.val hx'
      exact (Submodule.Quotient.mk_eq_zero L).mp (by
        simpa [Submodule.mkQ_apply] using hq)⟩
    invFun := fun ℓ => ⟨⟨ℓ.1, hLleS ℓ.2⟩, by
      change ψ ⟨ℓ.1, hLleS ℓ.2⟩ = 0
      apply Subtype.ext
      change L.mkQ ℓ.1 = 0
      rw [Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero L).mpr ℓ.2⟩
    map_add' := fun x y => by apply Subtype.ext; rfl
    map_smul' := fun a x => by apply Subtype.ext; rfl
    left_inv := fun x => by apply Subtype.ext; rfl
    right_inv := fun ℓ => by apply Subtype.ext; rfl }
  have hkerψ_fin : Module.finrank F kerψ = 1 := by
    rw [LinearEquiv.finrank_eq eKer]
    exact finrank_lineSub hs
  -- Rank-nullity for ψ
  have hψrank := LinearMap.finrank_range_add_finrank_ker ψ
  have hrange_top : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.mpr hψsurj
  rw [hrange_top] at hψrank
  -- finrank of top equals finrank of codomain
  have htop : Module.finrank F (⊤ : Submodule F (LinearMap.ker QB)) =
      Module.finrank F (LinearMap.ker QB) := by
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofTop ⊤ rfl)]
  rw [htop, hkerψ_fin] at hψrank
  -- Now rank-nullity for T restricted to S
  let Tres : S →ₗ[F] (I → F) := T.domRestrict S
  have hkerTres : Module.finrank F (LinearMap.ker Tres) =
      Module.finrank F (LinearMap.ker T) := by
    let e : LinearMap.ker Tres ≃ₗ[F] LinearMap.ker T :=
    { toFun := fun x => ⟨x.1.1, by
        have hx := x.2
        change T x.1.1 = 0 at hx
        exact hx⟩
      invFun := fun v => ⟨⟨v.1, hker_le_S v.2⟩, v.2⟩
      map_add' := fun x y => by apply Subtype.ext; rfl
      map_smul' := fun a x => by apply Subtype.ext; rfl
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun v => by apply Subtype.ext; rfl }
    exact LinearEquiv.finrank_eq e
  have hrangeTres : LinearMap.range Tres = ((LinearMap.range T) ⊓ L) := by
    have h1 : LinearMap.range Tres = Submodule.map T S := by
      rw [LinearMap.range_domRestrict]
    rw [h1]
    have h2 := Submodule.map_comap_eq T L
    dsimp only [S]
    exact h2
  -- finrank of ((LinearMap.range T) ⊓ L) is δ
  have hdelta : Module.finrank F ↥((LinearMap.range T) ⊓ L) =
      (if s ∈ LinearMap.range T then 1 else 0) := by
    by_cases hsrange : s ∈ LinearMap.range T
    · rw [if_pos hsrange]
      have hLe : L ≤ LinearMap.range T := by
        intro x hx
        dsimp only [L, lineSub] at hx
        have hx' : x ∈ F ∙ s := by simpa using hx
        rw [Submodule.mem_span_singleton] at hx'
        rcases hx' with ⟨a, rfl⟩
        exact Submodule.smul_mem _ a hsrange
      have hEq : ((LinearMap.range T) ⊓ L) = L := le_antisymm inf_le_right (le_inf hLe le_rfl)
      rw [hEq]
      exact finrank_lineSub hs
    · rw [if_neg hsrange]
      have hbot : ((LinearMap.range T) ⊓ L) = ⊥ := by
        apply le_antisymm _ bot_le
        intro x hx
        rcases hx with ⟨hxr, hxL⟩
        dsimp only [L, lineSub] at hxL
        have hxL' : x ∈ F ∙ s := by simpa using hxL
        rw [Submodule.mem_span_singleton] at hxL'
        rcases hxL' with ⟨a, rfl⟩
        have ha : a = 0 := by
          by_contra hne
          apply hsrange
          have h1 : a⁻¹ • (a • s) ∈ LinearMap.range T :=
            Submodule.smul_mem _ a⁻¹ hxr
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h1
          exact h1
        rw [ha, zero_smul]
        exact Submodule.zero_mem ⊥
      rw [hbot]
      exact finrank_bot F (I → F)
  have hTresrank := LinearMap.finrank_range_add_finrank_ker Tres
  rw [hkerTres, hrangeTres, hdelta] at hTresrank
  calc
    Module.finrank F (LinearMap.ker (quotMap τ s μ μ hμ)) + 1 =
        Module.finrank F S := hψrank
    _ = (if s ∈ LinearMap.range (subMap τ μ) then 1 else 0) +
          Module.finrank F (LinearMap.ker (subMap τ μ)) := hTresrank.symm
    _ = Module.finrank F (LinearMap.ker (subMap τ μ)) +
          (if s ∈ LinearMap.range (subMap τ μ) then 1 else 0) :=
        Nat.add_comm _ _


/-! ### Single-cycle kernels on `Fin (n+1)` -/

lemma finRotate_ker_coord (n : ℕ) (c : F)
    (v : Fin (n + 1) → F)
    (hv : subMap (finRotate (n + 1)) c v = 0) :
    ∀ i : Fin (n + 1), v i = c ^ i.val * v 0 := by
  intro i
  have hcoord : ∀ k : ℕ, ∀ hk : k < n + 1, v ⟨k, hk⟩ = c ^ k * v 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h : (⟨0, hk⟩ : Fin (n + 1)) = 0 := rfl
      rw [h, pow_zero, one_mul]
    | succ k ih =>
      intro hk
      have hkn : k < n := Nat.succ_lt_succ_iff.mp hk
      have hk' : k < n + 1 := Nat.lt_trans hkn (Nat.lt_succ_self n)
      have hval := congrFun hv ⟨k, hk'⟩
      have hrec : v (finRotate (n + 1) ⟨k, hk'⟩) = c * v ⟨k, hk'⟩ := by
        have hzero : v (finRotate (n + 1) ⟨k, hk'⟩) - c * v ⟨k, hk'⟩ = 0 := by
          simpa [subMap_apply, permLM_apply, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul] using hval
        exact sub_eq_zero.mp hzero
      have hstep : (finRotate (n + 1) ⟨k, hk'⟩) = ⟨k + 1, hk⟩ := by
        rw [finRotate_of_lt hkn]
      rw [hstep] at hrec
      calc v ⟨k + 1, hk⟩ = c * v ⟨k, hk'⟩ := hrec
        _ = c * (c ^ k * v 0) := by rw [ih hk']
        _ = c ^ (k + 1) * v 0 := by rw [pow_succ']; ring
  exact hcoord i.val i.isLt

lemma finRotate_ker_closure (n : ℕ) (c : F)
    (v : Fin (n + 1) → F)
    (hv : subMap (finRotate (n + 1)) c v = 0) :
    (c ^ (n + 1) - 1) * v 0 = 0 := by
  have hcoord := finRotate_ker_coord n c v hv (Fin.last n)
  have hval := congrFun hv (Fin.last n)
  have hrec : v (finRotate (n + 1) (Fin.last n)) = c * v (Fin.last n) := by
    have hzero : v (finRotate (n + 1) (Fin.last n)) - c * v (Fin.last n) = 0 := by
      simpa [subMap_apply, permLM_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] using hval
    exact sub_eq_zero.mp hzero
  rw [finRotate_last] at hrec
  have hcoord' : v (Fin.last n) = c ^ n * v 0 := by
    simpa using hcoord
  have hpow : c ^ (n + 1) = c * c ^ n := pow_succ' c n
  calc (c ^ (n + 1) - 1) * v 0 = c * (c ^ n * v 0) - v 0 := by
        rw [hpow]; ring
    _ = c * v (Fin.last n) - v 0 := by rw [← hcoord']
    _ = v 0 - v 0 := by rw [hrec.symm]
    _ = 0 := sub_self _

noncomputable def kerFinRotateEquiv (n : ℕ) (c : F) :
    LinearMap.ker (subMap (finRotate (n + 1)) c) ≃ₗ[F]
      LinearMap.ker (((c ^ (n + 1) - 1) • (LinearMap.id : F →ₗ[F] F))) :=
{ toFun := fun v => ⟨v.1 0, by
    rw [LinearMap.mem_ker]
    change (c ^ (n + 1) - 1) • v.1 0 = (0 : F)
    rw [smul_eq_mul]
    exact finRotate_ker_closure n c v.1 v.2⟩
  invFun := fun a =>
    ⟨fun i => c ^ i.val * a.1, by
      rw [LinearMap.mem_ker]
      funext i
      change (fun j : Fin (n + 1) => c ^ j.val * a.1) (finRotate (n + 1) i)
        - c * (c ^ i.val * a.1) = 0
      have ha : (c ^ (n + 1) - 1) * a.1 = 0 := by
        have h : (((c ^ (n + 1) - 1) • (LinearMap.id : F →ₗ[F] F)) a.1) = 0 :=
          a.2
        rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at h
        exact h
      by_cases hlt : i.val < n
      · have hrot : finRotate (n + 1) i = ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ :=
          finRotate_of_lt (n := n) (k := i.val) hlt
        rw [hrot]
        change c ^ (i.val + 1) * a.1 - c * (c ^ i.val * a.1) = 0
        rw [pow_succ']
        ring
      · have hin : i.val = n := by
          apply Nat.le_antisymm
          · exact Nat.le_of_lt_succ i.isLt
          · exact Nat.le_of_not_lt hlt
        have hi : i = Fin.last n := by
          apply Fin.ext
          exact hin
        rw [hi, finRotate_last]
        change c ^ (0 : ℕ) * a.1 - c * (c ^ n * a.1) = 0
        rw [pow_zero, one_mul]
        have haz : c ^ (n + 1) * a.1 = a.1 := by
          have hsub : c ^ (n + 1) * a.1 - a.1 = 0 := by
            have h' := ha
            rw [sub_mul, one_mul] at h'
            exact h'
          exact sub_eq_zero.mp hsub
        calc a.1 - c * (c ^ n * a.1) = a.1 - c ^ (n + 1) * a.1 := by
              rw [← mul_assoc, ← pow_succ']
          _ = 0 := by rw [haz, sub_self]⟩
  map_add' := by
    intro v w
    apply Subtype.ext
    change (v.1 + w.1) 0 = v.1 0 + w.1 0
    rfl
  map_smul' := by
    intro a v
    apply Subtype.ext
    change (a • v.1) 0 = a • v.1 0
    rfl
  left_inv := fun x => by
    apply Subtype.ext
    funext i
    have h := finRotate_ker_coord n c x.1 x.2 i
    exact h.symm
  right_inv := fun a => by
    apply Subtype.ext
    change c ^ (0 : ℕ) * a.1 = a.1
    rw [pow_zero, one_mul] }

theorem finrank_ker_finRotate (n : ℕ) (c : F) :
    Module.finrank F (LinearMap.ker (subMap (finRotate (n + 1)) c)) =
      if c ^ (n + 1) = 1 then 1 else 0 := by
  rw [LinearEquiv.finrank_eq (kerFinRotateEquiv n c)]
  let coef : F := c ^ (n + 1) - 1
  let K : Submodule F F :=
    LinearMap.ker (coef • (LinearMap.id : F →ₗ[F] F))
  change Module.finrank F K = if c ^ (n + 1) = 1 then 1 else 0
  by_cases hc : c ^ (n + 1) = 1
  · rw [if_pos hc]
    have hcoef : coef = 0 := sub_eq_zero.mpr hc
    have htop : K = ⊤ := by
      ext a
      simp [K, hcoef]
    rw [htop, finrank_top F F, Module.finrank_self F]
  · rw [if_neg hc]
    have hcoef : coef ≠ 0 := sub_ne_zero.mpr hc
    have hbot : K = ⊥ := by
      ext a
      constructor
      · intro ha
        have ha' : coef * a = 0 := by
          have h := ha
          change (coef • (LinearMap.id : F →ₗ[F] F)) a = 0 at h
          simpa [smul_eq_mul] using h
        have haz : a = 0 := (mul_eq_zero.mp ha').resolve_left hcoef
        rw [Submodule.mem_bot]
        exact haz
      · intro ha
        rw [Submodule.mem_bot] at ha
        subst ha
        change (coef • (LinearMap.id : F →ₗ[F] F)) 0 = 0
        simp only [LinearMap.id_apply, smul_eq_mul, mul_zero]
    rw [hbot]
    exact finrank_bot F F


/-! ### Product of `k` identical blocks -/

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The permutation acting by `σ` on the second factor and trivially on
`Fin k`. -/
def prodPerm (k : ℕ) (σ : Equiv.Perm J) : Equiv.Perm (Fin k × J) where
  toFun x := (x.1, σ x.2)
  invFun x := (x.1, σ.symm x.2)
  left_inv x := by rcases x with ⟨i, j⟩; simp
  right_inv x := by rcases x with ⟨i, j⟩; simp

/-- Currying functions on `Fin k × J`. -/
noncomputable def curryEquiv (k : ℕ) :
    (Fin k × J → F) ≃ₗ[F] (Fin k → J → F) where
  toFun v i j := v (i, j)
  invFun w x := w x.1 x.2
  map_add' v w := by funext i j; rfl
  map_smul' c v := by funext i j; rfl
  left_inv v := by funext x; rcases x with ⟨i, j⟩; rfl
  right_inv w := by funext i j; rfl

noncomputable def kerProdEquiv (k : ℕ) (σ : Equiv.Perm J) (c : F) :
    LinearMap.ker (subMap (prodPerm k σ) c) ≃ₗ[F]
      (∀ i : Fin k, LinearMap.ker (subMap σ c)) :=
{ toFun := fun v i =>
    ⟨(curryEquiv k v.1) i, by
      rw [LinearMap.mem_ker]
      funext j
      have hv : subMap (prodPerm k σ) c v.1 = 0 := v.2
      have h := congrFun hv (i, j)
      simpa [subMap_apply, permLM_apply, curryEquiv, prodPerm, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] using h⟩
  invFun := fun w =>
    ⟨fun x => (w x.1).1 x.2, by
      rw [LinearMap.mem_ker]
      funext x
      rcases x with ⟨i, j⟩
      have hwi : subMap σ c (w i).1 = 0 := by
        have h := (w i).2
        change (subMap σ c) (w i).1 = 0 at h
        exact h
      have h := congrFun hwi j
      change (w i).1 (σ j) - c * (w i).1 j = 0 at h
      change (fun x => (w x.1).1 x.2) ((prodPerm k σ) (i, j)) -
        c * (fun x => (w x.1).1 x.2) (i, j) = 0
      change (w i).1 (σ j) - c * (w i).1 j = 0
      exact h⟩
  map_add' := fun v w => by
    funext i
    apply Subtype.ext
    funext j
    rfl
  map_smul' := fun a v => by
    funext i
    apply Subtype.ext
    funext j
    rfl
  left_inv := fun v => by
    apply Subtype.ext
    funext x
    rcases x with ⟨i, j⟩
    rfl
  right_inv := fun w => by
    funext i
    apply Subtype.ext
    funext j
    rfl }

theorem finrank_ker_prodPerm (k : ℕ) (σ : Equiv.Perm J) (c : F) :
    Module.finrank F (LinearMap.ker (subMap (prodPerm k σ) c)) =
      ∑ i : Fin k, Module.finrank F (LinearMap.ker (subMap σ c)) := by
  rw [LinearEquiv.finrank_eq (kerProdEquiv k σ c)]
  rw [Module.finrank_pi_fintype F]

theorem finrank_ker_prodPerm_const (k : ℕ) (σ : Equiv.Perm J) (c : F) :
    Module.finrank F (LinearMap.ker (subMap (prodPerm k σ) c)) =
      k * Module.finrank F (LinearMap.ker (subMap σ c)) := by
  rw [finrank_ker_prodPerm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- A blockwise product of an eigenvector on `J`, with arbitrary nonzero
scalars on the blocks. -/
def sProd (k : ℕ) (a : Fin k → F) (s : J → F) : Fin k × J → F :=
  fun x => a x.1 * s x.2

lemma permLM_sProd (k : ℕ) (a : Fin k → F) (s : J → F) (μ : F)
    (hμ : permLM σ s = μ • s) :
    permLM (prodPerm k σ) (sProd k a s) = μ • sProd k a s := by
  funext x
  rcases x with ⟨i, j⟩
  change a i * s (σ j) = μ * (a i * s j)
  have h := congrFun hμ j
  change s (σ j) = μ * s j at h
  rw [h]
  ring

lemma range_prod_iff (k : ℕ) (hk : 0 < k) (σ : Equiv.Perm J)
    (a : Fin k → F) (ha : ∀ i, a i ≠ 0)
    (s : J → F) (μ : F) (hμ : permLM σ s = μ • s) :
    sProd k a s ∈ LinearMap.range (subMap (prodPerm k σ) μ) ↔
      s ∈ LinearMap.range (subMap σ μ) := by
  constructor
  · rintro ⟨v, hv⟩
    let i0 : Fin k := ⟨0, hk⟩
    let w0 : J → F := fun j => v (i0, j)
    have hw0 : subMap σ μ w0 = a i0 • s := by
      funext j
      have h := congrFun hv (i0, j)
      change v (i0, σ j) - μ * v (i0, j) = a i0 * s j at h
      change (fun j' => v (i0, j')) (σ j) - μ * (fun j' => v (i0, j')) j =
        a i0 * s j
      exact h
    refine ⟨(a i0)⁻¹ • w0, ?_⟩
    rw [map_smul, hw0, smul_smul, inv_mul_cancel₀ (ha i0), one_smul]
  · rintro ⟨w, hw⟩
    refine ⟨fun x => a x.1 * w x.2, ?_⟩
    funext x
    rcases x with ⟨i, j⟩
    have h1 : (fun j' => a i * w j') = a i • w := rfl
    change subMap σ μ (fun j' => a i * w j') j = a i * s j
    rw [h1, map_smul, Pi.smul_apply, smul_eq_mul, congrFun hw j]


/-! ### Conjugation transfer of kernels -/

/-- Reindexing of functions by a permutation `p`. -/
noncomputable def reindexEquiv (p : Equiv.Perm I) :
    (I → F) ≃ₗ[F] (I → F) where
  toFun v := fun i => v (p.symm i)
  invFun w := fun i => w (p i)
  map_add' v w := by funext i; rfl
  map_smul' c v := by funext i; rfl
  left_inv v := by funext i; simp
  right_inv w := by funext i; simp

lemma reindex_subMap (p τ σ : Equiv.Perm I)
    (hconj : ∀ i, p (τ i) = σ (p i)) (c : F) (v : I → F) :
    reindexEquiv (F := F) p (subMap τ c v) = subMap σ c (reindexEquiv (F := F) p v) := by
  funext i
  change v (τ (p.symm i)) - c * v (p.symm i) =
    v (p.symm (σ i)) - c * v (p.symm i)
  have h := hconj (p.symm i)
  rw [Equiv.apply_symm_apply] at h
  have h' : τ (p.symm i) = p.symm (σ i) := by
    have := congrArg p.symm h
    simpa using this
  rw [h']

theorem finrank_ker_subMap_conj (p τ σ : Equiv.Perm I)
    (hconj : ∀ i, p (τ i) = σ (p i)) (c : F) :
    Module.finrank F (LinearMap.ker (subMap τ c)) =
      Module.finrank F (LinearMap.ker (subMap σ c)) := by
  let E := reindexEquiv (F := F) p
  let φ : LinearMap.ker (subMap τ c) →ₗ[F] LinearMap.ker (subMap σ c) :=
  { toFun := fun v => ⟨E v.1, by
      have h := reindex_subMap p τ σ hconj c v.1
      have hv : subMap τ c v.1 = 0 := v.2
      change subMap σ c (E v.1) = 0
      rw [← h, hv, map_zero]⟩
    map_add' := fun v w => by
      apply Subtype.ext
      change E (v.1 + w.1) = E v.1 + E w.1
      exact map_add _ _ _
    map_smul' := fun a v => by
      apply Subtype.ext
      change E (a • v.1) = a • E v.1
      exact map_smul _ _ _ }
  have hbij : Function.Bijective φ := by
    constructor
    · intro v w hvw
      apply Subtype.ext
      have h : E v.1 = E w.1 := congrArg Subtype.val hvw
      exact E.injective h
    · intro y
      refine ⟨⟨E.symm y.1, ?_⟩, ?_⟩
      · have h := reindex_subMap p τ σ hconj c (E.symm y.1)
        have hy : subMap σ c y.1 = 0 := y.2
        have hE : E (E.symm y.1) = y.1 := E.apply_symm_apply y.1
        rw [hE, hy] at h
        exact E.injective (by rw [map_zero]; exact h)
      · apply Subtype.ext
        exact E.apply_symm_apply y.1
  exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ hbij)

lemma range_subMap_conj_iff (p τ σ : Equiv.Perm I)
    (hconj : ∀ i, p (τ i) = σ (p i)) (c : F) (s : I → F) :
    s ∈ LinearMap.range (subMap τ c) ↔
      reindexEquiv (F := F) p s ∈ LinearMap.range (subMap σ c) := by
  let E := reindexEquiv (F := F) p
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨E v, ?_⟩
    rw [← reindex_subMap p τ σ hconj c v, hv]
  · rintro ⟨w, hw⟩
    refine ⟨E.symm w, ?_⟩
    apply E.injective
    have h := reindex_subMap p τ σ hconj c (E.symm w)
    rw [E.apply_symm_apply, hw] at h
    exact h


/-! ### Image of a single-cycle eigenvector -/

lemma subMap_eq_zero_apply (τ : Equiv.Perm I) (c : F) (v : I → F)
    (hv : subMap τ c v = 0) (i : I) : v (τ i) = c * v i := by
  have h := congrFun hv i
  rw [subMap_apply] at h
  have h0 : permLM τ v i - c * v i = 0 := by
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h
  exact sub_eq_zero.mp h0

lemma finRotate_ker_nonzero_zero_coord (n : ℕ) (μ : F)
    (s : Fin (n + 1) → F) (hs : s ≠ 0)
    (heig : subMap (finRotate (n + 1)) μ s = 0) :
    s 0 ≠ 0 := by
  intro h0
  apply hs
  funext i
  change s i = 0
  have h := finRotate_ker_coord n μ s heig i
  rw [h, h0, mul_zero]

lemma finRotate_eigen_pow (n : ℕ) (μ : F)
    (s : Fin (n + 1) → F) (hs0 : s 0 ≠ 0)
    (heig : subMap (finRotate (n + 1)) μ s = 0) :
    μ ^ (n + 1) = 1 := by
  have hcl := finRotate_ker_closure n μ s heig
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcl).resolve_right hs0)

/-- Weighted sum annihilating the range of `P - μ I` on a single cycle. -/
def weightSum (n : ℕ) (μ : F) (y : Fin (n + 1) → F) : F :=
  ∑ i : Fin (n + 1), μ ^ (n + 1 - i.val) * y i

lemma weightSum_subMap_eq_zero (n : ℕ) (μ : F) (hμ : μ ^ (n + 1) = 1)
    (v : Fin (n + 1) → F) :
    weightSum n μ (subMap (finRotate (n + 1)) μ v) = 0 := by
  unfold weightSum
  simp only [subMap_apply, permLM_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hsplit := Fin.sum_univ_castSucc
    (fun i : Fin (n + 1) => μ ^ (n + 1 - i.val) *
      (v (finRotate (n + 1) i) - μ * v i))
  rw [hsplit]
  have hcast (j : Fin n) :
      finRotate (n + 1) j.castSucc = j.succ :=
    finRotate_of_lt (n := n) (k := j.val) j.isLt
  have hlast : finRotate (n + 1) (Fin.last n) = 0 := finRotate_last
  simp only [hcast, hlast, Fin.val_castSucc, Fin.val_last, Fin.val_succ]
  let g : Fin (n + 1) → F := fun i => μ ^ (n + 2 - i.val) * v i
  let T0 : F := ∑ i : Fin (n + 1), g i
  have hsucc : T0 = g 0 + ∑ j : Fin n, g j.succ := Fin.sum_univ_succ g
  have hcast0 : T0 = (∑ j : Fin n, g j.castSucc) + g (Fin.last n) :=
    Fin.sum_univ_castSucc g
  have hA : (∑ j : Fin n, μ ^ (n + 1 - j.val) * v j.succ) =
      T0 - μ ^ (n + 2) * v 0 := by
    have h1 : (∑ j : Fin n, μ ^ (n + 1 - j.val) * v j.succ) =
        ∑ j : Fin n, g j.succ := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [g, Fin.val_succ]
      have hexp : n + 2 - (j.val + 1) = n + 1 - j.val := by omega
      rw [hexp]
    rw [h1, hsucc]
    simp only [g, Fin.val_zero, Nat.sub_zero]
    ring
  have hB : (∑ j : Fin n, μ ^ (n + 2 - j.val) * v j.castSucc) =
      T0 - μ ^ (n + 2 - n) * v (Fin.last n) := by
    have h1 : (∑ j : Fin n, μ ^ (n + 2 - j.val) * v j.castSucc) =
        ∑ j : Fin n, g j.castSucc := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [g, Fin.val_castSucc]
    rw [h1, hcast0]
    simp only [g, Fin.val_last]
    ring
  have hterm1 : ∀ j : Fin n,
      μ ^ (n + 1 - j.val) * (v j.succ - μ * v j.castSucc) =
        μ ^ (n + 1 - j.val) * v j.succ -
          μ ^ (n + 2 - j.val) * v j.castSucc := by
    intro j
    have hexp : n + 2 - j.val = (n + 1 - j.val) + 1 := by omega
    have hpow : μ ^ (n + 1 - j.val) * μ = μ ^ (n + 2 - j.val) := by
      rw [hexp, pow_succ]
    calc μ ^ (n + 1 - j.val) * (v j.succ - μ * v j.castSucc)
        = μ ^ (n + 1 - j.val) * v j.succ -
            (μ ^ (n + 1 - j.val) * μ) * v j.castSucc := by ring
      _ = μ ^ (n + 1 - j.val) * v j.succ -
            μ ^ (n + 2 - j.val) * v j.castSucc := by rw [hpow]
  rw [Finset.sum_congr rfl (fun j _ => hterm1 j), Finset.sum_sub_distrib]
  have hlastterm : μ ^ (n + 1 - n) * (v 0 - μ * v (Fin.last n)) =
      μ * v 0 - μ ^ 2 * v (Fin.last n) := by
    have hexp : n + 1 - n = 1 := by omega
    rw [hexp]
    ring
  rw [hlastterm, hA, hB]
  have hexp1 : n + 2 - n = 2 := by omega
  rw [hexp1]
  have hpow : μ ^ (n + 2) = μ * μ ^ (n + 1) := by rw [pow_succ']
  rw [hpow, hμ]
  ring


lemma weightSum_eq_of_ker (n : ℕ) (μ : F) (s : Fin (n + 1) → F)
    (hs : s ≠ 0) (heig : subMap (finRotate (n + 1)) μ s = 0) :
    weightSum n μ s = ((n + 1 : ℕ) : F) * s 0 := by
  have hs0 := finRotate_ker_nonzero_zero_coord n μ s hs heig
  have hμ := finRotate_eigen_pow n μ s hs0 heig
  unfold weightSum
  have hterm : ∀ i : Fin (n + 1),
      μ ^ (n + 1 - i.val) * s i = s 0 := by
    intro i
    have hc := finRotate_ker_coord n μ s heig i
    rw [hc, ← mul_assoc, ← pow_add]
    have hnat : n + 1 - i.val + i.val = n + 1 :=
      Nat.sub_add_cancel (Nat.le_of_lt i.isLt)
    rw [hnat, hμ, one_mul]
  calc (∑ i : Fin (n + 1), μ ^ (n + 1 - i.val) * s i)
      = ∑ i : Fin (n + 1), s 0 := Finset.sum_congr rfl (fun i _ => hterm i)
    _ = Fintype.card (Fin (n + 1)) • s 0 := by
        rw [Finset.sum_const, Finset.card_univ]
    _ = ((n + 1 : ℕ) : F) * s 0 := by
        rw [Fintype.card_fin, nsmul_eq_mul]

theorem range_finRotate_subMap_iff (n : ℕ) (μ : F) (s : Fin (n + 1) → F)
    (hs : s ≠ 0) (heig : subMap (finRotate (n + 1)) μ s = 0) :
    s ∈ LinearMap.range (subMap (finRotate (n + 1)) μ) ↔
      ((n + 1 : ℕ) : F) = 0 := by
  have hs0 := finRotate_ker_nonzero_zero_coord n μ s hs heig
  have hμ := finRotate_eigen_pow n μ s hs0 heig
  constructor
  · rintro ⟨v, hv⟩
    have hw := weightSum_subMap_eq_zero n μ hμ v
    rw [hv] at hw
    have hws := weightSum_eq_of_ker n μ s hs heig
    rw [hws] at hw
    exact (mul_eq_zero.mp hw).resolve_right hs0
  · intro hzero
    have hμne : μ ≠ 0 := by
      intro h0
      rw [h0] at hμ
      rw [zero_pow (Nat.succ_ne_zero n)] at hμ
      exact zero_ne_one hμ
    let v : Fin (n + 1) → F := fun i => (i.val : F) * μ⁻¹ * s i
    refine ⟨v, ?_⟩
    funext i
    change v (finRotate (n + 1) i) - μ * v i = s i
    have heig_i : s (finRotate (n + 1) i) = μ * s i :=
      subMap_eq_zero_apply (finRotate (n + 1)) μ s heig i
    by_cases hlt : i.val < n
    · have hrot : finRotate (n + 1) i =
          ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ :=
        finRotate_of_lt (n := n) (k := i.val) hlt
      rw [hrot] at heig_i ⊢
      change ((i.val + 1 : ℕ) : F) * μ⁻¹ * s ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ -
        μ * ((i.val : F) * μ⁻¹ * s i) = s i
      rw [heig_i]
      have hcast : ((i.val + 1 : ℕ) : F) = (i.val : F) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hcast]
      field_simp [hμne]
      ring
    · have hin : i.val = n := by
        apply Nat.le_antisymm
        · exact Nat.le_of_lt_succ i.isLt
        · exact Nat.le_of_not_lt hlt
      have hi : i = Fin.last n := by
        apply Fin.ext
        exact hin
      subst hi
      rw [finRotate_last]
      change v 0 - μ * v (Fin.last n) = s (Fin.last n)
      have hv0 : v 0 = 0 := by
        simp [v]
      have hvlast : v (Fin.last n) = (n : F) * μ⁻¹ * s (Fin.last n) := by
        simp [v, Fin.val_last]
      rw [hv0, hvlast]
      have hn : (n : F) + 1 = 0 := by
        have hcast : ((n + 1 : ℕ) : F) = (n : F) + 1 := by
          rw [Nat.cast_add, Nat.cast_one]
        rw [← hcast]
        exact hzero
      have hnneg : (n : F) = -1 := by
        have h := congrArg (fun x : F => x - 1) hn
        simpa using h
      rw [hnneg]
      field_simp [hμne]
      ring


/-! ### Disjoint unions of cycles -/

variable {J₁ J₂ : Type*} [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]

/-- Permutation acting on the two summands of a disjoint union. -/
def sumPerm (σ₁ : Equiv.Perm J₁) (σ₂ : Equiv.Perm J₂) :
    Equiv.Perm (J₁ ⊕ J₂) :=
  Equiv.sumCongr σ₁ σ₂

/-- Split functions on a disjoint union into the two components. -/
noncomputable def sumFunEquiv :
    (J₁ ⊕ J₂ → F) ≃ₗ[F] (J₁ → F) × (J₂ → F) where
  toFun v := (fun a => v (Sum.inl a), fun b => v (Sum.inr b))
  invFun w := Sum.elim w.1 w.2
  map_add' v w := by
    apply Prod.ext <;> funext x <;> rfl
  map_smul' c v := by
    apply Prod.ext <;> funext x <;> rfl
  left_inv v := by
    funext x
    rcases x with a | b <;> rfl
  right_inv w := by
    apply Prod.ext <;> funext x <;> rfl

noncomputable def kerSumEquiv (σ₁ : Equiv.Perm J₁) (σ₂ : Equiv.Perm J₂) (c : F) :
    LinearMap.ker (subMap (sumPerm σ₁ σ₂) c) ≃ₗ[F]
      (LinearMap.ker (subMap σ₁ c) × LinearMap.ker (subMap σ₂ c)) :=
{ toFun := fun v =>
    (⟨(sumFunEquiv (F := F) v.1).1, by
      rw [LinearMap.mem_ker]
      funext a
      have hv : subMap (sumPerm σ₁ σ₂) c v.1 = 0 := v.2
      have h := congrFun hv (Sum.inl a)
      change (sumFunEquiv (F := F) v.1).1 (σ₁ a) - c * (sumFunEquiv (F := F) v.1).1 a = 0
      change v.1 (Sum.inl (σ₁ a)) - c * v.1 (Sum.inl a) = 0 at h
      exact h⟩,
    ⟨(sumFunEquiv (F := F) v.1).2, by
      rw [LinearMap.mem_ker]
      funext b
      have hv : subMap (sumPerm σ₁ σ₂) c v.1 = 0 := v.2
      have h := congrFun hv (Sum.inr b)
      change (sumFunEquiv (F := F) v.1).2 (σ₂ b) - c * (sumFunEquiv (F := F) v.1).2 b = 0
      change v.1 (Sum.inr (σ₂ b)) - c * v.1 (Sum.inr b) = 0 at h
      exact h⟩)
  invFun := fun w =>
    ⟨Sum.elim w.1.1 w.2.1, by
      rw [LinearMap.mem_ker]
      funext x
      rcases x with a | b
      · have h : subMap σ₁ c w.1.1 = 0 := w.1.2
        have h' := congrFun h a
        change w.1.1 (σ₁ a) - c * w.1.1 a = 0 at h'
        change Sum.elim w.1.1 w.2.1 (Sum.inl (σ₁ a)) -
          c * Sum.elim w.1.1 w.2.1 (Sum.inl a) = 0
        exact h'
      · have h : subMap σ₂ c w.2.1 = 0 := w.2.2
        have h' := congrFun h b
        change w.2.1 (σ₂ b) - c * w.2.1 b = 0 at h'
        change Sum.elim w.1.1 w.2.1 (Sum.inr (σ₂ b)) -
          c * Sum.elim w.1.1 w.2.1 (Sum.inr b) = 0
        exact h'⟩
  map_add' := fun v w => by
    apply Prod.ext <;> apply Subtype.ext <;> funext x <;> rfl
  map_smul' := fun a v => by
    apply Prod.ext <;> apply Subtype.ext <;> funext x <;> rfl
  left_inv := fun v => by
    apply Subtype.ext
    funext x
    rcases x with a | b <;> rfl
  right_inv := fun w => by
    apply Prod.ext <;> apply Subtype.ext <;> funext x <;> rfl }

theorem finrank_ker_sumPerm (σ₁ : Equiv.Perm J₁) (σ₂ : Equiv.Perm J₂) (c : F) :
    Module.finrank F (LinearMap.ker (subMap (sumPerm σ₁ σ₂) c)) =
      Module.finrank F (LinearMap.ker (subMap σ₁ c)) +
        Module.finrank F (LinearMap.ker (subMap σ₂ c)) := by
  rw [LinearEquiv.finrank_eq (kerSumEquiv σ₁ σ₂ c)]
  rw [Module.finrank_prod]

lemma range_sumPerm_mem_iff (σ₁ : Equiv.Perm J₁) (σ₂ : Equiv.Perm J₂) (μ : F)
    (y : J₁ ⊕ J₂ → F) :
    y ∈ LinearMap.range (subMap (sumPerm σ₁ σ₂) μ) ↔
      (fun a => y (Sum.inl a)) ∈ LinearMap.range (subMap σ₁ μ) ∧
      (fun b => y (Sum.inr b)) ∈ LinearMap.range (subMap σ₂ μ) := by
  constructor
  · rintro ⟨v, hv⟩
    constructor
    · refine ⟨fun a => v (Sum.inl a), ?_⟩
      funext a
      have h := congrFun hv (Sum.inl a)
      change v (Sum.inl (σ₁ a)) - μ * v (Sum.inl a) = y (Sum.inl a) at h
      exact h
    · refine ⟨fun b => v (Sum.inr b), ?_⟩
      funext b
      have h := congrFun hv (Sum.inr b)
      change v (Sum.inr (σ₂ b)) - μ * v (Sum.inr b) = y (Sum.inr b) at h
      exact h
  · rintro ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
    refine ⟨Sum.elim w₁ w₂, ?_⟩
    funext x
    rcases x with a | b
    · have h := congrFun hw₁ a
      change w₁ (σ₁ a) - μ * w₁ a = y (Sum.inl a) at h
      exact h
    · have h := congrFun hw₂ b
      change w₂ (σ₂ b) - μ * w₂ b = y (Sum.inr b) at h
      exact h

end Zpd.FzpdM2.OrbitDeg4
