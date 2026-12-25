import Research.Zpd.NilClassGen

set_option maxHeartbeats 4000000


/-!
# Nilpotent seven-dimensional algebras: the graded dimension lemma

This file proves `lem:graded-dimension` of `zpd-affine-rank-dim7.tex`:
if `A` is a nilpotent seven-dimensional associative algebra with `dim A² = 5`
and `dim Ann_l = dim Ann_r = 4`, then `dim A³ = 1` (and `A⁴ = 0`).

The proof follows the paper's strategy but replaces the `k = 2` and `k = 3`
case analyses by a single rank argument: the map `ρ : A² → Hom(V, A³)`,
`a ↦ (z ↦ a z)`, has kernel `Ann_l` (inside `A²`), hence rank `1`; similarly
the map `λ : A² → Hom(V, A³)`, `a ↦ (z ↦ z a)`, has rank `1`.  Every triple
product `(uv)w` is a value of both contractions, which forces `A³` to lie in
a line.
-/

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

open Zpd.Dim7
open ZpdNilClassGen

namespace ZpdNilStageAGen

variable {K : Type*} [Field K]

/-! ## Power arithmetic -/

/-- `A^i · A^j ⊆ A^{i+j}` in the `Zpd.Dim7Gen.apow` indexing (`Zpd.Dim7Gen.apow A m = A^{m+1}`). -/
lemma mulSub_apow_le (A : Alg7Gen K) : ∀ m n : ℕ,
    mulSub A (Zpd.Dim7Gen.apow A m) (Zpd.Dim7Gen.apow A n) ≤ Zpd.Dim7Gen.apow A (m + n + 1)
  | m, 0 => by
      have h : mulSub A (Zpd.Dim7Gen.apow A m) (Zpd.Dim7Gen.apow A 0) = Zpd.Dim7Gen.apow A (m + 1) := by
        rw [Zpd.Dim7Gen.apow_zero]
        exact (apow_succ_mulSub A m).symm
      rw [h]
  | m, n + 1 => by
      have h1 : mulSub A (Zpd.Dim7Gen.apow A m) (Zpd.Dim7Gen.apow A (n + 1))
          = mulSub A (Zpd.Dim7Gen.apow A m) (mulSub A (Zpd.Dim7Gen.apow A n) ⊤) := by
        rw [apow_succ_mulSub A n]
      rw [h1, ← mulSub_assoc]
      calc mulSub A (mulSub A (Zpd.Dim7Gen.apow A m) (Zpd.Dim7Gen.apow A n)) ⊤
          ≤ mulSub A (Zpd.Dim7Gen.apow A (m + n + 1)) ⊤ := mulSub_mono A (mulSub_apow_le A m n) le_rfl
        _ = Zpd.Dim7Gen.apow A (m + n + 1 + 1) := (apow_succ_mulSub A (m + n + 1)).symm
        _ = Zpd.Dim7Gen.apow A (m + (n + 1) + 1) := rfl

/-- `A² · A² ⊆ A⁴`. -/
lemma mulSub_A2_A2_le (A : Alg7Gen K) :
    mulSub A (Zpd.Dim7Gen.A2 A) (Zpd.Dim7Gen.A2 A) ≤ Zpd.Dim7Gen.apow A 3 :=
  mulSub_apow_le A 1 1

/-- When `A⁴ = 0`, products of two elements of `A²` vanish. -/
lemma mul_eq_zero_of_mem_A2 {A : Alg7Gen K} (hA4 : Zpd.Dim7Gen.apow A 3 = ⊥)
    {x y : V7 K} (hx : x ∈ Zpd.Dim7Gen.A2 A) (hy : y ∈ Zpd.Dim7Gen.A2 A) : A.mul x y = 0 := by
  have hmem : A.mul x y ∈ mulSub A (Zpd.Dim7Gen.A2 A) (Zpd.Dim7Gen.A2 A) := mul_mem_mulSub A hx hy
  have hbot : mulSub A (Zpd.Dim7Gen.A2 A) (Zpd.Dim7Gen.A2 A) ≤ (⊥ : Submodule K (V7 K)) := by
    rw [← hA4]
    exact mulSub_A2_A2_le A
  exact (Submodule.mem_bot K).mp (hbot hmem)

/-! ## The graded-dimension theorem -/

/-- `lem:graded-dimension`: if `A` is nilpotent with `dim A = 7`, `dim A² = 5`
and `dim Ann_l = dim Ann_r = 4`, then `dim A³ = 1`. -/
theorem finrank_A3_eq_one (A : Alg7Gen K) (hnil : Zpd.Dim7Gen.IsNilpotentAlg A)
    (hA2dim : Module.finrank K (Zpd.Dim7Gen.A2 A) = 5)
    (hLdim : Module.finrank K (Zpd.Dim7Gen.AnnL A) = 4)
    (hRdim : Module.finrank K (Zpd.Dim7Gen.AnnR A) = 4) :
    Module.finrank K (Zpd.Dim7Gen.apow A 2) = 1 := by
  have hbasic := nilpotent_structure_basic A hnil hA2dim hLdim hRdim
  obtain ⟨hLle, hRle, hA3L, hA3R, hA4, hsqL, hsqR⟩ := hbasic
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl (Zpd.Dim7Gen.A2 A)
  haveI : Module.Finite K ↥(Zpd.Dim7Gen.A2 A) := inferInstance
  haveI : Module.Finite K ↥(Zpd.Dim7Gen.apow A 2) := inferInstance
  haveI : Module.Finite K ↥V := inferInstance
  -- dimension of the complement `V`
  have hVdim : Module.finrank K V = 2 := by
    have h := Submodule.finrank_add_eq_of_isCompl hV
    rw [hA2dim, Zpd.Dim7Gen.finrank_V7] at h
    linarith
  -- ## Step 1: `dim A³ ≥ 1`
  have hA2_le : Zpd.Dim7Gen.A2 A ≤ mulSub A V V ⊔ Zpd.Dim7Gen.apow A 2 := by
    have htop : Zpd.Dim7Gen.A2 A = mulSub A ⊤ ⊤ := by
      rw [Zpd.Dim7Gen.A2_eq]
      exact (mulSub_top_eq_powStep A ⊤).symm
    have hVpart : mulSub A V ⊤ ≤ mulSub A V V ⊔ Zpd.Dim7Gen.apow A 2 := by
      have htop2 : (⊤ : Submodule K (V7 K)) = V ⊔ Zpd.Dim7Gen.A2 A := by
        rw [sup_comm]
        exact (hV.sup_eq_top).symm
      have h2 : mulSub A V (Zpd.Dim7Gen.A2 A) ≤ Zpd.Dim7Gen.apow A 2 := by
        calc mulSub A V (Zpd.Dim7Gen.A2 A) ≤ mulSub A ⊤ (Zpd.Dim7Gen.A2 A) := mulSub_mono A le_top le_rfl
          _ = Zpd.Dim7Gen.apow A 2 := mulSub_top_right_eq_apow A 1
      calc mulSub A V ⊤ = mulSub A V (V ⊔ Zpd.Dim7Gen.A2 A) := by rw [htop2]
        _ = mulSub A V V ⊔ mulSub A V (Zpd.Dim7Gen.A2 A) := mulSub_sup_right A V V (Zpd.Dim7Gen.A2 A)
        _ ≤ mulSub A V V ⊔ Zpd.Dim7Gen.apow A 2 := sup_le le_sup_left (le_trans h2 le_sup_right)
    calc Zpd.Dim7Gen.A2 A = mulSub A ⊤ ⊤ := htop
      _ = mulSub A (Zpd.Dim7Gen.A2 A ⊔ V) ⊤ :=
          (congrArg (fun S => mulSub A S ⊤) hV.sup_eq_top).symm
      _ = mulSub A (Zpd.Dim7Gen.A2 A) ⊤ ⊔ mulSub A V ⊤ := mulSub_sup_left A (Zpd.Dim7Gen.A2 A) V ⊤
      _ = Zpd.Dim7Gen.apow A 2 ⊔ mulSub A V ⊤ := by
          rw [show mulSub A (Zpd.Dim7Gen.A2 A) ⊤ = Zpd.Dim7Gen.apow A 2 from (apow_succ_mulSub A 1).symm]
      _ ≤ mulSub A V V ⊔ Zpd.Dim7Gen.apow A 2 := sup_le le_sup_right hVpart
  have hk_ge : 1 ≤ Module.finrank K (Zpd.Dim7Gen.apow A 2) := by
    have hmono : Module.finrank K (Zpd.Dim7Gen.A2 A) ≤
        Module.finrank K ↥(mulSub A V V ⊔ Zpd.Dim7Gen.apow A 2) := Submodule.finrank_mono hA2_le
    have hsup := Submodule.finrank_add_le_finrank_add_finrank (mulSub A V V) (Zpd.Dim7Gen.apow A 2)
    have hmul := finrank_mulSub_le A V V
    rw [hVdim] at hmul
    linarith
  -- ## Step 2: the contraction maps `rho` and `lam`
  have hmulA3 : ∀ (a z : V7 K), a ∈ Zpd.Dim7Gen.A2 A → A.mul a z ∈ Zpd.Dim7Gen.apow A 2 := by
    intro a z ha
    have h := mul_mem_mulSub (A := A) (U := Zpd.Dim7Gen.A2 A) (W := ⊤) ha
      (Submodule.mem_top : z ∈ (⊤ : Submodule K (V7 K)))
    have h' : mulSub A (Zpd.Dim7Gen.A2 A) ⊤ = Zpd.Dim7Gen.apow A 2 := (apow_succ_mulSub A 1).symm
    rwa [h'] at h
  have hmulA3' : ∀ (a z : V7 K), a ∈ Zpd.Dim7Gen.A2 A → A.mul z a ∈ Zpd.Dim7Gen.apow A 2 := by
    intro a z ha
    have h := mul_mem_mulSub (A := A) (U := ⊤) (W := Zpd.Dim7Gen.A2 A)
      (Submodule.mem_top : z ∈ (⊤ : Submodule K (V7 K))) ha
    have h' : mulSub A ⊤ (Zpd.Dim7Gen.A2 A) = Zpd.Dim7Gen.apow A 2 := mulSub_top_right_eq_apow A 1
    rwa [h'] at h
  let rho : (Zpd.Dim7Gen.A2 A) →ₗ[K] (V →ₗ[K] (Zpd.Dim7Gen.apow A 2)) :=
    { toFun := fun a =>
        { toFun := fun z => ⟨A.mul (a : V7 K) (z : V7 K), hmulA3 (a : V7 K) (z : V7 K) a.2⟩
          map_add' := fun z z' =>
            Subtype.ext (A.mul_add_right (a : V7 K) (z : V7 K) (z' : V7 K))
          map_smul' := fun c z =>
            Subtype.ext (A.mul_smul_right c (a : V7 K) (z : V7 K)) }
      map_add' := fun a b => by
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        exact A.mul_add_left (a : V7 K) (b : V7 K) (z : V7 K)
      map_smul' := fun c a => by
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        exact A.mul_smul_left c (a : V7 K) (z : V7 K) }
  let lam : (Zpd.Dim7Gen.A2 A) →ₗ[K] (V →ₗ[K] (Zpd.Dim7Gen.apow A 2)) :=
    { toFun := fun a =>
        { toFun := fun z => ⟨A.mul (z : V7 K) (a : V7 K), hmulA3' (a : V7 K) (z : V7 K) a.2⟩
          map_add' := fun z z' =>
            Subtype.ext (A.mul_add_left (z : V7 K) (z' : V7 K) (a : V7 K))
          map_smul' := fun c z =>
            Subtype.ext (A.mul_smul_left c (z : V7 K) (a : V7 K)) }
      map_add' := fun a b => by
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        exact A.mul_add_right (z : V7 K) (a : V7 K) (b : V7 K)
      map_smul' := fun c a => by
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        exact A.mul_smul_right c (z : V7 K) (a : V7 K) }
  -- kernel of `rho` is `Ann_l`
  have hkerrho : Module.finrank K (LinearMap.ker rho) = 4 := by
    let e : Zpd.Dim7Gen.AnnL A ≃ₗ[K] LinearMap.ker rho :=
      { toFun := fun x => ⟨⟨(x : V7 K), hLle x.2⟩, by
          rw [LinearMap.mem_ker]
          apply LinearMap.ext
          intro z
          apply Subtype.ext
          exact (Zpd.Dim7Gen.mem_AnnL.mp x.2) (z : V7 K)⟩
        invFun := fun a => ⟨a.1.1, by
          intro y
          have hz0 : ∀ z : V, A.mul a.1.1 (z : V7 K) = 0 := by
            intro z
            have h := LinearMap.congr_fun (LinearMap.mem_ker.mp a.2) z
            exact congrArg (fun w : Zpd.Dim7Gen.apow A 2 => (w : V7 K)) h
          have hy : y ∈ Zpd.Dim7Gen.A2 A ⊔ V := by
            rw [hV.sup_eq_top]
            exact Submodule.mem_top
          obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
          rw [A.mul_add_right, hz0 ⟨w, hw⟩,
            mul_eq_zero_of_mem_A2 hA4 a.1.2 hb, add_zero]⟩
        left_inv := fun x => by apply Subtype.ext; rfl
        right_inv := fun a => by apply Subtype.ext; apply Subtype.ext; rfl
        map_add' := fun x y => by apply Subtype.ext; apply Subtype.ext; rfl
        map_smul' := fun c x => by apply Subtype.ext; apply Subtype.ext; rfl }
    rw [← e.finrank_eq]
    exact hLdim
  -- kernel of `lam` is `Ann_r`
  have hkerlam : Module.finrank K (LinearMap.ker lam) = 4 := by
    let e : Zpd.Dim7Gen.AnnR A ≃ₗ[K] LinearMap.ker lam :=
      { toFun := fun x => ⟨⟨(x : V7 K), hRle x.2⟩, by
          rw [LinearMap.mem_ker]
          apply LinearMap.ext
          intro z
          apply Subtype.ext
          exact (Zpd.Dim7Gen.mem_AnnR.mp x.2) (z : V7 K)⟩
        invFun := fun a => ⟨a.1.1, by
          intro y
          have hz0 : ∀ z : V, A.mul (z : V7 K) a.1.1 = 0 := by
            intro z
            have h := LinearMap.congr_fun (LinearMap.mem_ker.mp a.2) z
            exact congrArg (fun w : Zpd.Dim7Gen.apow A 2 => (w : V7 K)) h
          have hy : y ∈ Zpd.Dim7Gen.A2 A ⊔ V := by
            rw [hV.sup_eq_top]
            exact Submodule.mem_top
          obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
          rw [A.mul_add_left, hz0 ⟨w, hw⟩,
            mul_eq_zero_of_mem_A2 hA4 hb a.1.2, add_zero]⟩
        left_inv := fun x => by apply Subtype.ext; rfl
        right_inv := fun a => by apply Subtype.ext; apply Subtype.ext; rfl
        map_add' := fun x y => by apply Subtype.ext; apply Subtype.ext; rfl
        map_smul' := fun c x => by apply Subtype.ext; apply Subtype.ext; rfl }
    rw [← e.finrank_eq]
    exact hRdim
  -- Choose elements of `A²` outside the annihilators.  Since `A² = Ann_l + K a0`
  -- (and similarly for `Ann_r`), every element of `A²` acts on `V` as a
  -- multiple of the action of `a0`.
  obtain ⟨a0, ha0A2, ha0notL⟩ : ∃ a : V7 K, a ∈ Zpd.Dim7Gen.A2 A ∧ a ∉ Zpd.Dim7Gen.AnnL A := by
    by_contra h
    push_neg at h
    have hle : Zpd.Dim7Gen.A2 A ≤ Zpd.Dim7Gen.AnnL A := fun x hx => h x hx
    have hfin := Submodule.finrank_mono hle
    rw [hA2dim, hLdim] at hfin
    exact absurd hfin (by norm_num)
  let a0A2 : Zpd.Dim7Gen.A2 A := ⟨a0, ha0A2⟩
  let phi : V →ₗ[K] (Zpd.Dim7Gen.apow A 2) := rho a0A2
  have ha0ne : a0 ≠ 0 := by
    intro h0
    apply ha0notL
    rw [h0]
    exact (Zpd.Dim7Gen.AnnL A).zero_mem
  have hphine : phi ≠ 0 := by
    intro h0
    apply ha0notL
    rw [Zpd.Dim7Gen.mem_AnnL]
    intro y
    have hz0 : ∀ z : V, A.mul a0 (z : V7 K) = 0 := by
      intro z
      have h := LinearMap.congr_fun h0 z
      exact congrArg (fun w : Zpd.Dim7Gen.apow A 2 => (w : V7 K)) h
    have hy : y ∈ Zpd.Dim7Gen.A2 A ⊔ V := by
      rw [hV.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    rw [A.mul_add_right, hz0 ⟨z, hz⟩,
      mul_eq_zero_of_mem_A2 hA4 ha0A2 hb, add_zero]
  have hfacrho : ∀ a : Zpd.Dim7Gen.A2 A, ∃ c : K, rho a = c • phi := by
    have hspan_eq : Zpd.Dim7Gen.AnnL A ⊔ Submodule.span K {a0} = Zpd.Dim7Gen.A2 A := by
      have hle : Zpd.Dim7Gen.AnnL A ⊔ Submodule.span K {a0} ≤ Zpd.Dim7Gen.A2 A := by
        refine sup_le hLle ?_
        rw [Submodule.span_le]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact ha0A2
      have hdis : Zpd.Dim7Gen.AnnL A ⊓ Submodule.span K {a0} = ⊥ := by
        apply le_antisymm _ bot_le
        intro x hx
        rw [Submodule.mem_inf] at hx
        obtain ⟨hxL, hxspan⟩ := hx
        rw [Submodule.mem_span_singleton] at hxspan
        obtain ⟨c, hc⟩ := hxspan
        rw [Submodule.mem_bot]
        by_cases hc0 : c = 0
        · rw [hc0, zero_smul] at hc
          exact hc.symm
        · exfalso
          apply ha0notL
          have hx' : c • a0 ∈ Zpd.Dim7Gen.AnnL A := by rw [hc]; exact hxL
          have h := (Zpd.Dim7Gen.AnnL A).smul_mem c⁻¹ hx'
          rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h
          exact h
      have hfin := Submodule.finrank_sup_add_finrank_inf_eq
        (Zpd.Dim7Gen.AnnL A) (Submodule.span K {a0})
      rw [hdis, finrank_bot, add_zero, hLdim, finrank_span_singleton ha0ne] at hfin
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      rw [hfin, hA2dim]
    intro a
    have hmem : (a : V7 K) ∈ Zpd.Dim7Gen.AnnL A ⊔ Submodule.span K {a0} := by
      rw [hspan_eq]
      exact a.2
    obtain ⟨l, hl, w, hw, haw⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
    refine ⟨c, ?_⟩
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change A.mul (a : V7 K) (z : V7 K) = (c • phi) z
    rw [← haw, ← hc, A.mul_add_left, A.mul_smul_left]
    have hlz : A.mul l (z : V7 K) = 0 := (Zpd.Dim7Gen.mem_AnnL.mp hl) (z : V7 K)
    rw [hlz, zero_add]
    rw [LinearMap.smul_apply]
    rfl
  obtain ⟨a1, ha1A2, ha1notR⟩ : ∃ a : V7 K, a ∈ Zpd.Dim7Gen.A2 A ∧ a ∉ Zpd.Dim7Gen.AnnR A := by
    by_contra h
    push_neg at h
    have hle : Zpd.Dim7Gen.A2 A ≤ Zpd.Dim7Gen.AnnR A := fun x hx => h x hx
    have hfin := Submodule.finrank_mono hle
    rw [hA2dim, hRdim] at hfin
    exact absurd hfin (by norm_num)
  let a1A2 : Zpd.Dim7Gen.A2 A := ⟨a1, ha1A2⟩
  let psi : V →ₗ[K] (Zpd.Dim7Gen.apow A 2) := lam a1A2
  have ha1ne : a1 ≠ 0 := by
    intro h0
    apply ha1notR
    rw [h0]
    exact (Zpd.Dim7Gen.AnnR A).zero_mem
  have hpsine : psi ≠ 0 := by
    intro h0
    apply ha1notR
    rw [Zpd.Dim7Gen.mem_AnnR]
    intro y
    have hz0 : ∀ z : V, A.mul (z : V7 K) a1 = 0 := by
      intro z
      have h := LinearMap.congr_fun h0 z
      exact congrArg (fun w : Zpd.Dim7Gen.apow A 2 => (w : V7 K)) h
    have hy : y ∈ Zpd.Dim7Gen.A2 A ⊔ V := by
      rw [hV.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    rw [A.mul_add_left, hz0 ⟨z, hz⟩,
      mul_eq_zero_of_mem_A2 hA4 hb ha1A2, add_zero]
  have hfaclam : ∀ a : Zpd.Dim7Gen.A2 A, ∃ c : K, lam a = c • psi := by
    have hspan_eq : Zpd.Dim7Gen.AnnR A ⊔ Submodule.span K {a1} = Zpd.Dim7Gen.A2 A := by
      have hle : Zpd.Dim7Gen.AnnR A ⊔ Submodule.span K {a1} ≤ Zpd.Dim7Gen.A2 A := by
        refine sup_le hRle ?_
        rw [Submodule.span_le]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact ha1A2
      have hdis : Zpd.Dim7Gen.AnnR A ⊓ Submodule.span K {a1} = ⊥ := by
        apply le_antisymm _ bot_le
        intro x hx
        rw [Submodule.mem_inf] at hx
        obtain ⟨hxR, hxspan⟩ := hx
        rw [Submodule.mem_span_singleton] at hxspan
        obtain ⟨c, hc⟩ := hxspan
        rw [Submodule.mem_bot]
        by_cases hc0 : c = 0
        · rw [hc0, zero_smul] at hc
          exact hc.symm
        · exfalso
          apply ha1notR
          have hx' : c • a1 ∈ Zpd.Dim7Gen.AnnR A := by rw [hc]; exact hxR
          have h := (Zpd.Dim7Gen.AnnR A).smul_mem c⁻¹ hx'
          rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h
          exact h
      have hfin := Submodule.finrank_sup_add_finrank_inf_eq
        (Zpd.Dim7Gen.AnnR A) (Submodule.span K {a1})
      rw [hdis, finrank_bot, add_zero, hRdim, finrank_span_singleton ha1ne] at hfin
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      rw [hfin, hA2dim]
    intro a
    have hmem : (a : V7 K) ∈ Zpd.Dim7Gen.AnnR A ⊔ Submodule.span K {a1} := by
      rw [hspan_eq]
      exact a.2
    obtain ⟨l, hl, w, hw, haw⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
    refine ⟨c, ?_⟩
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change A.mul (z : V7 K) (a : V7 K) = (c • psi) z
    rw [← haw, ← hc, A.mul_add_right, A.mul_smul_right]
    have hlz : A.mul (z : V7 K) l = 0 := (Zpd.Dim7Gen.mem_AnnR.mp hl) (z : V7 K)
    rw [hlz, zero_add]
    rw [LinearMap.smul_apply]
    rfl
  -- ## Step 3: `A³` is spanned by triple products of elements of `V`
  have hA3eq : Zpd.Dim7Gen.apow A 2 = mulSub A (mulSub A V V) V := by
    have hVV : mulSub A V V ≤ Zpd.Dim7Gen.A2 A := by
      rw [mulSub_le_iff]
      intro u _ v _
      exact Zpd.Dim7Gen.mul_mem_A2 A u v
    apply le_antisymm
    · have hA3' : Zpd.Dim7Gen.apow A 2 = mulSub A (Zpd.Dim7Gen.A2 A) ⊤ := (apow_succ_mulSub A 1)
      rw [hA3']
      refine le_trans (mulSub_mono A hA2_le le_rfl) ?_
      rw [mulSub_sup_left]
      have hA3top : mulSub A (Zpd.Dim7Gen.apow A 2) ⊤ = ⊥ := by
        rw [← apow_succ_mulSub A 2]
        exact hA4
      rw [hA3top, sup_bot_eq]
      rw [← hV.sup_eq_top, mulSub_sup_right]
      refine sup_le ?_ le_rfl
      have h2 : mulSub A (mulSub A V V) (Zpd.Dim7Gen.A2 A) ≤ Zpd.Dim7Gen.apow A 3 :=
        le_trans (mulSub_mono A hVV le_rfl) (mulSub_A2_A2_le A)
      rw [hA4] at h2
      exact le_trans h2 bot_le
    · calc mulSub A (mulSub A V V) V ≤ mulSub A (Zpd.Dim7Gen.A2 A) ⊤ := mulSub_mono A hVV le_top
        _ = Zpd.Dim7Gen.apow A 2 := (apow_succ_mulSub A 1).symm
  -- ## Step 4: a nonzero triple product
  have hA3ne : Zpd.Dim7Gen.apow A 2 ≠ ⊥ := by
    intro h
    have hz : Module.finrank K (Zpd.Dim7Gen.apow A 2) = 0 := by rw [h, finrank_bot]
    linarith
  have hex : ∃ u v z : V, A.mul (A.mul (u : V7 K) (v : V7 K)) (z : V7 K) ≠ 0 := by
    by_contra hnot
    push_neg at hnot
    apply hA3ne
    rw [hA3eq, mulSub_eq_span, Submodule.span_eq_bot]
    rintro w ⟨x, hx, z, hz, rfl⟩
    rw [mulSub_eq_span] at hx
    refine Submodule.span_induction
      (p := fun x _ => A.mul x (z : V7 K) = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨u, hu, v, hv, rfl⟩
      exact hnot ⟨u, hu⟩ ⟨v, hv⟩ ⟨z, hz⟩
    · exact A.mul_zero_left (z : V7 K)
    · intro a b _ _ ha hb
      rw [A.mul_add_left, ha, hb, add_zero]
    · intro c a _ ha
      rw [A.mul_smul_left, ha, smul_zero]
  obtain ⟨u₀, v₀, z₀, hT₀⟩ := hex
  -- the scalar `c₀` for the pair `(u₀, v₀)` is nonzero
  obtain ⟨c₀, hc₀⟩ := hfacrho ⟨A.mul (u₀ : V7 K) (v₀ : V7 K), Zpd.Dim7Gen.mul_mem_A2 A _ _⟩
  have hc₀ne : c₀ ≠ 0 := by
    intro h0
    apply hT₀
    have h := LinearMap.congr_fun hc₀ z₀
    have h2 := congrArg (fun w : Zpd.Dim7Gen.apow A 2 => (w : V7 K)) h
    rw [h0] at h2
    have h3 : (((0 : K) • phi) z₀ : V7 K) = 0 := by
      rw [zero_smul]
      rfl
    rw [h3] at h2
    exact h2
  -- ## Step 5: all values of `phi` lie in the line spanned by `psi u₀`
  have hphisp : ∀ z : V, phi z ∈ Submodule.span K ({psi u₀} : Set (Zpd.Dim7Gen.apow A 2)) := by
    intro z
    obtain ⟨d, hd⟩ := hfaclam ⟨A.mul (v₀ : V7 K) (z : V7 K), Zpd.Dim7Gen.mul_mem_A2 A _ _⟩
    have h1 : (lam ⟨A.mul (v₀ : V7 K) (z : V7 K), Zpd.Dim7Gen.mul_mem_A2 A _ _⟩) u₀ = d • psi u₀ := by
      rw [hd, LinearMap.smul_apply]
    have h2 : (rho ⟨A.mul (u₀ : V7 K) (v₀ : V7 K), Zpd.Dim7Gen.mul_mem_A2 A _ _⟩) z =
        (lam ⟨A.mul (v₀ : V7 K) (z : V7 K), Zpd.Dim7Gen.mul_mem_A2 A _ _⟩) u₀ := by
      apply Subtype.ext
      show A.mul (A.mul (u₀ : V7 K) (v₀ : V7 K)) (z : V7 K)
        = A.mul (u₀ : V7 K) (A.mul (v₀ : V7 K) (z : V7 K))
      exact A.mul_assoc (u₀ : V7 K) (v₀ : V7 K) (z : V7 K)
    have h3 : (rho ⟨A.mul (u₀ : V7 K) (v₀ : V7 K), Zpd.Dim7Gen.mul_mem_A2 A _ _⟩) z = c₀ • phi z := by
      rw [hc₀, LinearMap.smul_apply]
    have h4 : c₀ • phi z = d • psi u₀ := by
      rw [← h3, h2, h1]
    have h5 : phi z = (c₀⁻¹ * d) • psi u₀ := by
      calc phi z = c₀⁻¹ • (c₀ • phi z) := by
              rw [smul_smul, inv_mul_cancel₀ hc₀ne, one_smul]
        _ = c₀⁻¹ • (d • psi u₀) := by rw [h4]
        _ = (c₀⁻¹ * d) • psi u₀ := by rw [smul_smul]
    rw [h5]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hrangephi_le : LinearMap.range phi ≤ Submodule.span K ({psi u₀} : Set (Zpd.Dim7Gen.apow A 2)) := by
    intro x hx
    obtain ⟨z, rfl⟩ := hx
    exact hphisp z
  have hrange_dim : Module.finrank K (LinearMap.range phi) ≤ 1 := by
    have hmono := Submodule.finrank_mono hrangephi_le
    have hspanle : Module.finrank K (Submodule.span K ({psi u₀} : Set (Zpd.Dim7Gen.apow A 2))) ≤ 1 := by
      by_cases hpsi : psi u₀ = 0
      · rw [hpsi, Submodule.span_singleton_eq_bot.mpr rfl]
        rw [finrank_bot]
        exact Nat.zero_le 1
      · rw [finrank_span_singleton hpsi]
    linarith
  -- ## Step 6: `A³` is contained in the image of `phi`
  have hA3_le_range : Zpd.Dim7Gen.apow A 2 ≤ (LinearMap.range phi).map (Submodule.subtype (Zpd.Dim7Gen.apow A 2)) := by
    intro y hy
    have hy' : y ∈ mulSub A (mulSub A V V) V := by
      have h := hy
      rw [hA3eq] at h
      exact h
    rw [mulSub_eq_span] at hy'
    refine Submodule.span_induction
      (p := fun w _ => w ∈ (LinearMap.range phi).map (Submodule.subtype (Zpd.Dim7Gen.apow A 2)))
      ?_ ?_ ?_ ?_ hy'
    · rintro w ⟨x, hx, z, hz, rfl⟩
      rw [mulSub_eq_span] at hx
      refine Submodule.span_induction
        (p := fun x0 _ => A.mul x0 (z : V7 K) ∈
          (LinearMap.range phi).map (Submodule.subtype (Zpd.Dim7Gen.apow A 2))) ?_ ?_ ?_ ?_ hx
      · rintro x0 ⟨u, hu, v, hv, rfl⟩
        obtain ⟨c, hc⟩ := hfacrho ⟨A.mul u v, Zpd.Dim7Gen.mul_mem_A2 A u v⟩
        have hcz : (rho ⟨A.mul u v, Zpd.Dim7Gen.mul_mem_A2 A u v⟩) ⟨z, hz⟩ =
            c • phi ⟨z, hz⟩ := by
          rw [hc]
          rfl
        refine ⟨phi (c • (⟨z, hz⟩ : V)), LinearMap.mem_range_self phi _, ?_⟩
        show (phi (c • (⟨z, hz⟩ : V)) : V7 K) = A.mul (A.mul u v) (z : V7 K)
        rw [map_smul]
        exact (congrArg (fun w : Zpd.Dim7Gen.apow A 2 => (w : V7 K)) hcz).symm
      · rw [A.mul_zero_left]
        exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        rw [A.mul_add_left]
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [A.mul_smul_left]
        exact Submodule.smul_mem _ c ha
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      exact Submodule.smul_mem _ c ha
  have hle : Module.finrank K (Zpd.Dim7Gen.apow A 2) ≤ 1 := by
    have hmono := Submodule.finrank_mono hA3_le_range
    rw [Submodule.finrank_map_subtype_eq] at hmono
    linarith
  exact le_antisymm hle hk_ge

end ZpdNilStageAGen
