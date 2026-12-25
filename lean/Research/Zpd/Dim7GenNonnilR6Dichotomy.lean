import Research.Zpd.Dim7GenNonnilR6Positive
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tensor rank-one structure in the six-dimensional corner

The multiplication map `C/L_C ⊗ C/R_C → C²` is an isomorphism when
`dim C = 6`.  Associativity forces it to have rank-one form in both variables.
-/

open LinearMap
open Zpd.Dim7
open ZpdGenNonnil
open scoped TensorProduct

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZpdGenNonnilR6

variable {K : Type*} [Field K]

/-- If linear maps `f : U → U`, `g : V → V` on two-dimensional spaces satisfy
`f u ⊗ v = u ⊗ g v` for all `u, v`, then both are the same scalar multiple of
the identity. -/
lemma exists_scalar_of_tmul_eq_fin2 {U V : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (bU : Module.Basis (Fin 2) K U) (bV : Module.Basis (Fin 2) K V)
    (f : U →ₗ[K] U) (g : V →ₗ[K] V)
    (h : ∀ u v, f u ⊗ₜ[K] v = u ⊗ₜ[K] g v) :
    ∃ lam : K, f = lam • LinearMap.id ∧ g = lam • LinearMap.id := by
  let M : Fin 2 → Fin 2 → K := fun k i => bU.repr (f (bU i)) k
  let N : Fin 2 → Fin 2 → K := fun l j => bV.repr (g (bV j)) l
  have hcoef : ∀ i j k l : Fin 2, bV.repr (bV j) l * M k i = N l j * bU.repr (bU i) k := by
    intro i j k l
    have hh := congrArg (fun t : U ⊗[K] V =>
      (Module.Basis.tensorProduct bU bV).repr t (k, l)) (h (bU i) (bV j))
    simpa [M, N, Module.Basis.tensorProduct_repr_tmul_apply] using hh
  have hM10 : M 1 0 = 0 := by
    have hh := hcoef 0 0 1 0
    simpa [M, N, Module.Basis.repr_self, Finsupp.single_apply] using hh
  have hM01 : M 0 1 = 0 := by
    have hh := hcoef 1 1 0 1
    simpa [M, N, Module.Basis.repr_self, Finsupp.single_apply] using hh
  have hM00N00 : M 0 0 = N 0 0 := by
    have hh := hcoef 0 0 0 0
    simpa [M, N, Module.Basis.repr_self, Finsupp.single_apply] using hh
  have hM00N11 : M 0 0 = N 1 1 := by
    have hh := hcoef 0 1 0 1
    simpa [M, N, Module.Basis.repr_self, Finsupp.single_apply] using hh
  have hM11N11 : M 1 1 = N 1 1 := by
    have hh := hcoef 1 1 1 1
    simpa [M, N, Module.Basis.repr_self, Finsupp.single_apply] using hh
  have hN10 : N 1 0 = 0 := by
    have hh := hcoef 0 0 0 1
    simpa [M, N, Module.Basis.repr_self, Finsupp.single_apply] using hh.symm
  have hN01 : N 0 1 = 0 := by
    have hh := hcoef 1 1 1 0
    simpa [M, N, Module.Basis.repr_self, Finsupp.single_apply] using hh.symm
  have hM11eq : M 1 1 = M 0 0 := hM11N11.trans hM00N11.symm
  refine ⟨M 0 0, ?_, ?_⟩
  · apply bU.ext
    intro i
    apply bU.repr.injective
    ext k
    change bU.repr (f (bU i)) k =
      bU.repr (((M 0 0) • LinearMap.id) (bU i)) k
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    fin_cases i <;> fin_cases k <;>
      simp [M, hM10, hM01, hM11eq]
  · apply bV.ext
    intro j
    apply bV.repr.injective
    ext l
    change bV.repr (g (bV j)) l =
      bV.repr (((M 0 0) • LinearMap.id) (bV j)) l
    rw [LinearMap.smul_apply, LinearMap.id_apply]
    fin_cases j <;> fin_cases l
    · simpa [N] using hM00N00.symm
    · simpa [N] using hN10
    · simpa [N] using hN01
    · simpa [N] using hM00N11.symm

/-- In the `r = 6` corner, either all triple products vanish, or `C² C = C²`. -/
theorem r6_C3_zero_or_mulSpan_C2_C_eq
    (A : Alg7Gen K) (e : AlgCarrier A)
    (he : e * e = e) (hne : e ≠ 0) (hA : InDecompClass A)
    (hr : Module.finrank K (ZpdPeirce.C (K := K) e) = 6) :
    C3Zero A e ∨
      ZpdPeirce.mulSpan (K := K) (ZpdPeirce.C2 (K := K) e)
        (ZpdPeirce.C (K := K) e) = ZpdPeirce.C2 (K := K) e := by
  classical
  obtain ⟨hS, hX, hY, hC2, hLC, hRC⟩ :=
    dimC_eq_six_corner_dims A e he hne hA hr
  let C : Submodule K (AlgCarrier A) := ZpdPeirce.C (K := K) e
  let C2 : Submodule K (AlgCarrier A) := ZpdPeirce.C2 (K := K) e
  have hC2_le_C : C2 ≤ C := ZpdPeirce.C2_le_C (K := K) e he
  let U : Type _ := ZpdPeirce.C (K := K) e ⧸ LCsub A e
  let V : Type _ := ZpdPeirce.C (K := K) e ⧸ RCsub A e
  let T : U ⊗[K] V →ₗ[K] AlgCarrier A := mulCTensor A e
  have hT_range : LinearMap.range T = C2 :=
    (C2_eq_range_mulCTensor A e).symm
  have hUfin : Module.finrank K U = 2 := by
    have h := Submodule.finrank_quotient_add_finrank (LCsub A e)
    rw [finrank_LCsub, hLC, hr] at h
    have h' : Module.finrank K U + 4 = 2 + 4 := by simpa using h
    exact Nat.add_right_cancel h'
  have hVfin : Module.finrank K V = 2 := by
    have h := Submodule.finrank_quotient_add_finrank (RCsub A e)
    rw [finrank_RCsub, hRC, hr] at h
    have h' : Module.finrank K V + 4 = 2 + 4 := by simpa using h
    exact Nat.add_right_cancel h'
  have hdomain : Module.finrank K (U ⊗[K] V) = 4 := by
    rw [Module.finrank_tensorProduct, hUfin, hVfin]
  have hT_range_fin : Module.finrank K (LinearMap.range T) = 4 := by
    rw [hT_range, hC2]
  have hT_inj : Function.Injective T := by
    have hker0 : Module.finrank K (LinearMap.ker T) = 0 := by
      have h := LinearMap.finrank_range_add_finrank_ker T
      rw [hT_range_fin, hdomain] at h
      have h' : 4 + Module.finrank K (LinearMap.ker T) = 4 + 0 := by simpa using h
      exact Nat.add_left_cancel h'
    exact LinearMap.ker_eq_bot.mp ((Submodule.finrank_eq_zero).mp hker0)
  have hT_mem_C : ∀ t, T t ∈ ZpdPeirce.C (K := K) e := by
    intro t
    have hmem : T t ∈ LinearMap.range T := ⟨t, rfl⟩
    rw [hT_range] at hmem
    exact hC2_le_C hmem
  let TC : U ⊗[K] V →ₗ[K] ZpdPeirce.C (K := K) e := T.codRestrict C hT_mem_C
  have hTC_inj : Function.Injective TC := by
    intro x y hxy
    apply hT_inj
    exact congrArg Subtype.val hxy
  have hTC_tmul (a b : ZpdPeirce.C (K := K) e) :
      TC (Submodule.Quotient.mk a ⊗ₜ[K] Submodule.Quotient.mk b) =
        ⟨(a : AlgCarrier A) * (b : AlgCarrier A),
          ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C (K := K) he a.2 b.2⟩ := by
    apply Subtype.ext
    change T (Submodule.Quotient.mk a ⊗ₜ[K] Submodule.Quotient.mk b) =
      (a : AlgCarrier A) * (b : AlgCarrier A)
    exact mulCTensor_tmul A e a b
  let α : U ⊗[K] V →ₗ[K] U := (Submodule.mkQ (LCsub A e)).comp TC
  let β : U ⊗[K] V →ₗ[K] V := (Submodule.mkQ (RCsub A e)).comp TC
  have hα_tmul (a b : ZpdPeirce.C (K := K) e) :
      α (Submodule.Quotient.mk a ⊗ₜ[K] Submodule.Quotient.mk b) =
        Submodule.Quotient.mk
          (⟨(a : AlgCarrier A) * (b : AlgCarrier A),
            ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C (K := K) he a.2 b.2⟩ :
            ZpdPeirce.C (K := K) e) := by
    change (Submodule.mkQ (LCsub A e))
      (TC (Submodule.Quotient.mk a ⊗ₜ[K] Submodule.Quotient.mk b)) = _
    rw [hTC_tmul]
    rfl
  have hβ_tmul (a b : ZpdPeirce.C (K := K) e) :
      β (Submodule.Quotient.mk a ⊗ₜ[K] Submodule.Quotient.mk b) =
        Submodule.Quotient.mk
          (⟨(a : AlgCarrier A) * (b : AlgCarrier A),
            ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C (K := K) he a.2 b.2⟩ :
            ZpdPeirce.C (K := K) e) := by
    change (Submodule.mkQ (RCsub A e))
      (TC (Submodule.Quotient.mk a ⊗ₜ[K] Submodule.Quotient.mk b)) = _
    rw [hTC_tmul]
    rfl
  have hassoc_tensor (a b c : ZpdPeirce.C (K := K) e) :
      ((Submodule.Quotient.mk
          (⟨(a : AlgCarrier A) * (b : AlgCarrier A),
            ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C (K := K) he a.2 b.2⟩ :
            ZpdPeirce.C (K := K) e) : U) ⊗ₜ[K]
        (Submodule.Quotient.mk c : V)) =
        ((Submodule.Quotient.mk a : U) ⊗ₜ[K]
          (Submodule.Quotient.mk
            (⟨(b : AlgCarrier A) * (c : AlgCarrier A),
              ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C (K := K) he b.2 c.2⟩ :
              ZpdPeirce.C (K := K) e) : V)) := by
    apply hTC_inj
    rw [hTC_tmul, hTC_tmul]
    apply Subtype.ext
    change ((a : AlgCarrier A) * (b : AlgCarrier A)) * (c : AlgCarrier A) =
      (a : AlgCarrier A) * ((b : AlgCarrier A) * (c : AlgCarrier A))
    rw [mul_assoc]
  have hrel_pure (b : ZpdPeirce.C (K := K) e) (u : U) (v : V) :
      α (u ⊗ₜ[K] Submodule.Quotient.mk b) ⊗ₜ[K] v =
        u ⊗ₜ[K] β (Submodule.Quotient.mk b ⊗ₜ[K] v) := by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (LCsub A e) u
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective (RCsub A e) v
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, hα_tmul, hβ_tmul]
    exact hassoc_tensor a b c
  let bU : Module.Basis (Fin 2) K U := Module.finBasisOfFinrankEq K U hUfin
  let bV : Module.Basis (Fin 2) K V := Module.finBasisOfFinrankEq K V hVfin
  let f : ZpdPeirce.C (K := K) e → U →ₗ[K] U :=
    fun b => α.comp ((TensorProduct.mk K U V).flip (Submodule.Quotient.mk b))
  let g : ZpdPeirce.C (K := K) e → V →ₗ[K] V :=
    fun b => β.comp (TensorProduct.mk K U V (Submodule.Quotient.mk b))
  have hfg : ∀ b (u : U) (v : V), f b u ⊗ₜ[K] v = u ⊗ₜ[K] g b v := by
    intro b u v
    change α (u ⊗ₜ[K] Submodule.Quotient.mk b) ⊗ₜ[K] v =
      u ⊗ₜ[K] β (Submodule.Quotient.mk b ⊗ₜ[K] v)
    exact hrel_pure b u v
  have h_exists_lam : ∀ b : ZpdPeirce.C (K := K) e,
      ∃ lam : K, f b = lam • LinearMap.id ∧ g b = lam • LinearMap.id := by
    intro b
    exact exists_scalar_of_tmul_eq_fin2 (K := K) bU bV (f b) (g b) (hfg b)
  let lam : ZpdPeirce.C (K := K) e → K :=
    fun b => Classical.choose (h_exists_lam b)
  have hlam_spec (b : ZpdPeirce.C (K := K) e) :
      f b = lam b • LinearMap.id ∧ g b = lam b • LinearMap.id :=
    Classical.choose_spec (h_exists_lam b)
  by_cases hzero : ∀ b : ZpdPeirce.C (K := K) e, lam b = 0
  · left
    have hα0 : α = 0 := by
      apply TensorProduct.ext'
      intro u v
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (LCsub A e) u
      obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective (RCsub A e) v
      have hf0 : f c = 0 := by rw [(hlam_spec c).1, hzero c, zero_smul]
      have hval : f c (Submodule.Quotient.mk a) = 0 := by rw [hf0]; rfl
      change α (Submodule.Quotient.mk a ⊗ₜ[K] Submodule.Quotient.mk c) = 0
      simpa [f] using hval
    intro a ha b hb c hc
    have hαq : α (Submodule.Quotient.mk (⟨a, ha⟩ : ZpdPeirce.C (K := K) e) ⊗ₜ[K]
        Submodule.Quotient.mk (⟨b, hb⟩ : ZpdPeirce.C (K := K) e)) = 0 := by
      rw [hα0]; rfl
    rw [hα_tmul] at hαq
    have hmem : (⟨(a : AlgCarrier A) * (b : AlgCarrier A),
        ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C (K := K) he ha hb⟩ :
          ZpdPeirce.C (K := K) e) ∈ LCsub A e := by
      rw [Submodule.Quotient.mk_eq_zero] at hαq
      exact hαq
    have hLCmem : (a : AlgCarrier A) * (b : AlgCarrier A) ∈
        ZpdPeirce.LC (K := K) e :=
      (ZpdGenNonnil.mem_LCsub (K := K) A e).mp hmem
    rw [ZpdPeirce.LC] at hLCmem
    exact (Submodule.mem_inf.mp hLCmem).2 c hc
  · right
    have hbex : ∃ b : ZpdPeirce.C (K := K) e, lam b ≠ 0 := by
      by_contra h
      apply hzero
      intro b
      by_contra hb
      exact h ⟨b, hb⟩
    obtain ⟨b0, hb0ne⟩ := hbex
    have hα_lam (a : ZpdPeirce.C (K := K) e) :
        (Submodule.Quotient.mk
            (⟨(a : AlgCarrier A) * (b0 : AlgCarrier A),
              ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C (K := K) he a.2 b0.2⟩ :
              ZpdPeirce.C (K := K) e) : U) =
          lam b0 • (Submodule.Quotient.mk a : U) := by
      have hf := (hlam_spec b0).1
      have h := congrArg (fun L : U →ₗ[K] U => L (Submodule.Quotient.mk a)) hf
      have h1 : f b0 (Submodule.Quotient.mk a : U) =
          (Submodule.Quotient.mk
            (⟨(a : AlgCarrier A) * (b0 : AlgCarrier A),
              ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C (K := K) he a.2 b0.2⟩ :
              ZpdPeirce.C (K := K) e) : U) := by
        change α (Submodule.Quotient.mk a ⊗ₜ[K]
          Submodule.Quotient.mk b0) = _
        exact hα_tmul a b0
      have h2 : (lam b0 • (LinearMap.id : U →ₗ[K] U)) (Submodule.Quotient.mk a : U) =
          lam b0 • (Submodule.Quotient.mk a : U) := by rfl
      rw [h1, h2] at h
      exact h
    have hle : C2 ≤ ZpdPeirce.mulSpan (K := K) C2 C := by
      change ZpdPeirce.C2 (K := K) e ≤
        ZpdPeirce.mulSpan (K := K) (ZpdPeirce.C2 (K := K) e)
          (ZpdPeirce.C (K := K) e)
      rw [ZpdPeirce.C2, ZpdPeirce.mulSpan]
      apply Submodule.span_le.mpr
      rintro z ⟨a, ha, c, hc, rfl⟩
      let ac : ZpdPeirce.C (K := K) e := ⟨a, ha⟩
      let cc : ZpdPeirce.C (K := K) e := ⟨c, hc⟩
      let prodC : ZpdPeirce.C (K := K) e :=
        ⟨(a : AlgCarrier A) * (b0 : AlgCarrier A),
          ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C (K := K) he ha b0.2⟩
      have hαeq := hα_lam ac
      have hwmem : prodC - lam b0 • ac ∈ LCsub A e := by
        have hq : Submodule.mkQ (LCsub A e) (prodC - lam b0 • ac) = 0 := by
          rw [map_sub, map_smul]
          change (Submodule.Quotient.mk prodC : U) -
            lam b0 • (Submodule.Quotient.mk ac : U) = 0
          rw [hαeq, sub_self]
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
        exact hq
      have hwLC : ((prodC - lam b0 • ac : ZpdPeirce.C (K := K) e) : AlgCarrier A) ∈
          ZpdPeirce.LC (K := K) e :=
        (ZpdGenNonnil.mem_LCsub (K := K) A e).mp hwmem
      have hwkill : ∀ u ∈ ZpdPeirce.C (K := K) e,
          ((prodC - lam b0 • ac : ZpdPeirce.C (K := K) e) : AlgCarrier A) * u = 0 := by
        rw [ZpdPeirce.LC] at hwLC
        exact (Submodule.mem_inf.mp hwLC).2
      have hkill := hwkill c hc
      have hdiff : ((prodC - lam b0 • ac : ZpdPeirce.C (K := K) e) :
          AlgCarrier A) = a * b0 - lam b0 • a := by
        simp [prodC, ac]
      rw [hdiff] at hkill
      have hkill' : (a * b0) * c - lam b0 • (a * c) = 0 := by
        rw [sub_mul, smul_mul_assoc] at hkill
        exact hkill
      have h_eq : a * c = (lam b0)⁻¹ • ((a * b0) * c) := by
        have hlin : lam b0 • (a * c) = (a * b0) * c :=
          (sub_eq_zero.mp hkill').symm
        calc a * c = (lam b0)⁻¹ • (lam b0 • (a * c)) := by
              rw [smul_smul, inv_mul_cancel₀ hb0ne, one_smul]
          _ = (lam b0)⁻¹ • ((a * b0) * c) := by rw [hlin]
      have hbprod : (a * b0) * c ∈ ZpdPeirce.mulSpan (K := K) C2 C := by
        have hmemC2 : a * b0 ∈ ZpdPeirce.C2 (K := K) e := by
          have := ZpdPeirce.mul_mem_mulSpan (K := K) ha b0.2
          simpa [ZpdPeirce.C2] using this
        exact ZpdPeirce.mul_mem_mulSpan (K := K) hmemC2 hc
      rw [h_eq]
      exact Submodule.smul_mem _ _ hbprod
    have hle2 : ZpdPeirce.mulSpan (K := K) C2 C ≤ ZpdPeirce.C2 (K := K) e := by
      have hmul_span : ∀ w ∈ ZpdPeirce.mulSpan (K := K)
            (ZpdPeirce.C (K := K) e) (ZpdPeirce.C (K := K) e),
          ∀ c ∈ ZpdPeirce.C (K := K) e,
            w * c ∈ ZpdPeirce.mulSpan (K := K)
              (ZpdPeirce.C (K := K) e) (ZpdPeirce.C (K := K) e) := by
        intro w hw
        refine Submodule.span_induction (p := fun w _ => ∀ c ∈
          ZpdPeirce.C (K := K) e, w * c ∈ ZpdPeirce.mulSpan (K := K)
            (ZpdPeirce.C (K := K) e) (ZpdPeirce.C (K := K) e)) ?_ ?_ ?_ ?_ hw
        · rintro w ⟨a, ha, b, hb, rfl⟩ c hc
          rw [mul_assoc]
          exact ZpdPeirce.mul_mem_mulSpan (K := K) ha
            (ZpdPeirce.mul_mem_C_of_mem_C_of_mem_C (K := K) he hb hc)
        · intro c hc
          rw [zero_mul]
          exact Submodule.zero_mem _
        · intro x y hx hy ihx ihy c hc
          rw [add_mul]
          exact Submodule.add_mem _ (ihx c hc) (ihy c hc)
        · intro a x hx ih c hc
          rw [smul_mul_assoc]
          exact Submodule.smul_mem _ a (ih c hc)
      change ZpdPeirce.mulSpan (K := K)
        (ZpdPeirce.mulSpan (K := K) (ZpdPeirce.C (K := K) e)
          (ZpdPeirce.C (K := K) e)) (ZpdPeirce.C (K := K) e) ≤
        ZpdPeirce.mulSpan (K := K) (ZpdPeirce.C (K := K) e)
          (ZpdPeirce.C (K := K) e)
      apply Submodule.span_le.mpr
      rintro z ⟨w, hw, c, hc, rfl⟩
      exact hmul_span w hw c hc
    exact le_antisymm hle2 hle

end ZpdGenNonnilR6
