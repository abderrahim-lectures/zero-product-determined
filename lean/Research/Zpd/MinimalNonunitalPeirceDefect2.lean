import Research.Zpd.MinimalNonunitalItem10
import Research.Zpd.MinimalNonunitalF

/-!
# Second half of `lem:peirce-defect`

This module proves the second half of Lemma `lem:peirce-defect` of
`zpd-minimal-nonunital.tex`: if an `R_2`-form `B` which is supported on the
exceptional Peirce pair `Y × X = A21 × A12` factors through the multiplication
map `τ : Y ⊗ X → A`, then the induced functional `ψ` on `I = range τ`
vanishes on `CI + IC`, and non-factorization of `B` gives an element
`t ∈ I ∩ C²` with `ψ(t) ≠ 0`.

The module also defines `cornerSquare e` as the span of products of two
elements of the corner `C = A22 e`, which is the `C²` occurring in the proof
of `lem:no-idempotent`.
-/

open scoped TensorProduct
open LinearMap BigOperators
open Research.Zpd ZpdPapers
open Zpd.PaperMinimalNonunital.Peirce
open Zpd.PaperMinimalNonunital.R2Form
open Zpd.PaperMinimalNonunital.Item10

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Zpd.PaperMinimalNonunital.Item10

section CornerSquare

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The square `C²` of the corner `C = A22 e`, as a submodule of `A`. -/
noncomputable def cornerSquare (e : A) : Submodule K A :=
  Submodule.span K {t : A | ∃ c d : A,
    c ∈ A22 (K := K) e ∧ d ∈ A22 (K := K) e ∧ c * d = t}

lemma mul_mem_cornerSquare {e c d : A}
    (hc : c ∈ A22 (K := K) e) (hd : d ∈ A22 (K := K) e) :
    c * d ∈ cornerSquare (K := K) e :=
  Submodule.subset_span ⟨c, d, hc, hd, rfl⟩

end CornerSquare

section PeirceDefectPartTwo

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- For a form `B` supported on `Y × X = A21 × A12`, the associated functional
`B(x,y)` depends only on the `(2,1)`-component of `x` and the `(1,2)`-component
of `y`. -/
lemma form_eq_P21_P12 {e : A} (he : IsIdem e)
    {B : A →ₗ[K] A →ₗ[K] K}
    (hBzero : ∀ x y : A,
      ¬ (x ∈ A21 (K := K) e ∧ y ∈ A12 (K := K) e) → B x y = 0)
    (x y : A) :
    B x y = B (P21 (K := K) e x) (P12 (K := K) e y) := by
  have hnotY_of_A11 : ∀ z : A, z ∈ A11 (K := K) e → z ∉ A21 (K := K) e ∨ z = 0 := by
    intro z hz
    by_cases h : z ∈ A21 (K := K) e
    · right
      rw [mem_A11] at hz; rw [mem_A21] at h
      rw [← hz.1, h.1]
    · exact Or.inl h
  have hnotY_of_A12 : ∀ z : A, z ∈ A12 (K := K) e → z ∉ A21 (K := K) e ∨ z = 0 := by
    intro z hz
    by_cases h : z ∈ A21 (K := K) e
    · right
      rw [mem_A12] at hz; rw [mem_A21] at h
      rw [← hz.1, h.1]
    · exact Or.inl h
  have hnotY_of_A22 : ∀ z : A, z ∈ A22 (K := K) e → z ∉ A21 (K := K) e ∨ z = 0 := by
    intro z hz
    by_cases h : z ∈ A21 (K := K) e
    · right
      rw [mem_A22] at hz; rw [mem_A21] at h
      rw [← hz.2, h.2]
    · exact Or.inl h
  have hnotX_of_A11 : ∀ z : A, z ∈ A11 (K := K) e → z ∉ A12 (K := K) e ∨ z = 0 := by
    intro z hz
    by_cases h : z ∈ A12 (K := K) e
    · right
      rw [mem_A11] at hz; rw [mem_A12] at h
      rw [← hz.2, h.2]
    · exact Or.inl h
  have hnotX_of_A21 : ∀ z : A, z ∈ A21 (K := K) e → z ∉ A12 (K := K) e ∨ z = 0 := by
    intro z hz
    by_cases h : z ∈ A12 (K := K) e
    · right
      rw [mem_A21] at hz; rw [mem_A12] at h
      rw [← hz.1, h.1]
    · exact Or.inl h
  have hnotX_of_A22 : ∀ z : A, z ∈ A22 (K := K) e → z ∉ A12 (K := K) e ∨ z = 0 := by
    intro z hz
    by_cases h : z ∈ A12 (K := K) e
    · right
      rw [mem_A22] at hz; rw [mem_A12] at h
      rw [← hz.1, h.1]
    · exact Or.inl h
  have hleft : ∀ z w : A, z ∈ A11 (K := K) e → B z w = 0 := by
    intro z w hz
    rcases hnotY_of_A11 z hz with hn | rfl
    · exact hBzero z w (fun h => hn h.1)
    · rw [map_zero]; rfl
  have hleft12 : ∀ z w : A, z ∈ A12 (K := K) e → B z w = 0 := by
    intro z w hz
    rcases hnotY_of_A12 z hz with hn | rfl
    · exact hBzero z w (fun h => hn h.1)
    · rw [map_zero]; rfl
  have hleft22 : ∀ z w : A, z ∈ A22 (K := K) e → B z w = 0 := by
    intro z w hz
    rcases hnotY_of_A22 z hz with hn | rfl
    · exact hBzero z w (fun h => hn h.1)
    · rw [map_zero]; rfl
  have hright11 : ∀ z w : A, w ∈ A11 (K := K) e → B z w = 0 := by
    intro z w hw
    rcases hnotX_of_A11 w hw with hn | rfl
    · exact hBzero z w (fun h => hn h.2)
    · rw [map_zero]
  have hright21 : ∀ z w : A, w ∈ A21 (K := K) e → B z w = 0 := by
    intro z w hw
    rcases hnotX_of_A21 w hw with hn | rfl
    · exact hBzero z w (fun h => hn h.2)
    · rw [map_zero]
  have hright22 : ∀ z w : A, w ∈ A22 (K := K) e → B z w = 0 := by
    intro z w hw
    rcases hnotX_of_A22 w hw with hn | rfl
    · exact hBzero z w (fun h => hn h.2)
    · rw [map_zero]
  have hx11 : P11 (K := K) e x ∈ A11 (K := K) e := P11_mem_A11 (K := K) he
  have hx12 : P12 (K := K) e x ∈ A12 (K := K) e := P12_mem_A12 (K := K) he
  have hx21 : P21 (K := K) e x ∈ A21 (K := K) e := P21_mem_A21 (K := K) he
  have hx22 : P22 (K := K) e x ∈ A22 (K := K) e := P22_mem_A22 (K := K) he
  have hy11 : P11 (K := K) e y ∈ A11 (K := K) e := P11_mem_A11 (K := K) he
  have hy12 : P12 (K := K) e y ∈ A12 (K := K) e := P12_mem_A12 (K := K) he
  have hy21 : P21 (K := K) e y ∈ A21 (K := K) e := P21_mem_A21 (K := K) he
  have hy22 : P22 (K := K) e y ∈ A22 (K := K) e := P22_mem_A22 (K := K) he
  have hxdec : x = P11 (K := K) e x + P12 (K := K) e x +
      P21 (K := K) e x + P22 (K := K) e x :=
    (P11_add_P12_add_P21_add_P22 (K := K) e x).symm
  have hydec : y = P11 (K := K) e y + P12 (K := K) e y +
      P21 (K := K) e y + P22 (K := K) e y :=
    (P11_add_P12_add_P21_add_P22 (K := K) e y).symm
  set a : A := P11 (K := K) e x
  set b : A := P12 (K := K) e x
  set c : A := P21 (K := K) e x
  set d : A := P22 (K := K) e x
  set e1 : A := P11 (K := K) e y
  set f1 : A := P12 (K := K) e y
  set g1 : A := P21 (K := K) e y
  set h1 : A := P22 (K := K) e y
  have ha : a ∈ A11 (K := K) e := by simpa only [a] using P11_mem_A11 (K := K) he (x := x)
  have hb : b ∈ A12 (K := K) e := by simpa only [b] using P12_mem_A12 (K := K) he (x := x)
  have hc : c ∈ A21 (K := K) e := by simpa only [c] using P21_mem_A21 (K := K) he (x := x)
  have hd : d ∈ A22 (K := K) e := by simpa only [d] using P22_mem_A22 (K := K) he (x := x)
  have he1 : e1 ∈ A11 (K := K) e := by simpa only [e1] using P11_mem_A11 (K := K) he (x := y)
  have hf1 : f1 ∈ A12 (K := K) e := by simpa only [f1] using P12_mem_A12 (K := K) he (x := y)
  have hg1 : g1 ∈ A21 (K := K) e := by simpa only [g1] using P21_mem_A21 (K := K) he (x := y)
  have hh1 : h1 ∈ A22 (K := K) e := by simpa only [h1] using P22_mem_A22 (K := K) he (x := y)
  have hxdec' : x = a + b + c + d := by simpa only [a, b, c, d] using hxdec
  have hydec' : y = e1 + f1 + g1 + h1 := by simpa only [e1, f1, g1, h1] using hydec
  have hstep1 : B x y = B c y := by
    calc
      B x y = B (a + b + c + d) y := by rw [hxdec']
      _ = B a y + B b y + B c y + B d y := by
        simp only [map_add, LinearMap.add_apply]
      _ = B c y := by
        rw [hleft a y ha, hleft12 b y hb, hleft22 d y hd]
        abel
  have hstep2 : B c y = B c f1 := by
    calc
      B c y = B c (e1 + f1 + g1 + h1) := by rw [hydec']
      _ = B c e1 + B c f1 + B c g1 + B c h1 := by
        simp only [map_add]
      _ = B c f1 := by
        rw [hright11 c e1 he1, hright21 c g1 hg1, hright22 c h1 hh1]
        abel
  have hcf : B c f1 = B (P21 (K := K) e x) (P12 (K := K) e y) := by
    simp only [c, f1]
  exact hstep1.trans (hstep2.trans hcf)


/-- The `(2,2)`-component of a product depends only on the `(2,1)`- and
`(1,2)`-components and on the `(2,2)`-components of the factors. -/
lemma P22_mul_eq {e : A} (he : IsIdem e) (x y : A) :
    P22 (K := K) e (x * y) =
      P21 (K := K) e x * P12 (K := K) e y +
        P22 (K := K) e x * P22 (K := K) e y := by
  simp only [P12_apply, P21_apply, P22_apply]
  simp only [mul_assoc]
  noncomm_ring
  simp only [idem_mul_mul he, mul_mul_idem he]
  abel

lemma peirceTau_tmul (e : A) (y : A21 (K := K) e) (x : A12 (K := K) e) :
    peirceTau (K := K) e (y ⊗ₜ[K] x) = (y : A) * (x : A) := by
  simp only [peirceTau, LinearMap.comp_apply, peirceIncl, TensorProduct.map_tmul,
    mulMap_tmul, Submodule.coe_subtype]

lemma peirceBeta_tmul (B : A →ₗ[K] A →ₗ[K] K) (e : A)
    (y : A21 (K := K) e) (x : A12 (K := K) e) :
    peirceBeta (K := K) B e (y ⊗ₜ[K] x) = B (y : A) (x : A) := by
  simp only [peirceBeta, Blin, LinearMap.comp_apply, peirceIncl,
    TensorProduct.map_tmul, Submodule.coe_subtype, TensorProduct.lift.tmul]

/-- Left multiplication by an element of `C = A22 e` as an endomorphism of
`Y = A21 e`. -/
noncomputable def cornerMulLeftY (e c : A) (hc : c ∈ A22 (K := K) e) :
    A21 (K := K) e →ₗ[K] A21 (K := K) e :=
  ((LinearMap.mulLeft K c).comp (A21 (K := K) e).subtype).codRestrict
    (A21 (K := K) e) (fun y => A22_mul_A21 (K := K) hc y.2)

@[simp] lemma cornerMulLeftY_apply (e c : A) (hc : c ∈ A22 (K := K) e)
    (y : A21 (K := K) e) :
    (cornerMulLeftY (K := K) e c hc y : A) = c * (y : A) := rfl

/-- Right multiplication by an element of `C = A22 e` as an endomorphism of
`X = A12 e`. -/
noncomputable def cornerMulRightX (e c : A) (hc : c ∈ A22 (K := K) e) :
    A12 (K := K) e →ₗ[K] A12 (K := K) e :=
  ((LinearMap.mulRight K c).comp (A12 (K := K) e).subtype).codRestrict
    (A12 (K := K) e) (fun x => A12_mul_A22 (K := K) x.2 hc)

@[simp] lemma cornerMulRightX_apply (e c : A) (hc : c ∈ A22 (K := K) e)
    (x : A12 (K := K) e) :
    (cornerMulRightX (K := K) e c hc x : A) = (x : A) * c := rfl

/-- Second half of `lem:peirce-defect`.  If `B` is an `R_2`-form supported on
`Y × X = A21 × A12` and its restriction to `Y × X` factors through
`τ : Y ⊗ X → A`, then the induced functional `ψ` on `I = range τ` satisfies
`ψ(y x) = B y x`, `ψ(CI) = ψ(IC) = 0`, and non-factorization of `B` yields
`t ∈ I ∩ C²` with `ψ(t) ≠ 0`. -/
theorem lem_peirce_defect_part2 {e : A} (he : IsIdem e)
    {B : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B)
    (hBzero : ∀ x y : A,
      ¬ (x ∈ A21 (K := K) e ∧ y ∈ A12 (K := K) e) → B x y = 0)
    (hfac : LinearMap.ker (peirceTau (K := K) e) ≤
      LinearMap.ker (peirceBeta (K := K) B e))
    (hnonfac : ¬ IsFactorized B) :
    ∃ ψ : (LinearMap.range (peirceTau (K := K) e)) →ₗ[K] K,
      (∀ (y : A21 (K := K) e) (x : A12 (K := K) e)
          (h : (y : A) * (x : A) ∈ LinearMap.range (peirceTau (K := K) e)),
        ψ ⟨(y : A) * (x : A), h⟩ = B (y : A) (x : A)) ∧
      (∀ c : A, c ∈ A22 (K := K) e →
        ∀ i : A, i ∈ LinearMap.range (peirceTau (K := K) e) →
        ∀ (h : c * i ∈ LinearMap.range (peirceTau (K := K) e)),
          ψ ⟨c * i, h⟩ = 0) ∧
      (∀ c : A, c ∈ A22 (K := K) e →
        ∀ i : A, i ∈ LinearMap.range (peirceTau (K := K) e) →
        ∀ (h : i * c ∈ LinearMap.range (peirceTau (K := K) e)),
          ψ ⟨i * c, h⟩ = 0) ∧
      (∃ t : A,
        (∃ ht : t ∈ LinearMap.range (peirceTau (K := K) e),
          t ∈ cornerSquare (K := K) e ∧ ψ ⟨t, ht⟩ ≠ 0)) := by
  classical
  let Y := A21 (K := K) e
  let X := A12 (K := K) e
  let C : Submodule K A := A22 (K := K) e
  let τ : Y ⊗[K] X →ₗ[K] A := peirceTau (K := K) e
  let β : Y ⊗[K] X →ₗ[K] K := peirceBeta (K := K) B e
  let βBar : ((Y ⊗[K] X) ⧸ LinearMap.ker τ) →ₗ[K] K :=
    Submodule.liftQ (LinearMap.ker τ) β hfac
  let eτ : ((Y ⊗[K] X) ⧸ LinearMap.ker τ) ≃ₗ[K] LinearMap.range τ :=
    τ.quotKerEquivRange
  let ψ : LinearMap.range τ →ₗ[K] K :=
    βBar.comp (eτ.symm : LinearMap.range τ →ₗ[K]
      ((Y ⊗[K] X) ⧸ LinearMap.ker τ))
  have hψ_tau : ∀ z : Y ⊗[K] X,
      ψ ⟨τ z, ⟨z, rfl⟩⟩ = β z := by
    intro z
    have hsymm : eτ.symm ⟨τ z, ⟨z, rfl⟩⟩ =
        Submodule.Quotient.mk (p := LinearMap.ker τ) z := by
      apply eτ.injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [LinearMap.quotKerEquivRange_apply_mk]
    change βBar (eτ.symm ⟨τ z, ⟨z, rfl⟩⟩) = β z
    rw [hsymm]
    change (Submodule.liftQ (LinearMap.ker τ) β hfac) (Submodule.Quotient.mk z) = β z
    rw [Submodule.liftQ_apply]
  have hψ_yx : ∀ (y : Y) (x : X)
      (h : (y : A) * (x : A) ∈ LinearMap.range τ),
      ψ ⟨(y : A) * (x : A), h⟩ = B (y : A) (x : A) := by
    intro y x h
    have hz := hψ_tau (y ⊗ₜ[K] x)
    have hτz : τ (y ⊗ₜ[K] x) = (y : A) * (x : A) := peirceTau_tmul (K := K) e y x
    have hsub : (⟨τ (y ⊗ₜ[K] x), ⟨y ⊗ₜ[K] x, rfl⟩⟩ : LinearMap.range τ) =
        ⟨(y : A) * (x : A), h⟩ := Subtype.ext hτz
    rw [hsub] at hz
    have hβz : β (y ⊗ₜ[K] x) = B (y : A) (x : A) := peirceBeta_tmul (K := K) B e y x
    rw [hβz] at hz
    exact hz
  -- Vanishing of `ψ` on `C I` and `I C`
  have hCzero : ∀ c d : A, c ∈ A22 (K := K) e → d ∈ A22 (K := K) e →
      B c d = 0 := by
    intro c d hc hd
    by_cases hc21 : c ∈ A21 (K := K) e
    · have hc0 : c = 0 := by
        rw [mem_A22] at hc
        rw [mem_A21] at hc21
        rw [← hc.2, hc21.2]
      rw [hc0, map_zero]
      rfl
    · exact hBzero c d (fun h => hc21 h.1)
  have hpart1 := lem_peirce_defect_part1 (K := K) (e := e) he hB hCzero
  have hCI : ∀ c : A, c ∈ A22 (K := K) e →
      ∀ i : A, i ∈ LinearMap.range τ →
      ∀ (h : c * i ∈ LinearMap.range τ), ψ ⟨c * i, h⟩ = 0 := by
    intro c hc i hi h
    rcases hi with ⟨z, rfl⟩
    let lY : Y →ₗ[K] Y := cornerMulLeftY (K := K) e c hc
    let lYX : Y ⊗[K] X →ₗ[K] Y ⊗[K] X :=
      TensorProduct.map lY (LinearMap.id : X →ₗ[K] X)
    have hcomp : τ.comp lYX = (LinearMap.mulLeft K c).comp τ := by
      apply TensorProduct.ext'
      intro y x
      simp only [LinearMap.comp_apply, lYX, TensorProduct.map_tmul, LinearMap.id_apply,
        lY, cornerMulLeftY_apply, LinearMap.mulLeft_apply]
      rw [peirceTau_tmul, peirceTau_tmul]
      rw [cornerMulLeftY_apply, mul_assoc]
    have hτl : ∀ w : Y ⊗[K] X, τ (lYX w) = c * τ w := by
      intro w
      have := congrArg (fun f : Y ⊗[K] X →ₗ[K] A => f w) hcomp
      simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply] using this
    have hβzero : β.comp lYX = 0 := by
      apply TensorProduct.ext'
      intro y x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, lYX, TensorProduct.map_tmul,
        LinearMap.id_apply, lY, cornerMulLeftY_apply, β, peirceBeta_tmul]
      exact hpart1.1 c y x hc y.2 x.2
    have hβl : β (lYX z) = 0 := by
      have h0 := congrArg (fun f : Y ⊗[K] X →ₗ[K] K => f z) hβzero
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h0
    have hsub : (⟨c * τ z, h⟩ : LinearMap.range τ) =
        ⟨τ (lYX z), ⟨lYX z, rfl⟩⟩ := by
      apply Subtype.ext
      exact (hτl z).symm
    rw [hsub, hψ_tau, hβl]
  have hIC : ∀ c : A, c ∈ A22 (K := K) e →
      ∀ i : A, i ∈ LinearMap.range τ →
      ∀ (h : i * c ∈ LinearMap.range τ), ψ ⟨i * c, h⟩ = 0 := by
    intro c hc i hi h
    rcases hi with ⟨z, rfl⟩
    let rX : X →ₗ[K] X := cornerMulRightX (K := K) e c hc
    let rYX : Y ⊗[K] X →ₗ[K] Y ⊗[K] X :=
      TensorProduct.map (LinearMap.id : Y →ₗ[K] Y) rX
    have hcomp : τ.comp rYX = (LinearMap.mulRight K c).comp τ := by
      apply TensorProduct.ext'
      intro y x
      simp only [LinearMap.comp_apply, rYX, TensorProduct.map_tmul, LinearMap.id_apply,
        rX, cornerMulRightX_apply, LinearMap.mulRight_apply]
      rw [peirceTau_tmul, peirceTau_tmul]
      rw [cornerMulRightX_apply, mul_assoc]
    have hτr : ∀ w : Y ⊗[K] X, τ (rYX w) = τ w * c := by
      intro w
      have := congrArg (fun f : Y ⊗[K] X →ₗ[K] A => f w) hcomp
      simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply] using this
    have hβzero : β.comp rYX = 0 := by
      apply TensorProduct.ext'
      intro y x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, rYX, TensorProduct.map_tmul,
        LinearMap.id_apply, rX, cornerMulRightX_apply, β, peirceBeta_tmul]
      exact hpart1.2.1 c y x hc y.2 x.2
    have hβr : β (rYX z) = 0 := by
      have h0 := congrArg (fun f : Y ⊗[K] X →ₗ[K] K => f z) hβzero
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h0
    have hsub : (⟨τ z * c, h⟩ : LinearMap.range τ) =
        ⟨τ (rYX z), ⟨rYX z, rfl⟩⟩ := by
      apply Subtype.ext
      exact (hτr z).symm
    rw [hsub, hψ_tau, hβr]
  -- Non-factorization gives t in I ∩ C^2
  have hnonfac_t : ∃ t : A,
      (∃ ht : t ∈ LinearMap.range τ,
        t ∈ cornerSquare (K := K) e ∧ ψ ⟨t, ht⟩ ≠ 0) := by
    by_contra hno
    have hψzero : ∀ (t : A) (ht : t ∈ LinearMap.range τ),
        t ∈ cornerSquare (K := K) e → ψ ⟨t, ht⟩ = 0 := by
      intro t ht htC
      by_contra hne
      exact hno ⟨t, ht, htC, hne⟩
    -- Assume ψ vanishes on I ∩ C^2 and derive that B is factorized.
    -- First, the projection identities for the `(2,2)`-component.
    let pY : A →ₗ[K] Y :=
      (P21 (K := K) e).codRestrict Y
        (fun x => P21_mem_A21 (K := K) he (x := x))
    let pX : A →ₗ[K] X :=
      (P12 (K := K) e).codRestrict X
        (fun x => P12_mem_A12 (K := K) he (x := x))
    let mapYX : A ⊗[K] A →ₗ[K] Y ⊗[K] X := TensorProduct.map pY pX
    let map22 : A ⊗[K] A →ₗ[K] A ⊗[K] A :=
      TensorProduct.map (P22 (K := K) e) (P22 (K := K) e)
    have hP22_mu : (P22 (K := K) e).comp (mulMap (K := K) (A := A)) =
        τ.comp mapYX + (mulMap (K := K) (A := A)).comp map22 := by
      apply TensorProduct.ext'
      intro x y
      simp only [LinearMap.comp_apply, LinearMap.add_apply, mapYX, map22, pY, pX,
        TensorProduct.map_tmul, LinearMap.codRestrict_apply, Submodule.coe_subtype,
        mulMap_tmul]
      rw [peirceTau_tmul]
      exact P22_mul_eq (K := K) he x y
    have hmul22_mem : ∀ z : A ⊗[K] A,
        mulMap (K := K) (A := A) (map22 z) ∈ cornerSquare (K := K) e := by
      intro z
      let q : A →ₗ[K] A ⧸ cornerSquare (K := K) e :=
        Submodule.mkQ (cornerSquare (K := K) e)
      have hqzero : q.comp ((mulMap (K := K) (A := A)).comp map22) = 0 := by
        apply TensorProduct.ext'
        intro x y
        simp only [LinearMap.comp_apply, map22, TensorProduct.map_tmul, mulMap_tmul,
          LinearMap.zero_apply, q]
        exact (Submodule.Quotient.mk_eq_zero (cornerSquare (K := K) e)).mpr
          (mul_mem_cornerSquare (K := K) (P22_mem_A22 (K := K) he (x := x))
            (P22_mem_A22 (K := K) he (x := y)))
      have h0 := congrArg (fun f : A ⊗[K] A →ₗ[K] A ⧸ cornerSquare (K := K) e => f z) hqzero
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, q] at h0
      exact (Submodule.Quotient.mk_eq_zero (cornerSquare (K := K) e)).mp h0
    have hbeta_mapYX : β.comp mapYX = Blin B := by
      apply TensorProduct.ext'
      intro x y
      simp only [LinearMap.comp_apply, mapYX, pY, pX, TensorProduct.map_tmul,
        LinearMap.codRestrict_apply, Submodule.coe_subtype, β, peirceBeta_tmul,
        Blin_tmul]
      exact (form_eq_P21_P12 (K := K) he hBzero x y).symm
    apply hnonfac
    rw [isFactorized_iff_vanishes_ker]
    intro z hz
    have hμz : mulMap (K := K) (A := A) z = 0 := LinearMap.mem_ker.mp hz
    have hP22zero : P22 (K := K) e (mulMap (K := K) (A := A) z) = 0 := by
      rw [hμz, map_zero]
    have hrel : τ (mapYX z) + mulMap (K := K) (A := A) (map22 z) = 0 := by
      have h := congrArg (fun f : A ⊗[K] A →ₗ[K] A => f z) hP22_mu
      simp only [LinearMap.comp_apply, LinearMap.add_apply] at h
      rw [← h, hP22zero]
    have hmemC2 : τ (mapYX z) ∈ cornerSquare (K := K) e := by
      have hv : mulMap (K := K) (A := A) (map22 z) ∈ cornerSquare (K := K) e :=
        hmul22_mem z
      have hneg : τ (mapYX z) = - mulMap (K := K) (A := A) (map22 z) :=
        eq_neg_of_add_eq_zero_left hrel
      rw [hneg]
      exact Submodule.neg_mem _ hv
    have hmemI : τ (mapYX z) ∈ LinearMap.range τ := ⟨mapYX z, rfl⟩
    have hψ0 : ψ ⟨τ (mapYX z), hmemI⟩ = 0 := hψzero _ hmemI hmemC2
    have hψβ : ψ ⟨τ (mapYX z), hmemI⟩ = β (mapYX z) := hψ_tau (mapYX z)
    have hβB : β (mapYX z) = Blin B z := by
      have h := congrArg (fun f : A ⊗[K] A →ₗ[K] K => f z) hbeta_mapYX
      simpa only [LinearMap.comp_apply] using h
    rw [← hβB, ← hψβ]
    exact hψ0
  exact ⟨ψ, hψ_yx, hCI, hIC, hnonfac_t⟩

end PeirceDefectPartTwo

end Zpd.PaperMinimalNonunital.Item10
