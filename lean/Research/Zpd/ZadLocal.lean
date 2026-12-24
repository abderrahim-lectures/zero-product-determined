import Research.Zpd.ZadClosure

open Research.Zpd

/-!
# Local algebras and zero action determined modules

This module formalizes `thm:local-modules` of `papers/zpd-zad-modules.tex`:
for a finite-dimensional local unital `K`-algebra `A` with radical `J` and
division quotient `D = A ⧸ J`:

* if `dim_K D > 1`, no nonzero finite-dimensional `A`-module is zero action
  determined;
* the simple module `D` has defect `d(d-1)`;
* if `dim_K D = 1`, a module `V` is zero action determined iff `J V = 0`;
* if in addition `J ≠ 0`, the least dimension of a failing module is `2`.

The local hypotheses are packaged explicitly: `J` is a two-sided ideal,
`A ⧸ J` is a division ring, and every element outside `J` is a unit of `A`.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace Zpd
namespace Zad

section LocalAlgebraBasics

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- If `A ⧸ J` is nontrivial, then `A` is nontrivial. -/
lemma local_nontrivial (J : Ideal A) [J.IsTwoSided] [DivisionRing (A ⧸ J)] :
    Nontrivial A := by
  have hs : Function.Surjective (Ideal.Quotient.mk J : A → A ⧸ J) :=
    Ideal.Quotient.mk_surjective
  exact hs.nontrivial

/-- A proper ideal `J` with `A ⧸ J` a division ring is not the whole ring. -/
lemma local_radical_ne_top (J : Ideal A) [J.IsTwoSided] [DivisionRing (A ⧸ J)] :
    J ≠ ⊤ := by
  intro htop
  have hmem : (1 : A) ∈ J := htop ▸ Submodule.mem_top
  have hq : (Ideal.Quotient.mk J (1 : A) : A ⧸ J) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  have h1 : (1 : A ⧸ J) = 0 := by
    simpa only [map_one] using hq
  exact one_ne_zero h1

/-- If every element outside `J` is a unit, then `J` is a maximal left ideal. -/
lemma local_radical_isMaximal (J : Ideal A) [J.IsTwoSided] [DivisionRing (A ⧸ J)]
    (hunit : ∀ a : A, a ∉ J → IsUnit a) : J.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · intro h1J
    have hmem : (1 : A) ∈ J := h1J
    have hq : (Ideal.Quotient.mk J (1 : A) : A ⧸ J) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    have h1 : (1 : A ⧸ J) = 0 := by
      simpa only [map_one] using hq
    exact one_ne_zero h1
  · intro I x _ hxJ hxI
    have hux : IsUnit x := hunit x hxJ
    rcases hux with ⟨u, hu⟩
    have hxIu : (↑u : A) ∈ I := by
      rw [hu]
      exact hxI
    have hmem : (↑u⁻¹ : A) * (↑u : A) ∈ I := I.mul_mem_left (↑u⁻¹ : A) hxIu
    have h1 : (1 : A) ∈ I := by
      simpa using hmem
    exact h1

/-- The radical `J` equals Mathlib's Jacobson radical `Ring.jacobson A`. -/
lemma local_jacobson_eq (J : Ideal A) [J.IsTwoSided] [DivisionRing (A ⧸ J)]
    (hunit : ∀ a : A, a ∉ J → IsUnit a) : Ring.jacobson A = J := by
  have : Nontrivial A := local_nontrivial J
  have hJmax : J.IsMaximal := local_radical_isMaximal J hunit
  have hJcoat : IsCoatom (J : Submodule A A) := by
    rw [← Ideal.isMaximal_def]
    exact hJmax
  apply le_antisymm
  · change Module.jacobson A A ≤ J
    rw [Module.jacobson]
    exact sInf_le hJcoat
  · intro x hxJ
    change x ∈ Module.jacobson A A
    rw [Module.jacobson, Submodule.mem_sInf]
    intro M hMcoat
    change IsCoatom M at hMcoat
    by_contra hxM
    have hsup : (M ⊔ Ideal.span ({x} : Set A)) = ⊤ := by
      have hle : M ≤ M ⊔ Ideal.span ({x} : Set A) := le_sup_left
      have hxmem : x ∈ M ⊔ Ideal.span ({x} : Set A) :=
        Submodule.mem_sup_right (Ideal.mem_span_singleton_self x)
      rw [SetLike.isCoatom_iff] at hMcoat
      exact hMcoat.2 (M ⊔ Ideal.span ({x} : Set A)) x hle hxM hxmem
    have h1sup : (1 : A) ∈ M ⊔ Ideal.span ({x} : Set A) := by
      rw [hsup]
      exact Submodule.mem_top
    obtain ⟨m, hmM, s, hsSpan, hms⟩ := Submodule.mem_sup.mp h1sup
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hsSpan
    have hys : y * x = s := hy
    have hyxJ : y * x ∈ J := J.mul_mem_left y hxJ
    have hmJ : m ∉ J := by
      intro hmJ_proof
      have h1J : (1 : A) ∈ J := by
        have hone : (1 : A) = m + y * x := by
          rw [hys]
          exact hms.symm
        rw [hone]
        exact J.add_mem hmJ_proof hyxJ
      exact (local_radical_ne_top J) ((Ideal.eq_top_iff_one J).mpr h1J)
    have hmunit : IsUnit m := hunit m hmJ
    have hMtop : M = ⊤ := Ideal.eq_top_of_isUnit_mem M hmM hmunit
    exact hMcoat.1 hMtop

/-- The radical `J` of a finite-dimensional local algebra is nilpotent. -/
lemma local_radical_isNilpotent [FiniteDimensional K A] (J : Ideal A) [J.IsTwoSided]
    [DivisionRing (A ⧸ J)] (hunit : ∀ a : A, a ∉ J → IsUnit a) :
    IsNilpotent J := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have h := IsArtinianRing.isNilpotent_jacobson A
  rwa [local_jacobson_eq J hunit] at h

/-- A nonzero nilpotent ideal cannot satisfy `J ^ 2 = J`. -/
lemma local_radical_sq_ne [FiniteDimensional K A] (J : Ideal A) [J.IsTwoSided]
    [DivisionRing (A ⧸ J)] (hunit : ∀ a : A, a ∉ J → IsUnit a) (hJne : J ≠ ⊥) :
    J ^ 2 ≠ J := by
  intro hsq
  have hnil : IsNilpotent J := local_radical_isNilpotent (K := K) J hunit
  rcases hnil with ⟨n, hn⟩
  have hJne' : Nontrivial A := local_nontrivial J
  have hnpos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst hn0
    have htopbot : (⊤ : Ideal A) = ⊥ := by
      rw [← Ideal.one_eq_top, ← Submodule.pow_zero]
      exact hn
    have h1mem : (1 : A) ∈ (⊥ : Ideal A) := by
      rw [← htopbot]
      exact Submodule.mem_top
    have h1z : (1 : A) = 0 := by
      simpa only [Ideal.mem_bot] using h1mem
    exact one_ne_zero h1z
  have hpow_succ : ∀ k : ℕ, J ^ (k + 1) = J := by
    intro k
    induction k with
    | zero => exact Submodule.pow_one J
    | succ k ih =>
        calc J ^ (k + 1 + 1) = J ^ (k + 1) * J := by rw [Submodule.pow_succ]
          _ = J * J := by rw [ih]
          _ = J ^ 2 := by
              rw [show J ^ 2 = J * J from by rw [Submodule.pow_succ, Submodule.pow_one]]
          _ = J := hsq
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos) with ⟨m, hm⟩
  have hpow_n : J ^ n = J := by
    rw [hm]
    exact hpow_succ m
  rw [hpow_n] at hn
  exact hJne hn


/-- When `dim_K (A ⧸ J) = 1`, every element of `A` agrees with a scalar
multiple of `1` modulo `J`. -/
lemma local_exists_sub_algebraMap_mem [FiniteDimensional K A] (J : Ideal A) [J.IsTwoSided]
    [DivisionRing (A ⧸ J)] (hd : Module.finrank K (A ⧸ J) = 1) (a : A) :
    ∃ c : K, a - algebraMap K A c ∈ J := by
  let q : A →ₐ[K] A ⧸ J := Ideal.Quotient.mkₐ K J
  have h1D : (1 : A ⧸ J) ≠ 0 := one_ne_zero
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (1 : A ⧸ J) h1D).mp hd (q a)
  refine ⟨c, ?_⟩
  have hqzero : q (a - algebraMap K A c) = 0 := by
    rw [map_sub, q.commutes c]
    have hsm : algebraMap K (A ⧸ J) c = c • (1 : A ⧸ J) :=
      Algebra.algebraMap_eq_smul_one c
    rw [hsm]
    exact sub_eq_zero.mpr hc.symm
  exact (Ideal.Quotient.eq_zero_iff_mem).mp hqzero

end LocalAlgebraBasics

section LocalModuleLemmas

variable {K A V : Type*} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]

/-- If a unit of `A` annihilates a vector, then that vector is zero. -/
lemma eq_zero_of_isUnit_smul_eq_zero {a : A} (ha : IsUnit a) {v : V}
    (h : a • v = 0) : v = 0 := by
  rcases ha with ⟨u, hu⟩
  subst hu
  have h2 : ((↑u⁻¹ : A) • ((↑u : A) • v)) = (↑u⁻¹ : A) • (0 : V) := by rw [h]
  rw [← mul_smul, Units.inv_mul, one_smul, smul_zero] at h2
  exact h2


/-- If `J` acts nontrivially on an `A`-module `V`, then `V` is not zero action
determined. This is the local-algebra core of the paper's argument: a bilinear
form using a residue functional vanishing on `1` separates two presentations
of the same nonzero product. -/
lemma not_isZADModule_of_J_smul_ne_zero [FiniteDimensional K A] [FiniteDimensional K V]
    (J : Ideal A) [J.IsTwoSided] [DivisionRing (A ⧸ J)]
    (hunit : ∀ a : A, a ∉ J → IsUnit a)
    (h : ∃ j ∈ J, ∃ v : V, j • v ≠ 0) : ¬ IsZADModule K A V := by
  rcases h with ⟨j, hjJ, v, hv⟩
  let q : A →ₐ[K] A ⧸ J := Ideal.Quotient.mkₐ K J
  let qlin : A →ₗ[K] A ⧸ J := q.toLinearMap
  have hqone : (1 : A ⧸ J) ≠ 0 := one_ne_zero
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one K hqone
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one K hv
  let ℓq : A →ₗ[K] K := ℓ.comp qlin
  have hℓq_one : ℓq 1 = 1 := by
    change ℓ (q (1 : A)) = 1
    simpa only [map_one] using hℓ
  have hℓq_J : ∀ a ∈ J, ℓq a = 0 := by
    intro a ha
    have hqa : q a = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr ha
    change ℓ (q a) = 0
    rw [hqa, map_zero]
  let f : A →ₗ[K] V →ₗ[K] K :=
    LinearMap.mk₂ K (fun a w => ℓq a * ψ w)
      (by
        intro a b w
        rw [map_add, add_mul])
      (by
        intro c a w
        simp only [map_smul, smul_eq_mul]
        ring)
      (by
        intro a w z
        rw [map_add, mul_add])
      (by
        intro c a w
        simp only [map_smul, smul_eq_mul]
        ring)
  have hf_apply : ∀ a w, f a w = ℓq a * ψ w := by
    intro a w
    rfl
  have hfzero : ∀ a w, moduleAct K A V a w = 0 → f a w = 0 := by
    intro a w haw
    have hsmul : a • w = 0 := by
      simpa only [moduleAct_apply] using haw
    by_cases haJ : a ∈ J
    · rw [hf_apply, hℓq_J a haJ, zero_mul]
    · have haunit : IsUnit a := hunit a haJ
      have hwzero : w = 0 := eq_zero_of_isUnit_smul_eq_zero haunit hsmul
      rw [hf_apply, hwzero, map_zero, mul_zero]
  have hnot : ∀ Φ : V →ₗ[K] K, ¬ (∀ a w, f a w = Φ (moduleAct K A V a w)) := by
    intro Φ hΦ
    have hΦeq : Φ = ψ := by
      apply LinearMap.ext
      intro w
      have h1 := hΦ 1 w
      have hf1 : f 1 w = ψ w := by
        rw [hf_apply, hℓq_one, one_mul]
      have hact1 : moduleAct K A V 1 w = w := by
        simp only [moduleAct_apply, one_smul]
      rw [hf1, hact1] at h1
      exact h1.symm
    have h1 := hΦ j v
    have hfjv : f j v = 0 := by
      rw [hf_apply, hℓq_J j hjJ, zero_mul]
    have hactj : moduleAct K A V j v = j • v := rfl
    rw [hfjv, hactj, hΦeq, hψ] at h1
    exact one_ne_zero h1.symm
  intro hzad
  rcases hzad f hfzero with ⟨Φ, hΦ⟩
  exact hnot Φ hΦ

end LocalModuleLemmas


section OneDimensionalModules

variable {K A V : Type*} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]

/-- Every one-dimensional unital module over a unital algebra is zero action
determined. -/
lemma isZADModule_of_finrank_one [FiniteDimensional K V]
    (hV : Module.finrank K V = 1) : IsZADModule K A V := by
  classical
  intro f hf
  let β : Module.Basis (Fin (Module.finrank K V)) K V := Module.finBasis K V
  let b : Module.Basis (Fin 1) K V := β.reindex (finCongr hV)
  let b0 : V := b 0
  have hb0 : b0 ≠ 0 := by
    intro h
    exact (b.ne_zero 0) h
  let c0 : K := f 1 b0
  let Φ : V →ₗ[K] K := c0 • b.coord 0
  refine ⟨Φ, ?_⟩
  intro a v
  -- On a one-dimensional space every endomorphism is scalar multiplication.
  let lam : K := b.repr (moduleAct K A V a b0) 0
  have hact_b0 : moduleAct K A V a b0 = lam • b0 := by
    have h := b.sum_repr (moduleAct K A V a b0)
    simpa only [Fin.sum_univ_one, b0, lam] using h.symm
  have hspan : ∀ w : V, ∃ c : K, c • b0 = w :=
    (finrank_eq_one_iff_of_ne_zero' b0 hb0).mp hV
  have hact_all : ∀ w : V, moduleAct K A V a w = lam • w := by
    intro w
    obtain ⟨c, rfl⟩ := hspan w
    rw [map_smul, hact_b0, smul_smul, smul_smul]
    rw [mul_comm c lam]
  have hzero : moduleAct K A V (a - (lam • (1 : A))) v = 0 := by
    have hlin : moduleAct K A V (a - lam • (1 : A)) =
        moduleAct K A V a - lam • moduleAct K A V 1 := by
      ext w
      change (a - lam • (1 : A)) • w =
        a • w - (lam • moduleAct K A V (1 : A)) w
      simp only [moduleAct_apply, sub_smul, LinearMap.smul_apply]
      rw [smul_assoc, one_smul]
    have h1 : moduleAct K A V 1 = LinearMap.id := moduleAct_one K A V
    rw [hlin, h1]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hact_all v]
    simp only [sub_self]
  have hfzero := hf _ _ hzero
  have hlin2 : f (a - (lam • (1 : A))) v = f a v - lam * f 1 v := by
    have hmap : f (a - lam • (1 : A)) = f a - lam • f 1 := by
      ext w
      rw [map_sub, map_smul]
    rw [hmap]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hlin2] at hfzero
  have hfa : f a v = lam * f 1 v := sub_eq_zero.mp hfzero
  have hΦv : Φ v = f 1 v := by
    have hv' : v = (b.repr v 0) • b0 := by
      simpa only [Fin.sum_univ_one, b0] using (b.sum_repr v).symm
    rw [hv', map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    change (c0 • b.coord 0) b0 = c0
    rw [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
    have hrepr : b.repr b0 0 = 1 := by
      simp only [b0, Module.Basis.repr_self_apply, ↓reduceIte]
    rw [hrepr, mul_one]
  have hΦ : Φ (moduleAct K A V a v) = lam * (f 1 v) := by
    rw [hact_all v, map_smul, smul_eq_mul, hΦv]
  rw [hΦ, hfa]

end OneDimensionalModules

section LocalTheorem

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- A linear functional on a finite-dimensional division algebra `D` over `K`
that vanishes on `1` and is nonzero, when `dim_K D > 1`. -/
lemma exists_division_dual_vanishing_one {K D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [FiniteDimensional K D] (hd : 1 < Module.finrank K D) :
    ∃ ℓ : D →ₗ[K] K, ℓ 1 = 0 ∧ ∃ x : D, ℓ x ≠ 0 := by
  classical
  let p : Submodule K D := Submodule.span K {(1 : D)}
  have hp_fin : Module.finrank K p = 1 := finrank_span_singleton (one_ne_zero)
  have hp_ne_top : p ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank K D = 1 := by
      have htop' : Module.finrank K p = Module.finrank K D := by
        rw [htop, finrank_top]
      rw [← htop']
      exact hp_fin
    exact (Nat.ne_of_gt hd) h1
  have hex : ∃ x : D, x ∉ p := by
    by_contra h
    apply hp_ne_top
    rw [eq_top_iff]
    intro x _
    by_contra hx
    exact h ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hex
  obtain ⟨ℓ, hℓzero, hℓx⟩ :=
    LinearMap.exists_extend_of_notMem (p := p) (v := x) (f := 0) hx (1 : K)
  have hℓ1 : ℓ 1 = 0 := by
    have h := congrArg (fun g : p →ₗ[K] K => g ⟨(1 : D), Submodule.subset_span (Set.mem_singleton 1)⟩) hℓzero
    change ℓ (1 : D) = 0 at h
    exact h
  exact ⟨ℓ, hℓ1, ⟨x, by simpa only [hℓx] using one_ne_zero⟩⟩

/-- Specialized dual-functional lemma for a quotient `A ⧸ J` that is a
finite-dimensional division algebra. -/
lemma exists_quotient_dual_vanishing_one {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [FiniteDimensional K A] (J : Ideal A) [J.IsTwoSided]
    [DivisionRing (A ⧸ J)] (hd : 1 < Module.finrank K (A ⧸ J)) :
    ∃ ℓ : (A ⧸ J) →ₗ[K] K, ℓ 1 = 0 ∧ ∃ x : A ⧸ J, ℓ x ≠ 0 := by
  classical
  let D := A ⧸ J
  haveI : FiniteDimensional K D := Module.Finite.quotient K (J : Submodule A A)
  have hdD : 1 < Module.finrank K D := hd
  let p : Submodule K D := Submodule.span K {(1 : D)}
  have hp_fin : Module.finrank K p = 1 := finrank_span_singleton (one_ne_zero)
  have hp_ne_top : p ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank K D = 1 := by
      have htop' : Module.finrank K p = Module.finrank K D := by
        rw [htop, finrank_top]
      rw [← htop']
      exact hp_fin
    exact (Nat.ne_of_gt hdD) h1
  have hex : ∃ x : D, x ∉ p := by
    by_contra h
    apply hp_ne_top
    rw [eq_top_iff]
    intro x _
    by_contra hx
    exact h ⟨x, hx⟩
  obtain ⟨x, hx⟩ := hex
  obtain ⟨ℓ, hℓzero, hℓx⟩ :=
    LinearMap.exists_extend_of_notMem (p := p) (v := x) (f := 0) hx (1 : K)
  have hℓ1 : ℓ 1 = 0 := by
    have h := congrArg (fun g : p →ₗ[K] K =>
      g ⟨(1 : D), Submodule.subset_span (Set.mem_singleton 1)⟩) hℓzero
    change ℓ (1 : D) = 0 at h
    exact h
  exact ⟨ℓ, hℓ1, ⟨x, by simpa only [hℓx] using one_ne_zero⟩⟩

/-- Local classification, part (i): if the residue division algebra has
`K`-dimension `> 1`, no nonzero finite-dimensional module is zero action
determined. -/
theorem local_not_isZADModule_of_finrank_residue_gt_one {K A V : Type*}
    [Field K] [Ring A] [Algebra K A] [AddCommGroup V] [Module K V]
    [Module A V] [IsScalarTower K A V] [FiniteDimensional K A]
    [FiniteDimensional K V] (J : Ideal A) [J.IsTwoSided]
    [DivisionRing (A ⧸ J)] (hunit : ∀ a : A, a ∉ J → IsUnit a)
    (hd : 1 < Module.finrank K (A ⧸ J)) (hV : Nontrivial V) :
    ¬ IsZADModule K A V := by
  classical
  obtain ⟨ℓ, hℓ1, ⟨x, hℓx⟩⟩ :=
    exists_quotient_dual_vanishing_one (K := K) (A := A) J hd
  obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one K hv0
  let q : A →ₐ[K] A ⧸ J := Ideal.Quotient.mkₐ K J
  obtain ⟨a0, ha0⟩ := Ideal.Quotient.mk_surjective x
  let f : A →ₗ[K] V →ₗ[K] K :=
    LinearMap.mk₂ K (fun a w => ℓ (q a) * ψ w)
      (by intro a b w; simp only [map_add, add_mul])
      (by intro c a w; simp only [map_smul, smul_eq_mul]; ring)
      (by intro a w z; simp only [map_add, mul_add])
      (by intro c a w; simp only [map_smul, smul_eq_mul]; ring)
  have hf_apply : ∀ a w, f a w = ℓ (q a) * ψ w := fun _ _ => rfl
  have hfzero : ∀ a w, moduleAct K A V a w = 0 → f a w = 0 := by
    intro a w haw
    have hsmul : a • w = 0 := by simpa only [moduleAct_apply] using haw
    by_cases haJ : a ∈ J
    · have hqa : q a = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr haJ
      rw [hf_apply, hqa, map_zero, zero_mul]
    · have haunit : IsUnit a := hunit a haJ
      have hw0 : w = 0 := eq_zero_of_isUnit_smul_eq_zero haunit hsmul
      rw [hf_apply, hw0, map_zero, mul_zero]
  intro hzad
  rcases hzad f hfzero with ⟨Φ, hΦ⟩
  have hΦzero : Φ = 0 := by
    apply LinearMap.ext
    intro w
    have h := hΦ 1 w
    have hf1 : f 1 w = 0 := by
      rw [hf_apply]
      have hq1 : q 1 = (1 : A ⧸ J) := map_one q
      rw [hq1, hℓ1, zero_mul]
    have hact1 : moduleAct K A V 1 w = w := by
      simp only [moduleAct_apply, one_smul]
    rw [hf1, hact1] at h
    simpa only [LinearMap.zero_apply] using h.symm
  have hψ1 : ψ v0 = 1 := hψ
  have hfa0 : f a0 v0 = ℓ x := by
    rw [hf_apply, show q a0 = x from ha0, hψ1, mul_one]
  have hΦact : Φ (moduleAct K A V a0 v0) = 0 := by
    rw [hΦzero]
    rfl
  have h0 : f a0 v0 = 0 := by
    rw [hΦ a0 v0, hΦact]
  rw [hfa0] at h0
  exact hℓx h0

end LocalTheorem


section QuotientAction

variable {K D V : Type*} [Field K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [AddCommGroup V] [Module K V]

/-- A unital bilinear action of a one-dimensional division algebra on any
`K`-vector space is zero action determined. -/
lemma isZAD_of_division_finrank_one (act : D →ₗ[K] V →ₗ[K] V)
    (hone : act 1 = LinearMap.id) (hd : Module.finrank K D = 1) :
    IsZAD act := by
  intro f hf
  have hbij : Function.Bijective (algebraMap K D) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp hd
  refine ⟨f 1, ?_⟩
  intro d v
  obtain ⟨c, rfl⟩ := hbij.2 d
  have hc : algebraMap K D c = c • (1 : D) := Algebra.algebraMap_eq_smul_one c
  rw [hc]
  have hact : act (c • (1 : D)) v = c • v := by
    rw [map_smul, hone]
    rfl
  have hf' : f (c • (1 : D)) v = c • f 1 v := by
    rw [map_smul]
    rfl
  rw [hact, hf']
  rw [map_smul]

end QuotientAction

/-- Specialized form of `isZAD_of_division_finrank_one` for a quotient
algebra `A ⧸ J` of `K`-dimension `1`. -/
lemma isZAD_of_quotient_finrank_one {K A : Type*} [Field K] [Ring A]
    [Algebra K A] [FiniteDimensional K A] (J : Ideal A) [J.IsTwoSided]
    [DivisionRing (A ⧸ J)] {V : Type*} [AddCommGroup V] [Module K V]
    (act : (A ⧸ J) →ₗ[K] V →ₗ[K] V) (hone : act 1 = LinearMap.id)
    (hd : Module.finrank K (A ⧸ J) = 1) : IsZAD act := by
  intro f hf
  let D := A ⧸ J
  haveI : FiniteDimensional K D := Module.Finite.quotient K (J : Submodule A A)
  have hdD : Module.finrank K D = 1 := hd
  have hbij : Function.Bijective (algebraMap K D) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp hdD
  refine ⟨f 1, ?_⟩
  intro d v
  obtain ⟨c, rfl⟩ := hbij.2 d
  have hc : algebraMap K D c = c • (1 : D) := Algebra.algebraMap_eq_smul_one c
  rw [hc]
  have hact : act (c • (1 : D)) v = c • v := by
    rw [map_smul, hone]
    rfl
  have hf' : f (c • (1 : D)) v = c • f 1 v := by
    rw [map_smul]
    rfl
  rw [hact, hf']
  rw [map_smul]

section LocalClassification

variable {K A V : Type*} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]

/-- Local classification, part (iii): when `dim_K (A/J) = 1`, a module `V` is
zero action determined iff `J` acts by zero on `V`. -/
theorem local_isZADModule_iff_J_smul_zero_of_finrank_one [FiniteDimensional K A]
    [FiniteDimensional K V] (J : Ideal A) [J.IsTwoSided]
    [DivisionRing (A ⧸ J)] (hunit : ∀ a : A, a ∉ J → IsUnit a)
    (hd : Module.finrank K (A ⧸ J) = 1) :
    IsZADModule K A V ↔ ∀ j ∈ J, ∀ v : V, j • v = 0 := by
  constructor
  · intro hzad j hj v
    by_contra hne
    exact not_isZADModule_of_J_smul_ne_zero (K := K) J hunit
      ⟨j, hj, v, hne⟩ hzad
  · intro hJzero
    have hJlin : ∀ j ∈ J, moduleAct K A V j = 0 := by
      intro j hj
      ext v
      exact hJzero j hj v
    let actQ : (A ⧸ J) →ₗ[K] V →ₗ[K] V := quotientAct J (moduleAct K A V) hJlin
    have hQone : actQ 1 = LinearMap.id := by
      ext v
      change actQ (Submodule.Quotient.mk (1 : A)) v = LinearMap.id v
      rw [show actQ (Submodule.Quotient.mk (1 : A)) =
        moduleAct K A V 1 from quotientAct_mk J (moduleAct K A V) hJlin 1]
      simp only [moduleAct_apply, one_smul, LinearMap.id_apply]
    have hQ : IsZAD actQ :=
      isZAD_of_quotient_finrank_one J actQ hQone hd
    have hiff := isZADModule_iff_quotient_of_annihilates (K := K) J hJzero
    exact hiff.mpr hQ

end LocalClassification

section QuotientDefect

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The two-sided ideal `J` acts by zero on `A ⧸ J` as an `A`-module. -/
lemma quotient_mul_zero_of_mem {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (J : Ideal A) [J.IsTwoSided] {a : A} (ha : a ∈ J) (x : A ⧸ J) : a • x = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) x
  change moduleAct K A (A ⧸ J) a (Submodule.Quotient.mk b) = 0
  rw [show moduleAct K A (A ⧸ J) a (Submodule.Quotient.mk b) =
    Submodule.Quotient.mk (a * b) from by rw [moduleAct_apply]; rfl]
  exact (Submodule.Quotient.mk_eq_zero ((J : Submodule A A).restrictScalars K)).mpr
    (Ideal.mul_mem_right b J ha)

/-- Defect of the simple module `D = A ⧸ J` of a finite-dimensional local
algebra: `δ(A,D) = d(d-1)` with `d = dim_K D`. -/
theorem local_quotient_module_defect [FiniteDimensional K A] (J : Ideal A)
    [J.IsTwoSided] [DivisionRing (A ⧸ J)]
    (hunit : ∀ a : A, a ∉ J → IsUnit a) :
    zadDefect (moduleAct K A (A ⧸ J)) =
      (Module.finrank K (A ⧸ J) : ℤ) * ((Module.finrank K (A ⧸ J) : ℤ) - 1) := by
  classical
  let D := A ⧸ J
  let p : Submodule K A := ((J : Submodule A A).restrictScalars K)
  let q : A →ₗ[K] D := p.mkQ
  let act : A →ₗ[K] D →ₗ[K] D := moduleAct K A D
  let d : ℕ := Module.finrank K D
  let a : ℕ := Module.finrank K A
  -- Finrank of `J` as a `K`-subspace via rank–nullity of `A → A/J`.
  have hq_range : LinearMap.range q = ⊤ :=
    LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective p)
  have hq_ker : LinearMap.ker q = p := Submodule.ker_mkQ p
  have hq_rank := LinearMap.finrank_range_add_finrank_ker q
  rw [hq_range, finrank_top, hq_ker] at hq_rank
  change d + Module.finrank K p = a at hq_rank
  -- Surjectivity of the module multiplication map `A ⊗ D → D`.
  have hsurj : Function.Surjective (actTensor act) := by
    intro x
    refine ⟨(1 : A) ⊗ₜ[K] x, ?_⟩
    rw [actTensor_tmul]
    change moduleAct K A D 1 x = x
    simp only [moduleAct_apply, one_smul]
  have hK_rank := LinearMap.finrank_range_add_finrank_ker (actTensor act)
  have hrange : LinearMap.range (actTensor act) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hdom : Module.finrank K (A ⊗[K] D) = a * d := by
    simp only [Module.finrank_tensorProduct, a, d]
  rw [hrange, finrank_top, hdom] at hK_rank
  change d + Module.finrank K (zadK act) = a * d at hK_rank
  -- Identification of `Z(A,D)` with the image of `J ⊗ D`.
  let jt : p ⊗[K] D →ₗ[K] A ⊗[K] D :=
    TensorProduct.map p.subtype (LinearMap.id : D →ₗ[K] D)
  have hZeq : zadZ act = LinearMap.range jt := by
    apply le_antisymm
    · rw [zadZ, Submodule.span_le]
      rintro t ⟨x, y, hxy, rfl⟩
      have hsmul : x • y = 0 := by
        change (moduleAct K A D x) y = 0
        exact hxy
      by_cases hxJ : x ∈ J
      · refine LinearMap.mem_range.mpr
          ⟨(⟨x, hxJ⟩ : p) ⊗ₜ[K] y, ?_⟩
        change jt ((⟨x, hxJ⟩ : p) ⊗ₜ[K] y) = x ⊗ₜ[K] y
        simp only [jt, TensorProduct.map_tmul, LinearMap.id_apply]
        rfl
      · have hxunit : IsUnit x := hunit x hxJ
        have hy0 : y = 0 := eq_zero_of_isUnit_smul_eq_zero hxunit hsmul
        subst hy0
        refine LinearMap.mem_range.mpr ⟨0, ?_⟩
        rw [map_zero, TensorProduct.tmul_zero]
    · rw [show LinearMap.range jt =
          Submodule.span K {t | ∃ m n, p.subtype m ⊗ₜ[K] n = t} from
        TensorProduct.range_map_eq_span_tmul p.subtype
          (LinearMap.id : D →ₗ[K] D)]
      rw [Submodule.span_le]
      rintro _ ⟨j, y, rfl⟩
      apply tmul_mem_zadZ
      change (j : A) • y = 0
      exact quotient_mul_zero_of_mem (K := K) J j.property y
  -- `jt` is injective (via a left inverse of `p.subtype`), hence has range
  -- dimension `(dim J) * d`.
  have hjt_inj : Function.Injective jt := by
    have hker : p.subtype.ker = ⊥ :=
      LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype p)
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective p.subtype hker
    let k : A ⊗[K] D →ₗ[K] p ⊗[K] D :=
      TensorProduct.map g (LinearMap.id : D →ₗ[K] D)
    have hcomp : k.comp jt = LinearMap.id := by
      apply TensorProduct.ext'
      intro x y
      change (k (jt (x ⊗ₜ[K] y))) = x ⊗ₜ[K] y
      simp only [jt, k, TensorProduct.map_tmul, LinearMap.id_apply]
      have hx : g (p.subtype x) = x := by
        have := congrArg (fun f : p →ₗ[K] p => f x) hg
        simpa only [LinearMap.comp_apply, LinearMap.id_apply] using this
      rw [hx]
    have hleft : Function.LeftInverse k jt := by
      intro x
      have := congrArg (fun f : p ⊗[K] D →ₗ[K] p ⊗[K] D => f x) hcomp
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using this
    exact hleft.injective
  have hrange_dim : Module.finrank K (LinearMap.range jt) =
      Module.finrank K (p ⊗[K] D) :=
    LinearMap.finrank_range_of_inj hjt_inj
  have hZ_dim_p : Module.finrank K (zadZ act) = Module.finrank K p * d := by
    rw [hZeq, hrange_dim]
    simp only [Module.finrank_tensorProduct, d]
  -- Cast the rank–nullity relations to `ℤ` and compute the defect.
  have hp_cast : (Module.finrank K p : ℤ) = (a : ℤ) - (d : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hq_rank
    push_cast at h
    linarith
  have hK_cast : (Module.finrank K (zadK act) : ℤ) =
      (a : ℤ) * (d : ℤ) - (d : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hK_rank
    push_cast at h
    linarith
  have hZ_cast : (Module.finrank K (zadZ act) : ℤ) =
      ((a : ℤ) - (d : ℤ)) * (d : ℤ) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hZ_dim_p
    push_cast at h
    rw [h, hp_cast]
  unfold zadDefect
  rw [hK_cast, hZ_cast]
  ring

end QuotientDefect


section LocalTwoDim

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Local classification, part (iv), existence of a two-dimensional failing
module when `dim_K (A/J) = 1` and `J ≠ 0`. -/
theorem local_exists_two_dim_failing_action [FiniteDimensional K A] (J : Ideal A)
    [J.IsTwoSided] [DivisionRing (A ⧸ J)]
    (hunit : ∀ a : A, a ∉ J → IsUnit a)
    (hd : Module.finrank K (A ⧸ J) = 1) (hJne : J ≠ ⊥) :
    ∃ ρ : A →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K),
      ρ 1 = LinearMap.id ∧
      (∀ a b : A, (ρ a).comp (ρ b) = ρ (a * b)) ∧
      ¬ IsZAD ρ := by
  classical
  let D := A ⧸ J
  haveI : FiniteDimensional K D := Module.Finite.quotient K (J : Submodule A A)
  let q : A →ₐ[K] D := Ideal.Quotient.mkₐ K J
  let algLin : K →ₗ[K] D := Algebra.linearMap K D
  have hbij : Function.Bijective algLin := by
    change Function.Bijective (algebraMap K D)
    exact (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp hd
  let L : K ≃ₗ[K] D := LinearEquiv.ofBijective algLin hbij
  let e : D ≃ₗ[K] K := L.symm
  let s : A →ₗ[K] K := e.toLinearMap.comp q.toLinearMap
  have hs_alg : ∀ c : K, s (algebraMap K A c) = c := by
    intro c
    change e (q (algebraMap K A c)) = c
    have hq : q (algebraMap K A c) = algebraMap K D c := q.commutes c
    rw [hq]
    change L.symm (L c) = c
    exact L.symm_apply_apply c
  have hq_eq : ∀ a : A, q a = algebraMap K D (s a) := by
    intro a
    change q a = L (e (q a))
    exact (L.apply_symm_apply (q a)).symm
  have hs_J : ∀ a : A, s a = 0 ↔ a ∈ J := by
    intro a
    constructor
    · intro h
      have hq : q a = 0 := by
        rw [hq_eq a, h, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hq
    · intro h
      have hq : q a = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr h
      change e (q a) = 0
      rw [hq, map_zero]
  have he_alg : ∀ c : K, e (algebraMap K D c) = c := by
    intro c
    change L.symm (L c) = c
    exact L.symm_apply_apply c
  have hs_mul : ∀ a b : A, s (a * b) = s a * s b := by
    intro a b
    have h1 : q (a * b) = algebraMap K D (s a * s b) := by
      rw [map_mul, hq_eq a, hq_eq b, ← map_mul]
    calc s (a * b) = e (q (a * b)) := rfl
      _ = e (algebraMap K D (s a * s b)) := by rw [h1]
      _ = s a * s b := he_alg _
  let scalPart : A →ₗ[K] A := s.smulRight (1 : A)
  let red : A →ₗ[K] A := LinearMap.id - scalPart
  have red_apply : ∀ a : A, red a = a - algebraMap K A (s a) := by
    intro a
    change a - (s a • (1 : A)) = a - algebraMap K A (s a)
    congr 1
    rw [Algebra.algebraMap_eq_smul_one]
  have red_mem_J : ∀ a : A, red a ∈ J := by
    intro a
    have hred : red a = a - algebraMap K A (s a) := red_apply a
    have hqzero : q (red a) = 0 := by
      rw [hred, map_sub, q.commutes (s a), hq_eq a, sub_self]
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hqzero
  -- A nonzero functional on `J / J^2`.
  have hJ2le : J ^ 2 ≤ J := Ideal.pow_le_self (by norm_num)
  have hJ2ne : J ^ 2 ≠ J := local_radical_sq_ne (K := K) J hunit hJne
  have hnotle : ¬ J ≤ J ^ 2 := by
    intro hle
    exact hJ2ne (le_antisymm hJ2le hle)
  obtain ⟨j0, hj0J, hj0J2⟩ := not_le_iff_exists_mem_notMem.mp hnotle
  let P : Submodule K A := ((J ^ 2 : Ideal A) : Submodule A A).restrictScalars K
  have hj0P : j0 ∉ P := by
    intro h
    have h' : j0 ∈ (J ^ 2 : Ideal A) :=
      (Submodule.restrictScalars_mem K (J ^ 2 : Ideal A) j0).mp h
    exact hj0J2 h'
  obtain ⟨lamA, hlamzero, hlamj0⟩ :=
    LinearMap.exists_extend_of_notMem (p := P) (v := j0) (f := 0) hj0P (1 : K)
  have hlamJ2 : ∀ x : A, x ∈ J ^ 2 → lamA x = 0 := by
    intro x hx
    have hmem : x ∈ P :=
      (Submodule.restrictScalars_mem K (J ^ 2 : Ideal A) x).mpr hx
    have h := congrArg (fun g : P →ₗ[K] K => g ⟨x, hmem⟩) hlamzero
    change lamA x = 0 at h
    exact h
  let npart : A →ₗ[K] K := lamA.comp red
  have npart_apply : ∀ a : A, npart a = lamA (red a) := fun _ => rfl
  have hnpart_J : ∀ a : A, a ∈ J → npart a = lamA a := by
    intro a ha
    rw [npart_apply, red_apply]
    have hsa : s a = 0 := (hs_J a).mpr ha
    rw [hsa, map_zero, sub_zero]
  have hnpart_j0 : npart j0 = 1 := by
    rw [hnpart_J j0 hj0J]
    exact hlamj0
  -- Product law for `npart`.
  have hsmul_mul : ∀ (c : K) (a : A), algebraMap K A c * a = c • a := by
    intro c a
    exact (Algebra.smul_def c a).symm
  have hnpart_mul : ∀ a b : A, npart (a * b) = s a * npart b + s b * npart a := by
    intro a b
    have ha : a = algebraMap K A (s a) + red a := by
      have h := red_apply a
      -- red a = a - algebraMap...; hence a = algebraMap... + red a
      rw [h]
      abel
    have hb : b = algebraMap K A (s b) + red b := by
      have h := red_apply b
      rw [h]
      abel
    have hprod : a * b = algebraMap K A (s a) * algebraMap K A (s b) +
        algebraMap K A (s a) * red b + algebraMap K A (s b) * red a +
        red a * red b := by
      have hcomm : red a * algebraMap K A (s b) =
          algebraMap K A (s b) * red a :=
        (Algebra.commutes (s b) (red a)).symm
      conv_lhs => rw [ha, hb]
      rw [add_mul, mul_add, mul_add, hcomm]
      abel
    have hsab : algebraMap K A (s (a * b)) =
        algebraMap K A (s a) * algebraMap K A (s b) := by
      rw [hs_mul, map_mul]
    have hredprod : red (a * b) = algebraMap K A (s a) * red b +
        algebraMap K A (s b) * red a + red a * red b := by
      rw [red_apply]
      nth_rewrite 1 [hprod]
      rw [hsab]
      abel
    have hna : red a ∈ J := red_mem_J a
    have hnb : red b ∈ J := red_mem_J b
    have hna_nb : red a * red b ∈ J ^ 2 := by
      have hsq : (J : Submodule A A) ^ 2 = (J : Submodule A A) * (J : Submodule A A) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
      change red a * red b ∈ (J : Submodule A A) ^ 2
      rw [hsq]
      exact Ideal.mul_mem_mul hna hnb
    rw [npart_apply, hredprod, map_add, map_add, hsmul_mul, hsmul_mul, map_smul,
      map_smul, hlamJ2 _ hna_nb, add_zero]
    simp only [npart_apply]
    rfl
  -- The two-dimensional action: `ρ(a) = s(a) I + npart(a) N`, where
  -- `N(x,y) = (y,0)` is square-zero.
  let basis0 : Fin 2 → K := ![1, 0]
  let N : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
    (LinearMap.proj (1 : Fin 2)).smulRight basis0
  have hN_apply : ∀ v : Fin 2 → K, N v = v 1 • basis0 := by
    intro v
    rfl
  have hN_sq : N.comp N = 0 := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, LinearMap.zero_apply, hN_apply, hN_apply]
    have hb1 : basis0 1 = 0 := rfl
    simp only [Pi.smul_apply, hb1, smul_eq_mul, mul_zero, zero_smul]
  let ρ : A →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun a => s a • LinearMap.id + npart a • N
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro v
        change s (a + b) • v + npart (a + b) • N v =
          ((s a • (LinearMap.id : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) +
            npart a • N) v) +
          ((s b • (LinearMap.id : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) +
            npart b • N) v)
        rw [map_add, map_add]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
          add_smul]
        abel
      map_smul' := by
        intro c a
        apply LinearMap.ext
        intro v
        change s (c • a) • v + npart (c • a) • N v =
          ((c • (s a • (LinearMap.id : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) +
            npart a • N)) v)
        rw [map_smul, map_smul]
        simp only [LinearMap.smul_apply, LinearMap.add_apply,
          LinearMap.id_apply, smul_add, smul_smul, smul_eq_mul] }
  have hρ_apply : ∀ a v, ρ a v = s a • v + npart a • N v := by
    intro a v
    rfl
  have hone : ρ 1 = LinearMap.id := by
    apply LinearMap.ext
    intro v
    rw [hρ_apply]
    have hs1 : s 1 = 1 := by
      have h := hs_alg 1
      simpa only [map_one] using h
    have hn1 : npart 1 = 0 := by
      have h1J2 : (1 : A) ∈ J ^ 2 → False := by
        intro h
        have h1J : (1 : A) ∈ J := hJ2le h
        have hq := (Ideal.Quotient.eq_zero_iff_mem).mpr h1J
        have h1D : (1 : D) = 0 := by simpa only [map_one] using hq
        exact one_ne_zero h1D
      -- `red 1 = 0`, so `npart 1 = 0`
      have hred1 : red (1 : A) = 0 := by
        rw [red_apply, show s 1 = 1 from hs1, map_one, sub_self]
      rw [npart_apply, hred1, map_zero]
    rw [hs1, hn1]
    simp only [one_smul, zero_smul, add_zero, LinearMap.id_apply]
  have hmul : ∀ a b : A, (ρ a).comp (ρ b) = ρ (a * b) := by
    intro a b
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply]
    have hρb : ρ b v = s b • v + npart b • N v := hρ_apply b v
    have hNa : N (N v) = 0 := by
      have := congrArg (fun g : (Fin 2 → K) →ₗ[K] (Fin 2 → K) => g v) hN_sq
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using this
    rw [hρb, map_add, map_smul, map_smul]
    rw [hρ_apply a v, hρ_apply a (N v), hNa, smul_zero, add_zero]
    rw [hρ_apply (a * b) v, hs_mul a b, hnpart_mul a b]
    simp only [smul_add, smul_smul]
    rw [mul_comm (s b) (s a), add_smul, mul_comm (npart b) (s a)]
    abel
  have hjact : ∃ j ∈ J, ∃ v : Fin 2 → K, ρ j v ≠ 0 := by
    refine ⟨j0, hj0J, ![0, 1], ?_⟩
    rw [hρ_apply]
    have hs0 : s j0 = 0 := (hs_J j0).mpr hj0J
    rw [hs0, zero_smul, zero_add, hnpart_j0, one_smul]
    change N ![0, 1] ≠ 0
    intro h
    have h0 := congrFun h 0
    norm_num [N, basis0, LinearMap.smulRight_apply, LinearMap.proj_apply] at h0
  -- Package the action and conclude it is not zero action determined.
  refine ⟨ρ, hone, hmul, ?_⟩
  -- Induce the `A`-module structure from the unital representation `ρ`.
  letI : Module A (Fin 2 → K) :=
    { smul := fun a v => ρ a v
      one_smul := fun v => by
        change (ρ 1) v = v
        rw [hone]
        rfl
      mul_smul := fun a b v => by
        change ρ (a * b) v = (ρ a) ((ρ b) v)
        have h := congrArg (fun f : (Fin 2 → K) →ₗ[K] (Fin 2 → K) => f v) (hmul a b)
        simpa only [LinearMap.comp_apply] using h.symm
      smul_zero := fun a => by
        change ρ a 0 = 0
        rw [hρ_apply, map_zero, smul_zero, smul_zero, add_zero]
      smul_add := fun a v w => by
        change ρ a (v + w) = ρ a v + ρ a w
        exact map_add (ρ a) v w
      add_smul := fun a b v => by
        change ρ (a + b) v = ρ a v + ρ b v
        rw [map_add, LinearMap.add_apply]
      zero_smul := fun v => by
        change ρ 0 v = 0
        rw [map_zero, LinearMap.zero_apply] }
  letI : IsScalarTower K A (Fin 2 → K) :=
    { smul_assoc := fun c a v => by
        change ρ (c • a) v = c • ρ a v
        rw [map_smul]
        rfl }
  have hρ_eq : moduleAct K A (Fin 2 → K) = ρ := by
    ext a v
    rfl
  intro hzad
  have hzad' : IsZADModule K A (Fin 2 → K) := by
    change IsZAD (moduleAct K A (Fin 2 → K))
    rw [hρ_eq]
    exact hzad
  exact not_isZADModule_of_J_smul_ne_zero (K := K) J hunit hjact hzad'

end LocalTwoDim
end Zad
end Zpd
