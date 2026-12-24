import Research.Zpd.MinimalNonunitalF

/-!
# Small nilpotent corners (parts (i) and (ii) of `lem:nilpotent-corners`)

This module formalizes the classification of nilpotent algebras `C` of
dimension `r = 2` and `r = 3` with `C^2 ≠ 0`, as used in the proof of
`lem:no-idempotent` in `zpd-minimal-nonunital.tex`.

* If `dim C = 2`, then `C = K a ⊕ K a^2`, `a^3 = 0`, and every element of
  `C^2` is a single product.
* If `dim C = 3`, then either `dim C^2 = 1` and `C^3 = 0`, or `dim C^2 = 2`
  and `C` has basis `a, a^2, a^3` with `a^4 = 0`; in both cases every element
  of `C^2` is a single product.

The proofs use the power-filtration and codimension-one machinery from
`Zpd.MinimalF`.
-/

open Zpd.MinimalF

set_option linter.unusedSectionVars false

namespace Zpd.MinimalF

section NilpotentCornerBasics

variable {K C : Type*} [Field K] [NonUnitalRing C] [Module K C]
  [IsScalarTower K C C] [SMulCommClass K C C]

/-- In a finite-dimensional nilpotent algebra, a nonzero power strictly
decreases. -/
lemma powSubmodule_strict_of_isNilpotent [FiniteDimensional K C]
    (hnil : IsNilpotentAlg (K := K) (A := C))
    {k : ℕ} (hk : 1 ≤ k) (hne : powSubmodule (K := K) (A := C) k ≠ ⊥) :
    powSubmodule (K := K) (A := C) (k + 1) <
      powSubmodule (K := K) (A := C) k := by
  classical
  refine lt_of_le_of_ne (powSubmodule_antitone (Nat.le_succ k)) ?_
  intro heq
  have hprop : ∀ j : ℕ, 1 ≤ j →
      powSubmodule (K := K) (A := C) j = powSubmodule (K := K) (A := C) (j + 1) →
      powSubmodule (K := K) (A := C) (j + 1) =
        powSubmodule (K := K) (A := C) (j + 2) := by
    intro j hj hjEq
    have hj1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
    calc
      powSubmodule (K := K) (A := C) (j + 1) =
          Submodule.span K {z : C |
            ∃ x ∈ powSubmodule (K := K) (A := C) j,
            ∃ y ∈ powSubmodule (K := K) (A := C) 1, x * y = z} :=
        powSubmodule_succ_eq_span_mul (K := K) (A := C) hj
      _ = Submodule.span K {z : C |
            ∃ x ∈ powSubmodule (K := K) (A := C) (j + 1),
            ∃ y ∈ powSubmodule (K := K) (A := C) 1, x * y = z} := by
        rw [hjEq]
      _ = powSubmodule (K := K) (A := C) (j + 2) :=
        (powSubmodule_succ_eq_span_mul (K := K) (A := C) hj1).symm
  have hstep : ∀ d : ℕ,
      powSubmodule (K := K) (A := C) (k + d) =
        powSubmodule (K := K) (A := C) (k + d + 1) := by
    intro d
    induction d with
    | zero => simpa only [Nat.add_zero] using heq.symm
    | succ d ih =>
        have hj : 1 ≤ k + d := le_trans hk (Nat.le_add_right k d)
        have hnext := hprop (k + d) hj ih
        simpa only [Nat.add_assoc] using hnext
  have hchain : ∀ d : ℕ,
      powSubmodule (K := K) (A := C) (k + d) =
        powSubmodule (K := K) (A := C) k := by
    intro d
    induction d with
    | zero => simp only [Nat.add_zero]
    | succ d ih =>
        have hnext := hstep d
        have hgoal : k + (d + 1) = k + d + 1 := rfl
        rw [hgoal, ← hnext]
        exact ih
  rcases hnil with ⟨m, hm1, hmzero⟩
  have hkm : k ≤ m := by
    by_contra hnot
    have hmlt : m < k := Nat.lt_of_not_ge hnot
    have hle : powSubmodule (K := K) (A := C) k ≤
        powSubmodule (K := K) (A := C) m := powSubmodule_antitone (Nat.le_of_lt hmlt)
    rw [hmzero] at hle
    exact hne (le_antisymm hle bot_le)
  have hmd : k + (m - k) = m := Nat.add_sub_of_le hkm
  have hzero : powSubmodule (K := K) (A := C) k = ⊥ := by
    rw [← hchain (m - k), hmd, hmzero]
  exact hne hzero

/-- If `C` is nilpotent of dimension `2` or more with `C^2 ≠ 0`, then
`dim C^2 < dim C`. -/
lemma finrank_powSubmodule_two_lt_of_isNilpotent [FiniteDimensional K C]
    (hnil : IsNilpotentAlg (K := K) (A := C))
    (hsq : powSubmodule (K := K) (A := C) 2 ≠ ⊥) :
    Module.finrank K (powSubmodule (K := K) (A := C) 2) <
      Module.finrank K C := by
  have hne1 : powSubmodule (K := K) (A := C) 1 ≠ ⊥ := by
    intro h1
    apply hsq
    have hle : powSubmodule (K := K) (A := C) 2 ≤
        powSubmodule (K := K) (A := C) 1 := powSubmodule_antitone (Nat.le_succ 1)
    rw [h1] at hle
    exact le_antisymm hle bot_le
  have hlt : powSubmodule (K := K) (A := C) 2 <
      (⊤ : Submodule K C) := by
    have h := powSubmodule_strict_of_isNilpotent (K := K) (C := C) hnil
      (k := 1) (Nat.le_refl 1) hne1
    simpa only [powSubmodule_one] using h
  have hfin := Submodule.finrank_lt_finrank_of_lt hlt
  simpa only [finrank_top] using hfin

/-- A nonzero element of a one-dimensional subspace spans it. -/
lemma exists_smul_eq_of_mem_finrank_eq_one
    {V : Type*} [AddCommGroup V] [Module K V] {S : Submodule K V}
    (hdim : Module.finrank K S = 1) {v : S} (hv : v ≠ 0) :
    ∀ w : S, ∃ c : K, c • v = w :=
  (finrank_eq_one_iff_of_ne_zero' (K := K) (V := S) v hv).mp hdim


@[simp] lemma aPow_two (a : C) : aPow a 2 = a * a := rfl

@[simp] lemma aPow_three (a : C) : aPow a 3 = a * (a * a) := rfl

@[simp] lemma aPow_four (a : C) : aPow a 4 = a * (a * (a * a)) := rfl

/-- If `dim C^2 = 1`, every element of `C^2` is a single product. -/
lemma singleProduct_of_finrank_pow_two_eq_one [FiniteDimensional K C]
    (hsqdim : Module.finrank K (powSubmodule (K := K) (A := C) 2) = 1) :
    ∀ t : C, t ∈ powSubmodule (K := K) (A := C) 2 → ∃ x y : C, x * y = t := by
  classical
  have hne : powSubmodule (K := K) (A := C) 2 ≠ ⊥ := by
    intro hbot
    rw [hbot] at hsqdim
    simp only [finrank_bot] at hsqdim
    exact one_ne_zero hsqdim.symm
  have hPne : Submodule.span K {z : C | ∃ x y : C, x * y = z} ≠ ⊥ := by
    rw [← powSubmodule_two_eq_span_mul (K := K) (A := C)]
    exact hne
  have hexprod : ∃ x y : C, x * y ≠ 0 := by
    by_contra h
    have hall : ∀ z ∈ {z : C | ∃ x y : C, x * y = z}, z = 0 := by
      intro z hz
      rcases hz with ⟨x, y, rfl⟩
      by_contra hne'
      exact h ⟨x, y, hne'⟩
    apply hPne
    have hle : Submodule.span K {z : C | ∃ x y : C, x * y = z} ≤
        (⊥ : Submodule K C) := by
      rw [Submodule.span_le]
      intro z hz
      rw [hall z hz]
      exact Submodule.zero_mem _
    exact le_antisymm hle bot_le
  obtain ⟨x0, y0, hxy0⟩ := hexprod
  have hp_mem : x0 * y0 ∈ powSubmodule (K := K) (A := C) 2 := by
    have hset : (∃ x y : C, x * y = x0 * y0) := ⟨x0, y0, rfl⟩
    rw [powSubmodule_two_eq_span_mul]
    exact Submodule.subset_span hset
  let p : powSubmodule (K := K) (A := C) 2 :=
    ⟨x0 * y0, hp_mem⟩
  have hp_ne : p ≠ 0 := by
    intro hp0
    apply hxy0
    have : (p : C) = 0 := congrArg Subtype.val hp0
    exact this
  have hspan := exists_smul_eq_of_mem_finrank_eq_one (K := K) hsqdim hp_ne
  intro t ht
  let t' : powSubmodule (K := K) (A := C) 2 := ⟨t, ht⟩
  obtain ⟨c, hc⟩ := hspan t'
  have hct : c • (x0 * y0) = t := by
    have := congrArg Subtype.val hc
    simpa only [p, Submodule.coe_smul_of_tower, Submodule.coe_mk] using this
  refine ⟨c • x0, y0, ?_⟩
  rw [smul_mul_assoc, hct]

/-- Part (i) of `lem:nilpotent-corners`: a two-dimensional nilpotent algebra
with `C^2 ≠ 0` has the form `K a ⊕ K a^2` with `a^3 = 0`, and every element
of `C^2` is a single product. -/
theorem nilpotent_corner_r2 [FiniteDimensional K C]
    (hnil : IsNilpotentAlg (K := K) (A := C))
    (hdim : Module.finrank K C = 2)
    (hsq : powSubmodule (K := K) (A := C) 2 ≠ ⊥) :
    ∃ a : C,
      a * a ≠ 0 ∧ a * (a * a) = 0 ∧
      LinearIndependent K (fun i : Fin 2 => aPow a (i.val + 1)) ∧
      (∀ x : C, ∃ c d : K, x = c • a + d • (a * a)) ∧
      powSubmodule (K := K) (A := C) 2 = Submodule.span K {a * a} ∧
      (∀ t : C, t ∈ powSubmodule (K := K) (A := C) 2 →
        ∃ x y : C, x * y = t) := by
  classical
  let P2 : Submodule K C := powSubmodule (K := K) (A := C) 2
  let P3 : Submodule K C := powSubmodule (K := K) (A := C) 3
  have hlt : Module.finrank K P2 < Module.finrank K C :=
    finrank_powSubmodule_two_lt_of_isNilpotent (K := K) (C := C) hnil hsq
  have hle1 : Module.finrank K P2 ≤ 1 := by
    have hlt' : Module.finrank K P2 < 1 + 1 := by
      simpa only [hdim] using hlt
    exact Nat.lt_succ_iff.mp hlt'
  have hge1 : 1 ≤ Module.finrank K P2 := by
    rw [Submodule.one_le_finrank_iff]
    exact hsq
  have hP2dim : Module.finrank K P2 = 1 :=
    le_antisymm hle1 hge1
  have hcodim : Module.finrank K C = Module.finrank K P2 + 1 := by
    rw [hdim, hP2dim]
  obtain ⟨a, ha_prop⟩ := Submodule.exists_of_finrank_lt (R := K) (M := C) P2
    (by simpa only [P2] using hlt)
  have ha : a ∉ P2 := by
    intro hmem
    exact ha_prop 1 one_ne_zero (by simpa only [one_smul] using hmem)
  have hlt3 : P3 < P2 := by
    simpa only [P2, P3] using
      powSubmodule_strict_of_isNilpotent (K := K) (C := C) hnil
        (k := 2) (Nat.le_succ 1) hsq
  have hP3dim : Module.finrank K P3 = 0 := by
    have h := Submodule.finrank_lt_finrank_of_lt hlt3
    rw [hP2dim] at h
    exact Nat.lt_one_iff.mp h
  have hP3zero : P3 = ⊥ := by
    exact Submodule.finrank_eq_zero.mp hP3dim
  have hmin : ∀ l : ℕ, 1 ≤ l → l ≤ 2 →
      powSubmodule (K := K) (A := C) l ≠ ⊥ := by
    intro l hl1 hl2
    have hcases : l = 1 ∨ l = 2 := by
      rcases Nat.lt_or_ge l 2 with hlt2 | hge2
      · left
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt2) hl1
      · right
        exact Nat.le_antisymm hl2 hge2
    rcases hcases with rfl | rfl
    · intro hbot
      apply hsq
      have hle : P2 ≤ powSubmodule (K := K) (A := C) 1 :=
        powSubmodule_antitone (Nat.le_succ 1)
      rw [hbot] at hle
      exact le_antisymm hle bot_le
    · exact hsq
  have hli : LinearIndependent K (fun i : Fin 2 =>
      aPow a (i.val + 1)) :=
    aPow_linearIndependent (K := K) (A := C) hcodim ha 2 (Nat.le_succ 1)
      (by simpa only [P3] using hP3zero) hmin
  have hpow2 : powSubmodule (K := K) (A := C) 2 =
      Submodule.span K {a * a} := by
    have hrel := powSubmodule_eq_span_aPow_sup (K := K) (A := C) hcodim ha
      2 (Nat.le_succ 1)
    have hP3' : powSubmodule (K := K) (A := C) 3 = ⊥ := by
      simpa only [P3] using hP3zero
    rw [hP3', sup_bot_eq] at hrel
    simpa only [aPow_two] using hrel
  have ha2 : a * a ≠ 0 := by
    intro hzero
    apply hsq
    rw [hpow2, hzero]
    exact Submodule.span_singleton_eq_bot.mpr rfl
  have ha3 : a * (a * a) = 0 := by
    have hzero3 := aPow_eq_zero_of_pow_eq_bot (K := K) (A := C) (a := a)
      (m := 3) (by simpa only [P3] using hP3zero) (k := 3) (Nat.le_refl 3)
    simpa only [aPow_three] using hzero3
  have hspanA : ∀ x : C, ∃ c d : K, x = c • a + d • (a * a) := by
    have hpow1 := powSubmodule_eq_span_aPow_sup (K := K) (A := C) hcodim ha
      1 (Nat.le_refl 1)
    rw [powSubmodule_one, hpow2, aPow_one] at hpow1
    intro x
    have hx : x ∈ Submodule.span K {a} ⊔ Submodule.span K {a * a} := by
      rw [← hpow1]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, hxuv⟩
    rw [Submodule.mem_span_singleton] at hu hv
    obtain ⟨c, hcu⟩ := hu
    obtain ⟨d, hdv⟩ := hv
    refine ⟨c, d, ?_⟩
    rw [← hxuv, ← hcu, ← hdv]
  have hsingle : ∀ t : C, t ∈ powSubmodule (K := K) (A := C) 2 →
      ∃ x y : C, x * y = t :=
    singleProduct_of_finrank_pow_two_eq_one (K := K)
      (by simpa only [P2] using hP2dim)
  exact ⟨a, ha2, ha3, hli, hspanA, hpow2, hsingle⟩


/-- Part (ii) of `lem:nilpotent-corners`: classification of three-dimensional
nilpotent algebras with `C^2 ≠ 0`. -/
theorem nilpotent_corner_r3 [FiniteDimensional K C]
    (hnil : IsNilpotentAlg (K := K) (A := C))
    (hdim : Module.finrank K C = 3)
    (hsq : powSubmodule (K := K) (A := C) 2 ≠ ⊥) :
    (Module.finrank K (powSubmodule (K := K) (A := C) 2) = 1 ∧
        powSubmodule (K := K) (A := C) 3 = ⊥ ∧
        (∀ t : C, t ∈ powSubmodule (K := K) (A := C) 2 →
          ∃ x y : C, x * y = t)) ∨
      (Module.finrank K (powSubmodule (K := K) (A := C) 2) = 2 ∧
        ∃ a : C,
          LinearIndependent K (fun i : Fin 3 => aPow a (i.val + 1)) ∧
          (∀ x : C, ∃ c0 c1 c2 : K,
            x = c0 • a + c1 • (a * a) + c2 • (a * (a * a))) ∧
          a * (a * (a * a)) = 0 ∧
          (∀ t : C, t ∈ powSubmodule (K := K) (A := C) 2 →
            ∃ x y : C, x * y = t)) := by
  classical
  let P2 : Submodule K C := powSubmodule (K := K) (A := C) 2
  let P3 : Submodule K C := powSubmodule (K := K) (A := C) 3
  let P4 : Submodule K C := powSubmodule (K := K) (A := C) 4
  have hlt : Module.finrank K P2 < Module.finrank K C :=
    finrank_powSubmodule_two_lt_of_isNilpotent (K := K) (C := C) hnil hsq
  have hP2le2 : Module.finrank K P2 ≤ 2 := by
    have hlt' : Module.finrank K P2 < 2 + 1 := by
      simpa only [hdim] using hlt
    exact Nat.lt_succ_iff.mp hlt'
  have hP2ge1 : 1 ≤ Module.finrank K P2 := by
    rw [Submodule.one_le_finrank_iff]
    exact hsq
  have hcases : Module.finrank K P2 = 1 ∨ Module.finrank K P2 = 2 := by
    rcases Nat.lt_or_ge (Module.finrank K P2) 2 with hlt2 | hge2
    · left
      exact le_antisymm (Nat.lt_succ_iff.mp hlt2) hP2ge1
    · right
      exact le_antisymm hP2le2 hge2
  rcases hcases with hP2dim | hP2dim
  · -- Case dim C^2 = 1
    left
    refine ⟨hP2dim, ?_, ?_⟩
    · have hlt3 : P3 < P2 := by
        simpa only [P2, P3] using
          powSubmodule_strict_of_isNilpotent (K := K) (C := C) hnil
            (k := 2) (Nat.le_succ 1) hsq
      have hP3dim : Module.finrank K P3 = 0 := by
        have h := Submodule.finrank_lt_finrank_of_lt hlt3
        rw [hP2dim] at h
        exact Nat.lt_one_iff.mp h
      exact Submodule.finrank_eq_zero.mp hP3dim
    · exact singleProduct_of_finrank_pow_two_eq_one (K := K)
        (by simpa only [P2] using hP2dim)
  · -- Case dim C^2 = 2
    right
    refine ⟨hP2dim, ?_⟩
    have hcodim : Module.finrank K C = Module.finrank K P2 + 1 := by
      rw [hdim, hP2dim]
    obtain ⟨a, ha_prop⟩ := Submodule.exists_of_finrank_lt (R := K) (M := C) P2
      (by simpa only [P2] using hlt)
    have ha : a ∉ P2 := by
      intro hmem
      exact ha_prop 1 one_ne_zero (by simpa only [one_smul] using hmem)
    have hlt3 : P3 < P2 := by
      simpa only [P2, P3] using
        powSubmodule_strict_of_isNilpotent (K := K) (C := C) hnil
          (k := 2) (Nat.le_succ 1) hsq
    have hrel2 : P2 = Submodule.span K {aPow a 2} ⊔ P3 := by
      simpa only [P2, P3] using
        (powSubmodule_eq_span_aPow_sup (K := K) (A := C) hcodim ha
          2 (Nat.le_succ 1))
    have hP3ne : P3 ≠ ⊥ := by
      intro hP3bot
      have hP2span : P2 = Submodule.span K {aPow a 2} := by
        rw [hrel2, hP3bot, sup_bot_eq]
      have hle1 : Module.finrank K P2 ≤ 1 := by
        rw [hP2span]
        by_cases hzero : aPow a 2 = 0
        · rw [hzero, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
          exact Nat.zero_le 1
        · rw [finrank_span_singleton hzero]
      have : 2 ≤ 1 := by
        simpa only [hP2dim] using hle1
      exact absurd this (by norm_num)
    have hP3dim : Module.finrank K P3 = 1 := by
      have hlt' := Submodule.finrank_lt_finrank_of_lt hlt3
      rw [hP2dim] at hlt'
      have hle1 : Module.finrank K P3 ≤ 1 := Nat.lt_succ_iff.mp (by
        simpa only [Nat.add_one] using hlt')
      have hge1 : 1 ≤ Module.finrank K P3 := by
        rw [Submodule.one_le_finrank_iff]
        exact hP3ne
      exact le_antisymm hle1 hge1
    have hlt4 : P4 < P3 := by
      simpa only [P3, P4] using
        powSubmodule_strict_of_isNilpotent (K := K) (C := C) hnil
          (k := 3) (show 1 ≤ 3 from Nat.succ_le_succ (Nat.zero_le 2)) hP3ne
    have hP4dim : Module.finrank K P4 = 0 := by
      have h := Submodule.finrank_lt_finrank_of_lt hlt4
      rw [hP3dim] at h
      exact Nat.lt_one_iff.mp h
    have hP4zero : P4 = ⊥ := Submodule.finrank_eq_zero.mp hP4dim
    have hP3span : P3 = Submodule.span K {a * (a * a)} := by
      have hrel3 := powSubmodule_eq_span_aPow_sup (K := K) (A := C) hcodim ha
        3 (show 1 ≤ 3 from Nat.succ_le_succ (Nat.zero_le 2))
      have hP4' : powSubmodule (K := K) (A := C) 4 = ⊥ := by
        simpa only [P4] using hP4zero
      rw [hP4', sup_bot_eq, aPow_three] at hrel3
      simpa only [P3] using hrel3
    have hP3zero_pow : powSubmodule (K := K) (A := C) 3 = ⊥ → False := by
      intro h
      exact hP3ne (by simpa only [P3] using h)
    have hP4zero_pow : powSubmodule (K := K) (A := C) 4 = ⊥ := by
      simpa only [P4] using hP4zero
    have hmin : ∀ l : ℕ, 1 ≤ l → l ≤ 3 →
        powSubmodule (K := K) (A := C) l ≠ ⊥ := by
      intro l hl1 hl3
      have hcases' : l = 1 ∨ l = 2 ∨ l = 3 := by
        rcases Nat.lt_or_ge l 2 with hlt2 | hge2
        · left
          exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt2) hl1
        · rcases Nat.lt_or_ge l 3 with hlt3' | hge3
          · right; left
            exact Nat.le_antisymm (Nat.lt_succ_iff.mp hlt3') hge2
          · right; right
            exact Nat.le_antisymm hl3 hge3
      rcases hcases' with rfl | h23
      · intro hbot
        apply hsq
        have hle : P2 ≤ powSubmodule (K := K) (A := C) 1 :=
          powSubmodule_antitone (Nat.le_succ 1)
        rw [hbot] at hle
        exact le_antisymm hle bot_le
      · rcases h23 with rfl | rfl
        · exact hsq
        · simpa only [P3] using hP3ne
    have hli : LinearIndependent K (fun i : Fin 3 =>
        aPow a (i.val + 1)) :=
      aPow_linearIndependent (K := K) (A := C) hcodim ha 3
        (show 1 ≤ 3 from Nat.succ_le_succ (Nat.zero_le 2)) hP4zero_pow hmin
    have hspan_top : Submodule.span K (Set.range (fun i : Fin 3 =>
        aPow a (i.val + 1))) = ⊤ := by
      apply hli.span_eq_top_of_card_eq_finrank
      simp only [Fintype.card_fin, hdim]
    have hspan : ∀ x : C, ∃ c0 c1 c2 : K,
        x = c0 • a + c1 • (a * a) + c2 • (a * (a * a)) := by
      intro x
      have hxmem : x ∈ Submodule.span K (Set.range (fun i : Fin 3 =>
          aPow a (i.val + 1))) := by
        rw [hspan_top]
        exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := K)
        (v := fun i : Fin 3 => aPow a (i.val + 1))).mp hxmem
      refine ⟨c 0, c 1, c 2, ?_⟩
      have hsum : ∑ i : Fin 3, c i • aPow a (i.val + 1) =
          c 0 • a + c 1 • (a * a) + c 2 • (a * (a * a)) := by
        rw [Fin.sum_univ_three]
        have h0 : aPow a ((0 : Fin 3).val + 1) = a := by
          simp only [Fin.val_zero, Nat.zero_add, aPow_one]
        have h1 : aPow a ((1 : Fin 3).val + 1) = a * a := by
          simp only [Fin.val_one]
          change aPow a 2 = a * a
          rfl
        have h2 : aPow a ((2 : Fin 3).val + 1) = a * (a * a) := by
          simp only [Fin.val_two]
          change aPow a 3 = a * (a * a)
          rfl
        rw [h0, h1, h2]
      rw [← hc, hsum]
    have ha4 : a * (a * (a * a)) = 0 := by
      have hzero := aPow_eq_zero_of_pow_eq_bot (K := K) (A := C) (a := a)
        (m := 4) hP4zero_pow (k := 4) (Nat.le_refl 4)
      simpa only [aPow_four] using hzero
    have hP2span : powSubmodule (K := K) (A := C) 2 =
        Submodule.span K {a * a} ⊔ Submodule.span K {a * (a * a)} := by
      have hrel2' := powSubmodule_eq_span_aPow_sup (K := K) (A := C) hcodim ha
        2 (Nat.le_succ 1)
      have hP3' : powSubmodule (K := K) (A := C) 3 =
          Submodule.span K {a * (a * a)} := by
        simpa only [P3] using hP3span
      rw [aPow_two, hP3'] at hrel2'
      exact hrel2'
    have hsingle : ∀ t : C, t ∈ powSubmodule (K := K) (A := C) 2 →
        ∃ x y : C, x * y = t := by
      intro t ht
      have htmem : t ∈ Submodule.span K {a * a} ⊔
          Submodule.span K {a * (a * a)} := by
        rw [← hP2span]
        exact ht
      rcases Submodule.mem_sup.mp htmem with ⟨u, hu, v, hv, huv⟩
      rw [Submodule.mem_span_singleton] at hu hv
      obtain ⟨c, hcu⟩ := hu
      obtain ⟨d, hdv⟩ := hv
      refine ⟨a, c • a + d • (a * a), ?_⟩
      calc
        a * (c • a + d • (a * a)) = c • (a * a) + d • (a * (a * a)) := by
          rw [mul_add, mul_smul_comm, mul_smul_comm]
        _ = u + v := by rw [← hcu, ← hdv]
        _ = t := huv
    exact ⟨a, hli, hspan, ha4, hsingle⟩

end NilpotentCornerBasics

end Zpd.MinimalF
