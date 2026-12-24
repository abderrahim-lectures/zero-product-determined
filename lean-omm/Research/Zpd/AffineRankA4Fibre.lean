import Research.Zpd.AffineRankA4

/-!
# General rank-one fibre lemma for `zpd-affine-rank-a4.tex`

This module proves Lemma `lem:rank-one-fibre` of
`papers/zpd-affine-rank-a4.tex`: if `l₁, l₂` are independent linear forms on
`M_{7×m}(K)` (`m ≥ 1`), then the map `B ↦ (l₁ B, l₂ B)` sends the rank-one
matrices of `M_{7×m}(K)` onto `K²`, over an arbitrary field `K`.

The proof reduces the statement to the pairing lemma `pairing_surj` for two
independent linear maps `K^m → K^7`: either some vector has independent
images (then a `2 × 2` minor is nonzero and linear equations give the
required `u`), or all pairs of images are dependent, in which case they lie in
a common image line.  The common-line case uses only linear dependence and
spans in `K^7`; no cardinality or characteristic hypothesis is needed.
-/

open scoped BigOperators Matrix
open ZpdAffineRankA4

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zpd.A4Paper

variable {K : Type*} [Field K]

/-- Dot product of two coordinate vectors. -/
def dot {n : ℕ} (u x : Fin n → K) : K :=
  ∑ i : Fin n, u i * x i

@[simp] lemma dot_zero_left {n : ℕ} (x : Fin n → K) :
    dot (0 : Fin n → K) x = 0 := by simp [dot]

@[simp] lemma dot_zero_right {n : ℕ} (u : Fin n → K) :
    dot u (0 : Fin n → K) = 0 := by simp [dot]

lemma dot_add_left {n : ℕ} (u u' x : Fin n → K) :
    dot (u + u') x = dot u x + dot u' x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {n : ℕ} (u x x' : Fin n → K) :
    dot u (x + x') = dot u x + dot u x' := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_smul_left {n : ℕ} (c : K) (u x : Fin n → K) :
    dot (c • u) x = c * dot u x := by
  simp [dot, Finset.mul_sum, mul_assoc]

lemma dot_smul_right {n : ℕ} (c : K) (u x : Fin n → K) :
    dot u (c • x) = c * dot u x := by
  simp [dot, Finset.mul_sum, mul_assoc, mul_left_comm]

lemma dot_comm {n : ℕ} (u x : Fin n → K) : dot u x = dot x u := by
  simp [dot, mul_comm]

lemma dot_single_left {n : ℕ} (r : Fin n) (a : K) (x : Fin n → K) :
    dot (Pi.single r a) x = a * x r := by
  rw [dot, Finset.sum_eq_single r]
  · simp
  · intro i _ hi
    simp [Pi.single_apply, hi]
  · intro h
    simp at h

lemma dot_single_right {n : ℕ} (r : Fin n) (a : K) (u : Fin n → K) :
    dot u (Pi.single r a) = u r * a := by
  rw [dot_comm, dot_single_left, mul_comm]

/-- If two vectors in `K^n` are linearly independent, some `2 × 2` minor is
nonzero. -/
lemma exists_minor_ne_zero {n : ℕ} (x y : Fin n → K)
    (hind : ∀ a b : K, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    ∃ r s : Fin n, x r * y s - x s * y r ≠ 0 := by
  by_contra h
  push Not at h
  -- x is nonzero
  have hx : x ≠ 0 := by
    intro hx0
    have := hind 1 0 (by simp [hx0])
    exact one_ne_zero this.1
  obtain ⟨r0, hr0⟩ : ∃ r0, x r0 ≠ 0 := by
    by_contra hr
    push Not at hr
    exact hx (funext hr)
  let c : K := y r0 / x r0
  have hy : y = c • x := by
    funext s
    have hdet := h r0 s
    have hs : x r0 * y s = x s * y r0 := sub_eq_zero.mp hdet
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      y s = (x r0)⁻¹ * (x r0 * y s) := by field_simp
      _ = (x r0)⁻¹ * (x s * y r0) := by rw [hs]
      _ = (y r0 / x r0) * x s := by field_simp [hr0]
  have hrel : (-c) • x + (1 : K) • y = 0 := by
    rw [hy]
    simp [neg_smul, one_smul, add_comm]
  have hh := hind (-c) 1 hrel
  exact one_ne_zero hh.2

/-- Given two independent vectors `x,y` and a minor with nonzero determinant,
every pair `(c1,c2)` is realized by dot products with some vector `u`. -/
lemma exists_dot_pair_of_minor {n : ℕ} (x y : Fin n → K) (r s : Fin n)
    (hD : x r * y s - x s * y r ≠ 0) (c1 c2 : K) :
    ∃ u : Fin n → K, dot u x = c1 ∧ dot u y = c2 ∧
      ((c1 ≠ 0 ∨ c2 ≠ 0) → u ≠ 0) := by
  have hrs : r ≠ s := by
    intro h
    subst s
    exact hD (by ring)
  have hD' : y s * x r - x s * y r ≠ 0 := by
    intro h
    exact hD (by rw [mul_comm (x r) (y s)]; exact h)
  let D : K := y s * x r - x s * y r
  let ur : K := (c1 * y s - c2 * x s) / D
  let us : K := (x r * c2 - y r * c1) / D
  have hsumx : dot (Pi.single r ur + Pi.single s us) x = ur * x r + us * x s := by
    rw [dot_add_left, dot_single_left, dot_single_left]
  have hsumy : dot (Pi.single r ur + Pi.single s us) y = ur * y r + us * y s := by
    rw [dot_add_left, dot_single_left, dot_single_left]
  have hcalcx : ur * x r + us * x s = c1 := by
    simp only [ur, us, D]
    field_simp [hD']
    ring
  have hcalcy : ur * y r + us * y s = c2 := by
    simp only [ur, us, D]
    field_simp [hD']
    ring
  refine ⟨Pi.single r ur + Pi.single s us, ?_, ?_, ?_⟩
  · rw [hsumx, hcalcx]
  · rw [hsumy, hcalcy]
  · intro hc hu
    have h1 : dot (0 : Fin n → K) x = c1 := by
      rw [← hu, hsumx, hcalcx]
    have h2 : dot (0 : Fin n → K) y = c2 := by
      rw [← hu, hsumy, hcalcy]
    have h10 : c1 = 0 := by simpa using h1.symm
    have h20 : c2 = 0 := by simpa using h2.symm
    rcases hc with hc1 | hc2
    · exact hc1 h10
    · exact hc2 h20

/-- If `n ≥ 3`, there is a nonzero vector orthogonal to two independent vectors. -/
lemma exists_dot_pair_zero_of_minor {n : ℕ} (x y : Fin n → K) (r s k : Fin n)
    (hD : x r * y s - x s * y r ≠ 0) (hk : k ≠ r ∧ k ≠ s) :
    ∃ u : Fin n → K, u ≠ 0 ∧ dot u x = 0 ∧ dot u y = 0 := by
  have hrs : r ≠ s := by
    intro h; subst s; exact hD (by ring)
  have hD' : y s * x r - x s * y r ≠ 0 := by
    intro h
    exact hD (by rw [mul_comm (x r) (y s)]; exact h)
  let D : K := y s * x r - x s * y r
  let ur : K := (y k * x s - x k * y s) / D
  let us : K := (y r * x k - x r * y k) / D
  let u : Fin n → K := Pi.single r ur + Pi.single s us + Pi.single k 1
  have hsumx : dot u x = ur * x r + us * x s + x k := by
    simp only [u]
    rw [dot_add_left, dot_add_left, dot_single_left, dot_single_left, dot_single_left,
      one_mul]
  have hsumy : dot u y = ur * y r + us * y s + y k := by
    simp only [u]
    rw [dot_add_left, dot_add_left, dot_single_left, dot_single_left, dot_single_left,
      one_mul]
  have hcalcx : ur * x r + us * x s + x k = 0 := by
    simp only [ur, us, D]
    field_simp [hD']
    ring
  have hcalcy : ur * y r + us * y s + y k = 0 := by
    simp only [ur, us, D]
    field_simp [hD']
    ring
  refine ⟨u, ?_, ?_, ?_⟩
  · intro hu
    have hval := congrFun hu k
    have h1 : u k = 1 := by
      simp [u, Pi.single_apply, hk.1, hk.2]
    rw [h1] at hval
    exact one_ne_zero hval
  · rw [hsumx, hcalcx]
  · rw [hsumy, hcalcy]

/-- Expansion of a coordinate vector in the standard basis. -/
lemma eq_sum_single {n : ℕ} (v : Fin n → K) :
    v = ∑ j : Fin n, v j • (Pi.single j (1 : K) : Fin n → K) := by
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro hi
    simp at hi

/-- `dot` with a linear combination of standard basis vectors. -/
lemma dot_eq_sum_single {n : ℕ} (u : Fin n → K) (x : Fin n → K) :
    dot u x = ∑ j : Fin n, u j * x j := rfl

/-- Existence of a third index in `Fin n` when `n ≥ 3`. -/
lemma exists_ne_two {n : ℕ} (hn : 3 ≤ n) (r s : Fin n) :
    ∃ k : Fin n, k ≠ r ∧ k ≠ s := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ ({r, s} : Finset (Fin n)) := by
    intro k hk
    by_cases hkr : k = r
    · simp [hkr]
    · have hks : k = s := h k hkr
      simp [hks]
  have h1 := Finset.card_le_card hsub
  have h2 : ({r, s} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  have h3 : (Finset.univ : Finset (Fin n)).card = n := by simp
  omega

/-- If `f₁,f₂` are independent linear forms on `K^m`, then the map
`v ↦ (f₁ v, f₂ v)` is surjective; moreover a nonzero target has a nonzero
preimage. -/
lemma linear_forms_surj {m : ℕ} (f1 f2 : (Fin m → K) →ₗ[K] K)
    (hind : ∀ a b : K, a • f1 + b • f2 = 0 → a = 0 ∧ b = 0)
    (c1 c2 : K) :
    ∃ v : Fin m → K, f1 v = c1 ∧ f2 v = c2 ∧
      ((c1 ≠ 0 ∨ c2 ≠ 0) → v ≠ 0) := by
  let x : Fin m → K := fun j => f1 (Pi.single j 1)
  let y : Fin m → K := fun j => f2 (Pi.single j 1)
  have hf1 : ∀ v : Fin m → K, f1 v = dot v x := by
    intro v
    calc
      f1 v = f1 (∑ j : Fin m, v j • (Pi.single j (1 : K) : Fin m → K)) := by
        rw [← eq_sum_single v]
      _ = ∑ j : Fin m, v j • f1 (Pi.single j (1 : K)) := by rw [map_sum]; simp [map_smul]
      _ = dot v x := by simp [dot, x, smul_eq_mul]
  have hf2 : ∀ v : Fin m → K, f2 v = dot v y := by
    intro v
    calc
      f2 v = f2 (∑ j : Fin m, v j • (Pi.single j (1 : K) : Fin m → K)) := by
        rw [← eq_sum_single v]
      _ = ∑ j : Fin m, v j • f2 (Pi.single j (1 : K)) := by rw [map_sum]; simp [map_smul]
      _ = dot v y := by simp [dot, y, smul_eq_mul]
  have hindxy : ∀ a b : K, a • x + b • y = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hfun : ∀ v : Fin m → K, a * f1 v + b * f2 v = 0 := by
      intro v
      have hdot : dot v (a • x + b • y) = 0 := by rw [hab, dot_zero_right]
      rw [dot_add_right, dot_smul_right, dot_smul_right] at hdot
      rw [hf1 v, hf2 v]
      exact hdot
    have hmap : a • f1 + b • f2 = 0 := by
      apply LinearMap.ext
      intro v
      simpa [smul_eq_mul] using hfun v
    exact hind a b hmap
  obtain ⟨r, s, hD⟩ := exists_minor_ne_zero x y hindxy
  obtain ⟨v, hv1, hv2, hvne⟩ := exists_dot_pair_of_minor x y r s hD c1 c2
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [hf1 v, hv1]
  · rw [hf2 v, hv2]
  · intro hc
    exact hvne hc



/-- A nonzero vector has a nonzero coordinate. -/
lemma exists_coord_ne_zero {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    ∃ i : Fin n, x i ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (funext h)

/-- If `a • x = 0` and `x ≠ 0`, then `a = 0`. -/
lemma smul_eq_zero_of_ne_zero {n : ℕ} {x : Fin n → K} (hx : x ≠ 0)
    {a : K} (h : a • x = 0) : a = 0 := by
  obtain ⟨i, hi⟩ := exists_coord_ne_zero hx
  have hval := congrFun h i
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hval
  exact (mul_eq_zero.mp hval).resolve_right hi

/-- A pair of vectors is dependent iff it admits a nontrivial linear relation. -/
lemma exists_relation_of_not_indep {n : ℕ} {x y : Fin n → K}
    (h : ¬ ∀ a b : K, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    ∃ a b : K, a • x + b • y = 0 ∧ (a ≠ 0 ∨ b ≠ 0) := by
  by_contra hrel
  push Not at hrel
  exact h hrel

/-- A dependent pair with nonzero first vector has second vector proportional to
the first. -/
lemma exists_smul_of_dep_of_ne_zero {n : ℕ} {x y : Fin n → K} (hx : x ≠ 0)
    (h : ∃ a b : K, a • x + b • y = 0 ∧ (a ≠ 0 ∨ b ≠ 0)) :
    ∃ c : K, y = c • x := by
  rcases h with ⟨a, b, hab, hne⟩
  have hb : b ≠ 0 := by
    intro hb0
    have hax : a • x = 0 := by simpa [hb0] using hab
    have ha : a = 0 := smul_eq_zero_of_ne_zero hx hax
    rcases hne with hne' | hne'
    · exact hne' ha
    · exact hne' hb0
  have h1 : b⁻¹ • (a • x + b • y) = 0 := by rw [hab, smul_zero]
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul] at h1
  have hy : y = -((b⁻¹ * a) • x) := eq_neg_of_add_eq_zero_right h1
  refine ⟨-(b⁻¹ * a), ?_⟩
  rw [hy, neg_smul]

/-- A pair with nonzero first vector is independent iff the second is not in
the span of the first. -/
lemma indep_iff_not_mem_span {n : ℕ} {x y : Fin n → K} (hx : x ≠ 0) :
    (∀ a b : K, a • x + b • y = 0 → a = 0 ∧ b = 0) ↔
      y ∉ Submodule.span K ({x} : Set (Fin n → K)) := by
  constructor
  · intro hind hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hrel : (-c) • x + (1 : K) • y = 0 := by
      rw [one_smul, neg_smul, hc, neg_add_cancel]
    have hh := hind (-c) 1 hrel
    exact one_ne_zero hh.2
  · intro hmem a b hab
    by_cases hb : b = 0
    · have hax : a • x = 0 := by simpa [hb] using hab
      have ha := smul_eq_zero_of_ne_zero hx hax
      exact ⟨ha, hb⟩
    · exfalso
      have hy : y = (-(b⁻¹ * a)) • x := by
        have h1 : b⁻¹ • (a • x + b • y) = 0 := by rw [hab, smul_zero]
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul] at h1
        have hy' : y = -((b⁻¹ * a) • x) := eq_neg_of_add_eq_zero_right h1
        rw [hy', neg_smul]
      apply hmem
      rw [Submodule.mem_span_singleton]
      exact ⟨-(b⁻¹ * a), hy.symm⟩

/-- Coefficient comparison for an independent pair. -/
lemma coeff_eq_of_indep {n : ℕ} {x y : Fin n → K}
    (hind : ∀ a b : K, a • x + b • y = 0 → a = 0 ∧ b = 0)
    {a b c d : K} (h : a • x + b • y = c • x + d • y) : a = c ∧ b = d := by
  have rel : (a - c) • x + (b - d) • y =
      (a • x + b • y) - (c • x + d • y) := by
    rw [sub_smul, sub_smul]
    abel
  have hrel : (a - c) • x + (b - d) • y = 0 := by
    rw [rel, h, sub_self]
  have hh := hind (a - c) (b - d) hrel
  constructor
  · exact sub_eq_zero.mp hh.1
  · exact sub_eq_zero.mp hh.2



/-- Independence is symmetric. -/
lemma indep_swap {n : ℕ} {x y : Fin n → K}
    (hind : ∀ a b : K, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    ∀ a b : K, a • y + b • x = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  have h := hind b a (by simpa [add_comm] using hab)
  exact ⟨h.2, h.1⟩

/-- Main pairing lemma for two independent linear maps `K^m → K^7`: every
prescribed pair of dot products is realized with nonzero `v` and `u`. -/
lemma pairing_surj {m : ℕ} (hm : 1 ≤ m)
    (T1 T2 : (Fin m → K) →ₗ[K] (Fin 7 → K))
    (hind : ∀ a b : K, a • T1 + b • T2 = 0 → a = 0 ∧ b = 0)
    (c1 c2 : K) :
    ∃ (v : Fin m → K) (u : Fin 7 → K),
      v ≠ 0 ∧ u ≠ 0 ∧ dot u (T1 v) = c1 ∧ dot u (T2 v) = c2 := by
  classical
  by_cases hcase : ∃ v : Fin m → K,
      ∀ a b : K, a • T1 v + b • T2 v = 0 → a = 0 ∧ b = 0
  · rcases hcase with ⟨v, hv⟩
    have hv0 : v ≠ 0 := by
      intro hvz
      have h := hv 1 0 (by simp [hvz])
      exact one_ne_zero h.1
    obtain ⟨r, s, hD⟩ := exists_minor_ne_zero (T1 v) (T2 v) hv
    by_cases hc : c1 ≠ 0 ∨ c2 ≠ 0
    · obtain ⟨u, hu1, hu2, hune⟩ := exists_dot_pair_of_minor (T1 v) (T2 v) r s hD c1 c2
      exact ⟨v, u, hv0, hune hc, hu1, hu2⟩
    · simp only [not_or, not_not] at hc
      obtain ⟨k, hkr, hks⟩ := exists_ne_two (by norm_num : 3 ≤ 7) r s
      obtain ⟨u, hu, hu1, hu2⟩ :=
        exists_dot_pair_zero_of_minor (T1 v) (T2 v) r s k hD ⟨hkr, hks⟩
      refine ⟨v, u, hv0, hu, ?_, ?_⟩
      · rw [hu1, hc.1]
      · rw [hu2, hc.2]
  · -- Case 2: at every `v`, `T1 v` and `T2 v` are dependent.
    have hrel_at : ∀ v : Fin m → K,
        ∃ a b : K, a • T1 v + b • T2 v = 0 ∧ (a ≠ 0 ∨ b ≠ 0) := by
      intro v
      exact exists_relation_of_not_indep (fun h => hcase ⟨v, h⟩)
    have hT1 : T1 ≠ 0 := by
      intro h0
      have := hind 1 0 (by simp [h0])
      exact one_ne_zero this.1
    obtain ⟨v1, hv1ne⟩ : ∃ v1 : Fin m → K, T1 v1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hT1 (LinearMap.ext h)
    let v0 : Fin 7 → K := T1 v1
    have hv0ne : v0 ≠ 0 := hv1ne
    -- Find the scalar `a0` with `T2 v1 = a0 • v0`.
    obtain ⟨a', b', hrel1, hne1⟩ := hrel_at v1
    obtain ⟨a0, ha0⟩ := exists_smul_of_dep_of_ne_zero hv0ne ⟨a', b', hrel1, hne1⟩
    -- Show that all `T1 v` lie in the line `K v0`.
    have hall : ∀ v : Fin m → K, T1 v ∈ Submodule.span K ({v0} : Set (Fin 7 → K)) := by
      by_contra hnot
      push Not at hnot
      obtain ⟨w, hw⟩ := hnot
      have hv1ind : ∀ a b : K, a • v0 + b • T1 w = 0 → a = 0 ∧ b = 0 :=
        (indep_iff_not_mem_span (K := K) hv0ne).2 hw
      have hTw_ne : T1 w ≠ 0 := by
        intro h0
        exact hw (by rw [h0]; exact Submodule.zero_mem _)
      obtain ⟨a', b', hrelw, hnew⟩ := hrel_at w
      obtain ⟨cW, hcW⟩ := exists_smul_of_dep_of_ne_zero hTw_ne ⟨a', b', hrelw, hnew⟩
      -- Compare at `v1 + w` to pin `cW = a0`.
      have hcw_eq_a0 : cW = a0 := by
        have hT1sum : T1 (v1 + w) = v0 + T1 w := by
          simpa [v0] using map_add T1 v1 w
        have hnonzero1 : T1 (v1 + w) ≠ 0 := by
          intro h0
          have hzero : v0 + T1 w = 0 := by rw [← hT1sum]; exact h0
          have hh := hv1ind 1 1 (by simpa using hzero)
          exact one_ne_zero hh.1
        obtain ⟨a', b', hrelm, hnem⟩ := hrel_at (v1 + w)
        obtain ⟨c1w, hc1w⟩ := exists_smul_of_dep_of_ne_zero hnonzero1 ⟨a', b', hrelm, hnem⟩
        have hT2sum : T2 (v1 + w) = a0 • v0 + cW • T1 w := by
          rw [map_add T2 v1 w, ha0, hcW]
        have heq : a0 • v0 + cW • T1 w = c1w • v0 + c1w • T1 w := by
          rw [← hT2sum, hc1w, hT1sum]
          rw [smul_add]
        obtain ⟨h1, h2⟩ := coeff_eq_of_indep hv1ind heq
        exact h2.trans h1.symm
      -- Now prove `T2 v = a0 • T1 v` for all `v`.
      have hT2eq : T2 = a0 • T1 := by
        apply LinearMap.ext
        intro v
        by_cases hspan : T1 v ∈ Submodule.span K ({v0} : Set (Fin 7 → K))
        · obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hspan
          by_cases hlam0 : lam = 0
          · -- `T1 v = 0`
            have hT1v : T1 v = 0 := by
              rw [← hlam, hlam0, zero_smul]
            -- `T2 v` lies in both `K v0` and `K (T1 w)`, hence is zero.
            have hmem_v0 : T2 v ∈ Submodule.span K ({v0} : Set (Fin 7 → K)) := by
              have hT1sum : T1 (v + v1) = v0 := by
                simp [map_add, v0, hT1v]
              have hnonzero : T1 (v + v1) ≠ 0 := by rw [hT1sum]; exact hv0ne
              obtain ⟨a', b', hrelm, hnem⟩ := hrel_at (v + v1)
              obtain ⟨c, hc⟩ := exists_smul_of_dep_of_ne_zero hnonzero ⟨a', b', hrelm, hnem⟩
              have hT2sum : T2 (v + v1) = T2 v + a0 • v0 := by
                rw [map_add T2 v v1, ha0]
              rw [hT1sum] at hc
              have hrel : T2 v = (c - a0) • v0 := by
                have h1 : T2 v + a0 • v0 = c • v0 := by
                  rw [← hT2sum]; exact hc
                calc
                  T2 v = (T2 v + a0 • v0) - a0 • v0 := by abel
                  _ = c • v0 - a0 • v0 := by rw [h1]
                  _ = (c - a0) • v0 := by rw [sub_smul]
              rw [Submodule.mem_span_singleton]
              exact ⟨c - a0, hrel.symm⟩
            have hmem_w : T2 v ∈ Submodule.span K ({T1 w} : Set (Fin 7 → K)) := by
              have hT1sum : T1 (v + w) = T1 w := by
                simp [map_add, hT1v]
              have hnonzero : T1 (v + w) ≠ 0 := by rw [hT1sum]; exact hTw_ne
              obtain ⟨a', b', hrelm, hnem⟩ := hrel_at (v + w)
              obtain ⟨c, hc⟩ := exists_smul_of_dep_of_ne_zero hnonzero ⟨a', b', hrelm, hnem⟩
              have hT2sum : T2 (v + w) = T2 v + cW • T1 w := by
                rw [map_add T2 v w, hcW]
              rw [hT1sum] at hc
              have hrel : T2 v = (c - cW) • T1 w := by
                have h1 : T2 v + cW • T1 w = c • T1 w := by
                  rw [← hT2sum]; exact hc
                calc
                  T2 v = (T2 v + cW • T1 w) - cW • T1 w := by abel
                  _ = c • T1 w - cW • T1 w := by rw [h1]
                  _ = (c - cW) • T1 w := by rw [sub_smul]
              rw [Submodule.mem_span_singleton]
              exact ⟨c - cW, hrel.symm⟩
            obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem_v0
            obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp hmem_w
            have hzero : α • v0 + (-β) • T1 w = 0 := by
              rw [hα, neg_smul, hβ, add_neg_cancel]
            have hα0 : α = 0 := (hv1ind α (-β) hzero).1
            rw [← hα, hα0, zero_smul]
            simp [hT1v]
          · -- `lam ≠ 0`
            have hT1vne : T1 v ≠ 0 := by
              intro h0
              have hsm : lam • v0 = 0 := by rw [hlam]; exact h0
              exact hlam0 (smul_eq_zero_of_ne_zero hv0ne hsm)
            obtain ⟨a', b', hrelv, hnev⟩ := hrel_at v
            obtain ⟨b, hb⟩ := exists_smul_of_dep_of_ne_zero hT1vne ⟨a', b', hrelv, hnev⟩
            -- Compare at `v + w`.
            have hT1sum : T1 (v + w) = lam • v0 + T1 w := by
              rw [map_add, hlam]
            have hnonzero : T1 (v + w) ≠ 0 := by
              intro h0
              have hzero : lam • v0 + T1 w = 0 := by rw [← hT1sum]; exact h0
              have hh := hv1ind lam 1 (by simpa using hzero)
              exact one_ne_zero hh.2
            obtain ⟨a', b', hrelm, hnem⟩ := hrel_at (v + w)
            obtain ⟨c, hc⟩ := exists_smul_of_dep_of_ne_zero hnonzero ⟨a', b', hrelm, hnem⟩
            have hbv : b • T1 v = (b * lam) • v0 := by
              rw [← hlam, smul_smul]
            have hT2sum : T2 (v + w) = (b * lam) • v0 + cW • T1 w := by
              rw [map_add T2 v w, hb, hcW, ← hlam, smul_smul]
            have heq : (b * lam) • v0 + cW • T1 w = (c * lam) • v0 + c • T1 w := by
              rw [← hT2sum, hc, hT1sum, smul_add, smul_smul]
            obtain ⟨h1, h2⟩ := coeff_eq_of_indep hv1ind heq
            have hb_eq_c : b = c := by
              have : (b - c) * lam = 0 := by
                have := congrArg (fun x => x) h1
                -- h1 : b * lam = c * lam
                calc
                  (b - c) * lam = b * lam - c * lam := by ring
                  _ = 0 := by rw [h1, sub_self]
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hlam0)
            rw [hb, hb_eq_c, ← h2, hcw_eq_a0]
            rfl
        · -- `T1 v ∉ span v0`, so `T1 v` and `v0` are independent.
          have hiv : ∀ a b : K, a • v0 + b • T1 v = 0 → a = 0 ∧ b = 0 :=
            (indep_iff_not_mem_span (K := K) hv0ne).2 hspan
          have hT1vne : T1 v ≠ 0 := by
            intro h0
            exact hspan (by rw [h0]; exact Submodule.zero_mem _)
          obtain ⟨a', b', hrelv, hnev⟩ := hrel_at v
          obtain ⟨b, hb⟩ := exists_smul_of_dep_of_ne_zero hT1vne ⟨a', b', hrelv, hnev⟩
          have hT1sum : T1 (v + v1) = T1 v + v0 := by
            simp [map_add, v0]
          have hnonzero : T1 (v + v1) ≠ 0 := by
            intro h0
            have hzero : T1 v + v0 = 0 := by rw [← hT1sum]; exact h0
            have hh := indep_swap hiv 1 1 (by simpa using hzero)
            exact one_ne_zero hh.1
          obtain ⟨a', b', hrelm, hnem⟩ := hrel_at (v + v1)
          obtain ⟨c, hc⟩ := exists_smul_of_dep_of_ne_zero hnonzero ⟨a', b', hrelm, hnem⟩
          have hT2sum : T2 (v + v1) = b • T1 v + a0 • v0 := by
            rw [map_add T2 v v1, hb, ha0]
          have heq : b • T1 v + a0 • v0 = c • T1 v + c • v0 := by
            rw [← hT2sum, hc, hT1sum, smul_add]
          obtain ⟨h1, h2⟩ := coeff_eq_of_indep (indep_swap hiv) heq
          rw [hb, h1, ← h2]
          rfl
      have hrel : a0 • T1 + (-1 : K) • T2 = 0 := by
        have hsmul : (-1 : K) • (a0 • T1) = -(a0 • T1) := by
          calc
            (-1 : K) • (a0 • T1) = (((-1 : K) * a0)) • T1 := smul_smul (-1) a0 T1
            _ = (-a0) • T1 := by rw [neg_mul, one_mul]
            _ = -(a0 • T1) := neg_smul a0 T1
        rw [hT2eq, hsmul, add_neg_cancel]
      have hcontra := hind a0 (-1) hrel
      exact one_ne_zero (neg_eq_zero.mp hcontra.2)

    -- Use the common line `K v0`: define the two linear forms and solve.
    obtain ⟨r0, hr0⟩ := exists_coord_ne_zero hv0ne
    let inv : K := (v0 r0)⁻¹
    let f1 : (Fin m → K) →ₗ[K] K :=
      { toFun := fun v => T1 v r0 * inv
        map_add' := by
          intro x y
          simp [map_add, add_mul]
        map_smul' := by
          intro c x
          simp [map_smul, smul_eq_mul, mul_assoc] }
    let f2 : (Fin m → K) →ₗ[K] K :=
      { toFun := fun v => T2 v r0 * inv
        map_add' := by
          intro x y
          simp [map_add, add_mul]
        map_smul' := by
          intro c x
          simp [map_smul, smul_eq_mul, mul_assoc] }
    have hmul_inv : v0 r0 * inv = 1 := mul_inv_cancel₀ hr0
    have hT1_form : ∀ v, T1 v = f1 v • v0 := by
      intro v
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hall v)
      have hc_r0 : c * v0 r0 = T1 v r0 := by
        have := congrFun hc r0
        simpa [Pi.smul_apply, smul_eq_mul] using this
      have hcf : c = f1 v := by
        have hf1val : f1 v = T1 v r0 * inv := rfl
        rw [hf1val, ← hc_r0]
        simp only [inv]
        rw [mul_assoc, mul_inv_cancel₀ hr0, mul_one]
      rw [← hc, hcf]
    have hT2_form : ∀ v, T2 v = f2 v • v0 := by
      intro v
      -- `T2 v` is in `K v0`: if `T1 v ≠ 0`, dependence gives it; if `T1 v = 0`, use `v + v1`.
      have hmem : T2 v ∈ Submodule.span K ({v0} : Set (Fin 7 → K)) := by
        by_cases hT1v : T1 v = 0
        · have hT1sum : T1 (v + v1) = v0 := by simp [map_add, v0, hT1v]
          have hnonzero : T1 (v + v1) ≠ 0 := by rw [hT1sum]; exact hv0ne
          obtain ⟨a', b', hrelm, hnem⟩ := hrel_at (v + v1)
          obtain ⟨c, hc⟩ := exists_smul_of_dep_of_ne_zero hnonzero ⟨a', b', hrelm, hnem⟩
          have hT2sum : T2 (v + v1) = T2 v + a0 • v0 := by
            rw [map_add T2 v v1, ha0]
          rw [hT1sum] at hc
          have hrel : T2 v = (c - a0) • v0 := by
            have h1 : T2 v + a0 • v0 = c • v0 := by rw [← hT2sum]; exact hc
            calc
              T2 v = (T2 v + a0 • v0) - a0 • v0 := by abel
              _ = c • v0 - a0 • v0 := by rw [h1]
              _ = (c - a0) • v0 := by rw [sub_smul]
          rw [Submodule.mem_span_singleton]
          exact ⟨c - a0, hrel.symm⟩
        · obtain ⟨a', b', hrelv, hnev⟩ := hrel_at v
          obtain ⟨c, hc⟩ := exists_smul_of_dep_of_ne_zero hT1v ⟨a', b', hrelv, hnev⟩
          obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp (hall v)
          rw [Submodule.mem_span_singleton]
          exact ⟨c * lam, by rw [hc, ← hlam, smul_smul]⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hc_r0 : c * v0 r0 = T2 v r0 := by
        have := congrFun hc r0
        simpa [Pi.smul_apply, smul_eq_mul] using this
      have hcf : c = f2 v := by
        have hf2val : f2 v = T2 v r0 * inv := rfl
        rw [hf2val, ← hc_r0]
        simp only [inv]
        rw [mul_assoc, mul_inv_cancel₀ hr0, mul_one]
      rw [← hc, hcf]
    have hf_ind : ∀ a b : K, a • f1 + b • f2 = 0 → a = 0 ∧ b = 0 := by
      intro a b hfab
      apply hind a b
      apply LinearMap.ext
      intro v
      have hval : a * f1 v + b * f2 v = 0 := by
        have := congrArg (fun L : (Fin m → K) →ₗ[K] K => L v) hfab
        simpa [smul_eq_mul] using this
      calc
        (a • T1 + b • T2) v = a • T1 v + b • T2 v := rfl
        _ = a • (f1 v • v0) + b • (f2 v • v0) := by
          rw [hT1_form v, hT2_form v]
        _ = (a * f1 v + b * f2 v) • v0 := by
          rw [smul_smul, smul_smul, ← add_smul]
        _ = 0 := by rw [hval, zero_smul]
    -- Now solve the prescribed pair.
    by_cases hc : c1 ≠ 0 ∨ c2 ≠ 0
    · obtain ⟨v, hv1, hv2, hvne⟩ := linear_forms_surj f1 f2 hf_ind c1 c2
      have hv : v ≠ 0 := hvne hc
      let u : Fin 7 → K := inv • (Pi.single r0 (1 : K) : Fin 7 → K)
      have hdotu : dot u v0 = 1 := by
        have h1 : dot u v0 = inv * v0 r0 := by
          rw [dot_smul_left, dot_single_left, one_mul]
        rw [h1]
        simp only [inv]
        rw [inv_mul_cancel₀ hr0]
      have hu : u ≠ 0 := by
        intro hu0
        have : dot u v0 = 0 := by rw [hu0, dot_zero_left]
        rw [hdotu] at this
        exact one_ne_zero this
      refine ⟨v, u, hv, hu, ?_, ?_⟩
      · rw [hT1_form v, dot_smul_right, hdotu, mul_one, hv1]
      · rw [hT2_form v, dot_smul_right, hdotu, mul_one, hv2]
    · simp only [not_or, not_not] at hc
      -- zero target: choose any nonzero `v` and a nonzero `u` orthogonal to `v0`.
      let j : Fin m := ⟨0, by omega⟩
      let v : Fin m → K := Pi.single j (1 : K)
      have hv : v ≠ 0 := by
        intro hv0
        have h := congrFun hv0 j
        simp [v] at h
      obtain ⟨k, hkr0, hkk⟩ := exists_ne_two (by norm_num : 3 ≤ 7) r0 r0
      -- `hkk : k ≠ r0`
      let a : K := -(v0 k) * (v0 r0)⁻¹
      let u : Fin 7 → K :=
        (Pi.single r0 a : Fin 7 → K) + (Pi.single k (1 : K) : Fin 7 → K)
      have hdotu : dot u v0 = 0 := by
        have h1 : dot u v0 = a * v0 r0 + v0 k := by
          rw [dot_add_left, dot_single_left, dot_single_left, one_mul]
        rw [h1]
        simp only [a]
        field_simp [hr0]
        ring
      have hu : u ≠ 0 := by
        intro hu0
        have hval := congrFun hu0 k
        have hk1 : (u : Fin 7 → K) k = 1 := by
          simp [u, Pi.single_apply, hkk, hkr0]
        rw [hk1] at hval
        simpa using hval
      refine ⟨v, u, hv, hu, ?_, ?_⟩
      · rw [hT1_form v, dot_smul_right, hdotu, mul_zero, hc.1]
      · rw [hT2_form v, dot_smul_right, hdotu, mul_zero, hc.2]



/-- The linear map `v ↦ outer (Pi.single r 1) v`. -/
noncomputable def colMap {m : ℕ} (r : Fin 7) :
    (Fin m → K) →ₗ[K] Matrix (Fin 7) (Fin m) K where
  toFun v := outer (Pi.single r (1 : K)) v
  map_add' v w := by
    ext i j
    simp [outer_apply, mul_add]
  map_smul' c v := by
    ext i j
    simp [outer_apply]
    ring

/-- The linear map `v ↦ (r ↦ l (outer e_r v))` induced by a linear form `l`
on matrices. -/
noncomputable def precomp (m : ℕ) (l : Matrix (Fin 7) (Fin m) K →ₗ[K] K) :
    (Fin m → K) →ₗ[K] (Fin 7 → K) where
  toFun v r := l (colMap (m := m) r v)
  map_add' v w := by
    funext r
    simp [map_add]
  map_smul' c v := by
    funext r
    simp [map_smul, smul_eq_mul]

/-- Evaluation of `l` on a rank-one outer product in terms of `precomp`. -/
lemma l_outer_eq_dot {m : ℕ} (l : Matrix (Fin 7) (Fin m) K →ₗ[K] K)
    (u : Fin 7 → K) (v : Fin m → K) :
    l (outer u v) = dot u (precomp m l v) := by
  have houter : outer u v =
      ∑ r : Fin 7, u r • outer (Pi.single r (1 : K) : Fin 7 → K) v := by
    ext i j
    simp only [outer_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp [outer_apply]
    · intro r _ hri
      simp [outer_apply, Pi.single_apply, hri]
    · intro hi
      simp at hi
  rw [houter, map_sum]
  simp [precomp, colMap, dot, smul_eq_mul]

/-- A linear form on matrices vanishing on all standard rank-one matrices is
zero. -/
lemma linear_form_eq_zero_of_outer_single {m : ℕ}
    {l : Matrix (Fin 7) (Fin m) K →ₗ[K] K}
    (h : ∀ (r : Fin 7) (j : Fin m),
      l (outer (Pi.single r (1 : K) : Fin 7 → K)
          (Pi.single j (1 : K) : Fin m → K)) = 0) : l = 0 := by
  apply LinearMap.ext
  intro M
  have hM : M = ∑ r : Fin 7, ∑ j : Fin m,
      M r j • outer (Pi.single r (1 : K) : Fin 7 → K)
        (Pi.single j (1 : K) : Fin m → K) := by
    ext i j
    simp [outer_apply, Finset.sum_apply, Pi.single_apply, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  rw [hM, map_sum]
  simp [map_sum, map_smul, h]

/-- Independence of `l₁,l₂` passes to `precomp`. -/
lemma precomp_indep {m : ℕ} (l1 l2 : Matrix (Fin 7) (Fin m) K →ₗ[K] K)
    (hind : ∀ a b : K, a • l1 + b • l2 = 0 → a = 0 ∧ b = 0) :
    ∀ a b : K, a • precomp m l1 + b • precomp m l2 = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  apply hind a b
  apply LinearMap.ext
  intro M
  change (a • l1 + b • l2) M = 0
  have heval : ∀ (j : Fin m),
      a • precomp m l1 (Pi.single j (1 : K)) +
        b • precomp m l2 (Pi.single j (1 : K)) = 0 := by
    intro j
    have := congrArg (fun T : (Fin m → K) →ₗ[K] (Fin 7 → K) =>
      T (Pi.single j (1 : K))) hab
    simpa using this
  have hvan : ∀ (r : Fin 7) (j : Fin m),
      a * l1 (outer (Pi.single r (1 : K) : Fin 7 → K)
          (Pi.single j (1 : K) : Fin m → K)) +
        b * l2 (outer (Pi.single r (1 : K) : Fin 7 → K)
          (Pi.single j (1 : K) : Fin m → K)) = 0 := by
    intro r j
    have h1 := l_outer_eq_dot l1 (Pi.single r (1 : K) : Fin 7 → K)
      (Pi.single j (1 : K) : Fin m → K)
    have h2 := l_outer_eq_dot l2 (Pi.single r (1 : K) : Fin 7 → K)
      (Pi.single j (1 : K) : Fin m → K)
    have hev := heval j
    have hdot := congrArg
      (fun x : Fin 7 → K => dot (Pi.single r (1 : K) : Fin 7 → K) x) hev
    simp only [dot_add_right, dot_smul_right, dot_zero_right] at hdot
    -- hdot : a * dot e_r (T1 e_j) + b * dot e_r (T2 e_j) = 0
    simpa [h1, h2, smul_eq_mul] using hdot
  have hM : M = ∑ r : Fin 7, ∑ j : Fin m,
      M r j • outer (Pi.single r (1 : K) : Fin 7 → K)
        (Pi.single j (1 : K) : Fin m → K) := by
    ext i j
    simp [outer_apply, Finset.sum_apply, Pi.single_apply, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  rw [hM]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.add_apply, LinearMap.smul_apply]
  simp [hvan]

/-- Lemma `lem:rank-one-fibre`: the two independent linear forms map the
rank-one matrices of `M_{7×m}(K)` onto `K²`. -/
theorem rank_one_fibre {m : ℕ} (hm : 1 ≤ m)
    (l1 l2 : Matrix (Fin 7) (Fin m) K →ₗ[K] K)
    (hind : ∀ a b : K, a • l1 + b • l2 = 0 → a = 0 ∧ b = 0)
    (c1 c2 : K) :
    ∃ B : Matrix (Fin 7) (Fin m) K,
      Matrix.rank B = 1 ∧ l1 B = c1 ∧ l2 B = c2 := by
  let T1 := precomp m l1
  let T2 := precomp m l2
  have hindT : ∀ a b : K, a • T1 + b • T2 = 0 → a = 0 ∧ b = 0 :=
    precomp_indep l1 l2 hind
  obtain ⟨v, u, hv, hu, h1, h2⟩ := pairing_surj hm T1 T2 hindT c1 c2
  refine ⟨outer u v, ?_, ?_, ?_⟩
  · exact rank_outer_eq_one u v hu hv
  · rw [l_outer_eq_dot l1 u v]
    exact h1
  · rw [l_outer_eq_dot l2 u v]
    exact h2

end Zpd.A4Paper
