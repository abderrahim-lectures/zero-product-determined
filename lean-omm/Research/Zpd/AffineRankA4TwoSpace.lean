import Research.Zpd.AffineRankA4Fibre

/-!
# Rank-one two-space lemma for `zpd-affine-rank-a4.tex`

This module proves Lemma `lem:rank-one-two-space` over an arbitrary field:
if a two-dimensional space `U ⊆ M_{4×2}(K)` meets `P_u = {a uᵀ}` for every
line `[u] ∈ P¹(K)`, then `U = {a₀ uᵀ : u ∈ K²}` for some nonzero `a₀ ∈ K⁴`.

The proof selects nonzero matrices `A,B ∈ U` lying over the two coordinate
lines `e₁` and `e₀`, shows they are independent (hence a basis of the
2-dimensional space `U`), and uses the diagonal line `(1,1)` to prove their
left factors proportional.  No algebraic closure or cardinality assumption
beyond `Field K` is needed.
-/

open scoped BigOperators Matrix
open ZpdAffineRankA4

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zpd.A4Paper

variable {K : Type*} [Field K]

abbrev Mat42 (K : Type*) := Matrix (Fin 4) (Fin 2) K

/-- The standard basis vectors of `K^2`. -/
noncomputable def e2 (j : Fin 2) : Fin 2 → K := Pi.single j 1

lemma e2_ne_zero (j : Fin 2) : e2 (K := K) j ≠ 0 := by
  intro h
  have hval := congrFun h j
  simp [e2] at hval

lemma e2_zero_one : e2 (K := K) 0 1 = 0 := by simp [e2]
lemma e2_one_zero : e2 (K := K) 1 0 = 0 := by simp [e2]

/-- Lemma `lem:rank-one-two-space`. -/
theorem rank_one_two_space
    (U : Submodule K (Mat42 K))
    (hdim : Module.finrank K U = 2)
    (hhit : ∀ u : Fin 2 → K, u ≠ 0 →
      ∃ a : Fin 4 → K, a ≠ 0 ∧ outer a u ∈ U) :
    ∃ a0 : Fin 4 → K, a0 ≠ 0 ∧ ∀ M : Mat42 K,
      M ∈ U ↔ ∃ u : Fin 2 → K, M = outer a0 u := by
  classical
  -- Nonzero matrices in `U` from the two coordinate lines.
  obtain ⟨a, ha_ne, hA_mem⟩ := hhit (e2 (K := K) 1) (e2_ne_zero 1)
  obtain ⟨b, hb_ne, hB_mem⟩ := hhit (e2 (K := K) 0) (e2_ne_zero 0)
  let A : Mat42 K := outer a (e2 (K := K) 1)
  let B : Mat42 K := outer b (e2 (K := K) 0)
  have hAeq : A = outer a (e2 (K := K) 1) := rfl
  have hBeq : B = outer b (e2 (K := K) 0) := rfl
  -- Columns of A and B.
  have hA0 : ∀ i : Fin 4, A i 0 = 0 := by
    intro i; simp [A, outer_apply, e2]
  have hA1 : ∀ i : Fin 4, A i 1 = a i := by
    intro i; simp [A, outer_apply, e2]
  have hB0 : ∀ i : Fin 4, B i 0 = b i := by
    intro i; simp [B, outer_apply, e2]
  have hB1 : ∀ i : Fin 4, B i 1 = 0 := by
    intro i; simp [B, outer_apply, e2]
  -- `A` and `B` are linearly independent.
  have hAB_ind : ∀ l m : K, l • A + m • B = 0 → l = 0 ∧ m = 0 := by
    intro l m hlm
    obtain ⟨i, hbi⟩ := exists_coord_ne_zero hb_ne
    have hcol0 : m * b i = 0 := by
      have hv := congrFun (congrFun hlm i) 0
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA0 i, hB0 i] using hv
    have hm : m = 0 := (mul_eq_zero.mp hcol0).resolve_right hbi
    obtain ⟨j, haj⟩ := exists_coord_ne_zero ha_ne
    have hcol1 : l * a j = 0 := by
      have hv := congrFun (congrFun hlm j) 1
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA1 j, hB1 j, hm] using hv
    have hl : l = 0 := (mul_eq_zero.mp hcol1).resolve_right haj
    exact ⟨hl, hm⟩
  -- Every element of `U` is a linear combination of `A` and `B`.
  have hexpr : ∀ M : Mat42 K, M ∈ U → ∃ l m : K, M = l • A + m • B := by
    let v : Fin 2 → U := ![⟨A, hA_mem⟩, ⟨B, hB_mem⟩]
    have hv_ind : LinearIndependent K v := by
      rw [linearIndependent_fin2]
      constructor
      · intro h0
        have hco := congrArg (fun x : U => (x : Mat42 K)) h0
        have hBzero : B = 0 := by simpa [v] using hco
        have h := hAB_ind 0 1 (by simp [hBzero])
        exact one_ne_zero h.2
      · intro l hl
        have hco := congrArg (fun x : U => (x : Mat42 K)) hl
        have hrel : (1 : K) • A + (-l) • B = 0 := by
          have hAeq' : l • B = A := by simpa [v] using hco
          rw [one_smul]
          calc
            A + (-l) • B = l • B + (-l) • B := by rw [hAeq']
            _ = (l + -l) • B := by rw [add_smul]
            _ = 0 := by simp
        have h := hAB_ind 1 (-l) hrel
        exact one_ne_zero h.1
    have hcard : Fintype.card (Fin 2) = Module.finrank K U := by
      simp [hdim]
    have hspan := hv_ind.span_eq_top_of_card_eq_finrank' (K := K) (V := U) (b := v) hcard
    intro M hM
    let x : U := ⟨M, hM⟩
    have hxmem : x ∈ Submodule.span K (Set.range v) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hxmem
    refine ⟨c 0, c 1, ?_⟩
    have hc' := congrArg (fun y : U => (y : Mat42 K)) hc
    simpa [v, Fin.sum_univ_two, Matrix.add_apply] using hc'.symm
  -- Use the diagonal line `(1,1)`.
  let u11 : Fin 2 → K := fun j => 1
  have hu11_ne : u11 ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [u11] at this
  obtain ⟨c, hc_ne, hC_mem⟩ := hhit u11 hu11_ne
  let C : Mat42 K := outer c u11
  obtain ⟨l, m, hC_eq⟩ := hexpr C hC_mem
  -- Compare columns at `(1,1)` to get `m • b = l • a` and `l,m ≠ 0`.
  have hcol0 : ∀ i : Fin 4, c i = m * b i := by
    intro i
    have hv := congrFun (congrFun hC_eq i) 0
    simpa [C, u11, outer_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hA0 i, hB0 i] using hv
  have hcol1 : ∀ i : Fin 4, c i = l * a i := by
    intro i
    have hv := congrFun (congrFun hC_eq i) 1
    simpa [C, u11, outer_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hA1 i, hB1 i] using hv
  have hcl_ne : c ≠ 0 := hc_ne
  obtain ⟨i0, hci0⟩ := exists_coord_ne_zero hcl_ne
  have hm_ne : m ≠ 0 := by
    intro hm0
    apply hci0
    rw [hcol0 i0, hm0, zero_mul]
  have hl_ne : l ≠ 0 := by
    intro hl0
    apply hci0
    rw [hcol1 i0, hl0, zero_mul]
  have hba : b = (l / m) • a := by
    funext i
    have h1 := hcol0 i
    have h2 := hcol1 i
    -- c i = m*b_i = l*a_i
    have hrel : m * b i = l * a i := by rw [← h1, h2]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      b i = m⁻¹ * (m * b i) := by field_simp [hm_ne]
      _ = m⁻¹ * (l * a i) := by rw [hrel]
      _ = (l / m) * a i := by field_simp [hm_ne]
  -- Provide `a0 = a` and the equivalence.
  refine ⟨a, ha_ne, ?_⟩
  intro M
  constructor
  · intro hM
    obtain ⟨l', m', hMeq⟩ := hexpr M hM
    refine ⟨fun j => if j = 0 then m' * (l / m) else l', ?_⟩
    rw [hMeq]
    ext i j
    fin_cases j
    · -- column 0
      simp [outer_apply, hA0 i, hB0 i, hba, hB0]
      ring
    · -- column 1
      simp [outer_apply, hA1 i, hB1 i, hba]
      ring
  · rintro ⟨u, rfl⟩
    -- express `outer a u` as a combination of `A` and `B`
    have hcoef : outer a u = (u 1) • A + (u 0 / (l / m)) • B := by
      ext i j
      fin_cases j
      · simp [outer_apply, hA0 i, hB0 i, hba]
        field_simp [hl_ne, hm_ne]
      · simp [outer_apply, hA1 i, hB1 i, hba]
        ring
    rw [hcoef]
    exact U.add_mem (U.smul_mem _ hA_mem) (U.smul_mem _ hB_mem)

end Zpd.A4Paper
