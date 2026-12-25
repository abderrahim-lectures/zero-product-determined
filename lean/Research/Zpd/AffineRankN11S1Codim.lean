import Research.Zpd.AffineRankN11NoS1

/-!
# Proof of `S1CodimBound` for `zpd-affine-rank-n11.tex`

This file proves the linear-algebra bound `S1CodimBound` from
`Research.Zpd.AffineRankN11NoS1`: for every nonzero pair of dual vectors
`(lb, lc)` on `F₂⁶`, the subspace
`MSet lb lc = {A ∈ K_nf : lb(col A) = 0, lc(row A) = 0} ⊂ K_nf`
has dimension at most 26 (codimension at least 5 in `K_nf`).

Proof outline:
* `K_nf` is the kernel of `KNfLin : M₆(F₂) → F₂⁵`; its dual annihilator is
  the five-dimensional space
  `V5 = span{I, E02, E15, E14 + E35, E13 + E34 + E45}`.
* The row-boundary map `A ↦ (lb(A.col j))_j` has dual annihilator
  `rowSpace u = {u wᵀ}` with `u = dualVec lb`; the column-boundary map
  `A ↦ (lc(A.row i))_i` has dual annihilator `colSpace v = {z vᵀ}` with
  `v = dualVec lc`.
* Using `(U ⊓ W)ᗮ = Uᗮ + Wᗮ` and `finrank U + finrank Uᗮ = 36`, one obtains
  `dim MSet lb lc = 36 - dim(V5 + rowSpace u + colSpace v)`.
* If both `u,v ≠ 0`, `rowSpace u ⊔ colSpace v` has dimension 11 (their
  intersection is contained in the line spanned by `u vᵀ`), so the sum has
  dimension at least 11 and `dim MSet ≤ 25`.
* If exactly one of `u,v` is nonzero, an explicit entry computation shows
  `dim(V5 ⊓ rowSpace u) ≤ 1` for `u ≠ 0`: the only outer products in `V5`
  are `E02` (for `u = e₀`) and `E15` (for `u = e₁`).  The column statement is
  analogous, with special vectors `e₂` and `e₅`.  Hence the sum has dimension
  at least `5 + 6 - 1 = 10` and `dim MSet ≤ 26`.

The proof is structural and does not use finite enumeration.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdAffineRank
namespace N11

/-- Single-entry matrix `E_{ij}` over `F₂`. -/
def Eij (i j : Fin 6) : Mat6 F2 :=
  fun a b => if a = i ∧ b = j then 1 else 0

/-- The five coefficient matrices of the forms cutting out `K_nf`. -/
def gen5 : Fin 5 → Mat6 F2 :=
  ![1, Eij 0 2, Eij 1 5, Eij 1 4 + Eij 3 5,
    Eij 1 3 + Eij 3 4 + Eij 4 5]

/-- Linear combination of the five generators. -/
def combV5 : (Fin 5 → F2) →ₗ[F2] Mat6 F2 where
  toFun c := ∑ k, c k • gen5 k
  map_add' c d := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    show (∑ k, (a * c k) • gen5 k) = a • (∑ k, c k • gen5 k)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_smul a (c k) (gen5 k)

/-- The five-dimensional coefficient space `V₅ ⊂ M₆(F₂)`. -/
def V5 : Submodule F2 (Mat6 F2) :=
  Submodule.span F2 (Set.range gen5)

lemma mem_V5_iff {F : Mat6 F2} :
    F ∈ V5 ↔ ∃ c : Fin 5 → F2, combV5 c = F := by
  rw [V5, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by simpa [combV5] using hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by simpa [combV5] using hc⟩

lemma combV5_entry (c : Fin 5 → F2) (i j : Fin 6) :
    combV5 c i j =
      c 0 * (if i = j then (1 : F2) else 0) +
      c 1 * (if i = 0 ∧ j = 2 then 1 else 0) +
      c 2 * (if i = 1 ∧ j = 5 then 1 else 0) +
      c 3 * ((if i = 1 ∧ j = 4 then 1 else 0) + (if i = 3 ∧ j = 5 then 1 else 0)) +
      c 4 * ((if i = 1 ∧ j = 3 then 1 else 0) + (if i = 3 ∧ j = 4 then 1 else 0) +
        (if i = 4 ∧ j = 5 then 1 else 0)) := by
  simp [combV5, gen5, Fin.sum_univ_five, Matrix.sum_apply, Matrix.smul_apply, Eij,
    Matrix.one_apply, mul_add, add_mul, Finset.sum_add_distrib]

end N11
end ZpdAffineRank

namespace ZpdAffineRank
namespace N11

lemma combV5_eq_zero_iff {c : Fin 5 → F2} : combV5 c = 0 ↔ c = 0 := by
  constructor
  · intro hc
    have h00 : combV5 c 0 0 = 0 := by rw [hc]; rfl
    have h02 : combV5 c 0 2 = 0 := by rw [hc]; rfl
    have h15 : combV5 c 1 5 = 0 := by rw [hc]; rfl
    have h14 : combV5 c 1 4 = 0 := by rw [hc]; rfl
    have h13 : combV5 c 1 3 = 0 := by rw [hc]; rfl
    rw [combV5_entry] at h00 h02 h15 h14 h13
    simp at h00 h02 h15 h14 h13
    funext k
    fin_cases k <;> simp [h00, h02, h15, h13, h14]
  · rintro rfl
    simp [combV5]

lemma combV5_injective : Function.Injective combV5 := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  exact combV5_eq_zero_iff.mp hc

lemma range_combV5 : LinearMap.range combV5 = V5 := by
  ext F
  rw [mem_V5_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl⟩

lemma finrank_V5 : Module.finrank F2 V5 = 5 := by
  have hker : LinearMap.ker combV5 = ⊥ := LinearMap.ker_eq_bot.mpr combV5_injective
  have h := LinearMap.finrank_range_add_finrank_ker combV5
  rw [range_combV5, hker, finrank_bot, Module.finrank_fin_fun] at h
  simpa using h

lemma traceDotL_Eij (F : Mat6 F2) (i j : Fin 6) :
    traceDotL F (Eij i j) = F i j := by
  change (∑ x : Fin 6, ∑ y : Fin 6, F x y * (if x = i ∧ y = j then (1 : F2) else 0)) = F i j
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [and_self, if_true, mul_one]
    · intro y _ hy
      simp [hy]
    · intro hnot
      simp at hnot
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    simp [hx]
  · intro hnot
    simp at hnot

def traceLin : Mat6 F2 →ₗ[F2] (Mat6 F2 →ₗ[F2] F2) where
  toFun F := traceDotL F
  map_add' F G := by
    ext A
    simp [traceDotL, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a F := by
    ext A
    simp [traceDotL, Matrix.smul_apply, Finset.mul_sum, mul_assoc]

lemma traceLin_injective : Function.Injective traceLin := by
  rw [injective_iff_map_eq_zero]
  intro F hF
  ext i j
  have h := congrArg (fun φ : Mat6 F2 →ₗ[F2] F2 => φ (Eij i j)) hF
  simpa [traceLin, traceDotL_Eij] using h

lemma traceDotL_comm (F A : Mat6 F2) : traceDotL F A = traceDotL A F := by
  change (∑ i : Fin 6, ∑ j : Fin 6, F i j * A i j) = ∑ i : Fin 6, ∑ j : Fin 6, A i j * F i j
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

noncomputable def traceEquiv : Mat6 F2 ≃ₗ[F2] Module.Dual F2 (Mat6 F2) :=
  traceLin.linearEquivOfInjective traceLin_injective
    (by rw [Subspace.dual_finrank_eq])

end N11
end ZpdAffineRank

namespace ZpdAffineRank
namespace N11

lemma KNfLin_apply_eq_trace (A : Mat6 F2) (k : Fin 5) :
    KNfLin (K := F2) A k = traceDotL (gen5 k) A := by
  fin_cases k <;>
    simp [KNfLin, gen5, traceDotL, Eij, Matrix.one_apply, Fin.sum_univ_six]

lemma traceEquiv_apply (F : Mat6 F2) : traceEquiv F = traceDotL F := rfl

lemma traceEquiv_apply_apply (F A : Mat6 F2) :
    (traceEquiv F : Mat6 F2 →ₗ[F2] F2) A = traceDotL F A := rfl

lemma traceDotL_combV5 (c : Fin 5 → F2) (A : Mat6 F2) :
    traceDotL (combV5 c) A = ∑ k, c k * traceDotL (gen5 k) A := by
  change traceLin (combV5 c) A = _
  rw [show combV5 c = ∑ k, c k • gen5 k from rfl]
  rw [map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, LinearMap.smul_apply]
  rfl

lemma map_trace_V5_le :
    V5.map traceEquiv.toLinearMap ≤ (KNf F2).dualAnnihilator := by
  intro φ hφ
  rcases Submodule.mem_map.mp hφ with ⟨F, hF, rfl⟩
  rw [Submodule.mem_dualAnnihilator]
  intro A hA
  have hlin : KNfLin (K := F2) A = 0 := by
    have hmem : A ∈ LinearMap.ker (KNfLin (K := F2)) := by
      rwa [ker_KNfLin]
    exact LinearMap.mem_ker.mp hmem
  rcases mem_V5_iff.mp hF with ⟨c, rfl⟩
  change traceDotL (combV5 c) A = 0
  rw [traceDotL_combV5]
  apply Finset.sum_eq_zero
  intro k _
  have hk : traceDotL (gen5 k) A = 0 := by
    rw [← KNfLin_apply_eq_trace A k]
    exact congrFun hlin k
  rw [hk, mul_zero]

lemma finrank_KNf_dualAnnihilator : Module.finrank F2 (KNf F2).dualAnnihilator = 5 := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (KNf F2)
  rw [finrank_KNf, finrank_mat6] at h
  linarith

lemma KNf_dualAnnihilator_eq :
    (KNf F2).dualAnnihilator = V5.map traceEquiv.toLinearMap := by
  refine (Submodule.eq_of_le_of_finrank_eq map_trace_V5_le ?_).symm
  rw [LinearEquiv.finrank_map_eq, finrank_V5, finrank_KNf_dualAnnihilator]

end N11
end ZpdAffineRank

namespace ZpdAffineRank
namespace N11

def basisVec (i : Fin 6) : Fin 6 → F2 := fun j => if j = i then 1 else 0

def outerRow (u w : Fin 6 → F2) : Mat6 F2 := fun i j => u i * w j

def outerCol (v z : Fin 6 → F2) : Mat6 F2 := fun i j => z i * v j

lemma f2_eq_one_of_ne_zero {a : F2} (ha : a ≠ 0) : a = 1 := by
  rcases f2_eq_zero_or_one a with h | h
  · exact absurd h ha
  · exact h

lemma f2_mul_eq_one {a b : F2} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hb : b ≠ 0 := right_ne_zero_of_mul_eq_one h
  exact ⟨f2_eq_one_of_ne_zero ha, f2_eq_one_of_ne_zero hb⟩

@[simp] lemma combV5_00 (c : Fin 5 → F2) : combV5 c 0 0 = c 0 := by
  rw [combV5_entry]; simp
@[simp] lemma combV5_02 (c : Fin 5 → F2) : combV5 c 0 2 = c 1 := by
  rw [combV5_entry]; simp
@[simp] lemma combV5_15 (c : Fin 5 → F2) : combV5 c 1 5 = c 2 := by
  rw [combV5_entry]; simp
@[simp] lemma combV5_14 (c : Fin 5 → F2) : combV5 c 1 4 = c 3 := by
  rw [combV5_entry]; simp
@[simp] lemma combV5_13 (c : Fin 5 → F2) : combV5 c 1 3 = c 4 := by
  rw [combV5_entry]; simp
@[simp] lemma combV5_55 (c : Fin 5 → F2) : combV5 c 5 5 = c 0 := by
  rw [combV5_entry]; simp
@[simp] lemma combV5_05 (c : Fin 5 → F2) : combV5 c 0 5 = 0 := by
  rw [combV5_entry]; simp
@[simp] lemma combV5_45 (c : Fin 5 → F2) : combV5 c 4 5 = c 4 := by
  rw [combV5_entry]; simp
@[simp] lemma combV5_35 (c : Fin 5 → F2) : combV5 c 3 5 = c 3 := by
  rw [combV5_entry]; simp
@[simp] lemma combV5_43 (c : Fin 5 → F2) : combV5 c 4 3 = 0 := by
  rw [combV5_entry]; simp
@[simp] lemma combV5_34 (c : Fin 5 → F2) : combV5 c 3 4 = c 4 := by
  rw [combV5_entry]; simp

lemma outer_mem_V5_row {u w : Fin 6 → F2} (hu : u ≠ 0) (hw : w ≠ 0)
    (hF : outerRow u w ∈ V5) :
    (u = basisVec 0 ∧ w = basisVec 2) ∨ (u = basisVec 1 ∧ w = basisVec 5) := by
  rcases mem_V5_iff.mp hF with ⟨c, hc⟩
  have hrow : ∀ i j, combV5 c i j = u i * w j := by
    intro i j
    rw [hc]
    rfl
  have hc0 : c 0 = 0 := by
    by_cases h0 : c 0 = 0
    · exact h0
    · have hc0one : c 0 = 1 := f2_eq_one_of_ne_zero h0
      have h00 : u 0 * w 0 = 1 := by
        rw [← hrow 0 0, combV5_00, hc0one]
      have h55 : u 5 * w 5 = 1 := by
        rw [← hrow 5 5, combV5_55, hc0one]
      have h05 : u 0 * w 5 = 0 := by
        rw [← hrow 0 5, combV5_05]
      obtain ⟨hu0, hw0⟩ := f2_mul_eq_one h00
      obtain ⟨hu5, hw5⟩ := f2_mul_eq_one h55
      rw [hu0, hw5, one_mul] at h05
      exact absurd h05 (by norm_num)
  by_cases hc1 : c 1 = 0
  · by_cases hc4 : c 4 = 0
    · by_cases hc3 : c 3 = 0
      · -- only c 2 may be nonzero
        have hc2ne : c 2 ≠ 0 := by
          intro h2
          have hczero : c = 0 := by
            funext k
            fin_cases k <;> simp [hc0, hc1, h2, hc3, hc4]
          have hFzero : outerRow u w = 0 := by
            rw [← hc, hczero]
            simp [combV5]
          apply hu
          funext i
          have hrowzero : ∀ j, u i * w j = 0 := by
            intro j
            have := congrFun (congrFun hFzero i) j
            simpa [outerRow] using this
          by_cases hi : u i = 0
          · exact hi
          · exfalso
            obtain ⟨j0, hj0⟩ : ∃ j0, w j0 ≠ 0 := by
              by_contra h
              apply hw
              funext j
              by_contra hwj
              exact h ⟨j, hwj⟩
            have := hrowzero j0
            rw [mul_eq_zero] at this
            rcases this with h | h
            · exact hi h
            · exact hj0 h
        have hc2 : c 2 = 1 := f2_eq_one_of_ne_zero hc2ne
        have hcomb : combV5 c = Eij 1 5 := by
          simp [combV5, Fin.sum_univ_five, hc0, hc1, hc2, hc3, hc4, gen5]
        have hF15 : outerRow u w = Eij 1 5 := by
          rw [← hc, hcomb]
        have h15 : u 1 * w 5 = 1 := by
          have := congrFun (congrFun hF15 1) 5
          simpa [outerRow, Eij] using this
        obtain ⟨hu1, hw5⟩ := f2_mul_eq_one h15
        have hu_eq : u = basisVec 1 := by
          funext i
          fin_cases i
          · have h0 : u 0 * w 5 = 0 := by
              have h0 := congrFun (congrFun hF15 0) 5
              simpa [outerRow, Eij] using h0
            rw [hw5, mul_one] at h0
            simp [basisVec, h0]
          · simp [basisVec, hu1]
          · have h2 : u 2 * w 5 = 0 := by
              have h2 := congrFun (congrFun hF15 2) 5
              simpa [outerRow, Eij] using h2
            rw [hw5, mul_one] at h2
            simp [basisVec, h2]
          · have h3 : u 3 * w 5 = 0 := by
              have h3 := congrFun (congrFun hF15 3) 5
              simpa [outerRow, Eij] using h3
            rw [hw5, mul_one] at h3
            simp [basisVec, h3]
          · have h4 : u 4 * w 5 = 0 := by
              have h4 := congrFun (congrFun hF15 4) 5
              simpa [outerRow, Eij] using h4
            rw [hw5, mul_one] at h4
            simp [basisVec, h4]
          · have h5 : u 5 * w 5 = 0 := by
              have h5 := congrFun (congrFun hF15 5) 5
              simpa [outerRow, Eij] using h5
            rw [hw5, mul_one] at h5
            simp [basisVec, h5]
        have hw_eq : w = basisVec 5 := by
          funext j
          fin_cases j
          · have h := congrFun (congrFun hF15 1) 0
            simp [outerRow, Eij, hu1] at h
            simp [basisVec, h]
          · have h := congrFun (congrFun hF15 1) 1
            simp [outerRow, Eij, hu1] at h
            simp [basisVec, h]
          · have h := congrFun (congrFun hF15 1) 2
            simp [outerRow, Eij, hu1] at h
            simp [basisVec, h]
          · have h := congrFun (congrFun hF15 1) 3
            simp [outerRow, Eij, hu1] at h
            simp [basisVec, h]
          · have h := congrFun (congrFun hF15 1) 4
            simp [outerRow, Eij, hu1] at h
            simp [basisVec, h]
          · simp [basisVec, hw5]
        exact Or.inr ⟨hu_eq, hw_eq⟩
      · -- c3 ≠ 0
        have hc3one : c 3 = 1 := f2_eq_one_of_ne_zero hc3
        have h35 : u 3 * w 5 = 1 := by
          rw [← hrow 3 5, combV5_35, hc3one]
        have h14 : u 1 * w 4 = 1 := by
          rw [← hrow 1 4, combV5_14, hc3one]
        obtain ⟨hu3, hw5⟩ := f2_mul_eq_one h35
        obtain ⟨hu1, hw4⟩ := f2_mul_eq_one h14
        have h34 : u 3 * w 4 = 0 := by
          rw [← hrow 3 4, combV5_34, hc4]
        rw [hu3, hw4, one_mul] at h34
        exact absurd h34 (by norm_num)
    · -- c4 ≠ 0
      have hc4one : c 4 = 1 := f2_eq_one_of_ne_zero hc4
      have h45 : u 4 * w 5 = 1 := by
        rw [← hrow 4 5, combV5_45, hc4one]
      have h13 : u 1 * w 3 = 1 := by
        rw [← hrow 1 3, combV5_13, hc4one]
      obtain ⟨hu4, hw5⟩ := f2_mul_eq_one h45
      obtain ⟨hu1, hw3⟩ := f2_mul_eq_one h13
      have h43 : u 4 * w 3 = 0 := by
        rw [← hrow 4 3, combV5_43]
      rw [hu4, hw3, one_mul] at h43
      exact absurd h43 (by norm_num)
  · -- c1 ≠ 0
    have hc1one : c 1 = 1 := f2_eq_one_of_ne_zero hc1
    have h02 : u 0 * w 2 = 1 := by
      rw [← hrow 0 2, combV5_02, hc1one]
    obtain ⟨hu0, hw2⟩ := f2_mul_eq_one h02
    have hw_other : ∀ j : Fin 6, j ≠ 2 → w j = 0 := by
      intro j hj
      have h0j : combV5 c 0 j = 0 := by
        rw [combV5_entry]
        fin_cases j <;> simp [hc0, hc1one] at *
      have huj : u 0 * w j = 0 := by
        rw [← hrow 0 j, h0j]
      rwa [hu0, one_mul] at huj
    have hu_other : ∀ i : Fin 6, i ≠ 0 → u i = 0 := by
      intro i hi
      have hi2 : combV5 c i 2 = 0 := by
        rw [combV5_entry]
        fin_cases i <;> simp [hc0, hc1one] at *
      have hui : u i * w 2 = 0 := by
        rw [← hrow i 2, hi2]
      rwa [hw2, mul_one] at hui
    have hu_eq : u = basisVec 0 := by
      funext i
      fin_cases i
      · simp [basisVec, hu0]
      · simp [basisVec, hu_other 1 (by norm_num)]
      · simp [basisVec, hu_other 2 (by norm_num)]
      · simp [basisVec, hu_other 3 (by norm_num)]
      · simp [basisVec, hu_other 4 (by norm_num)]
      · simp [basisVec, hu_other 5 (by norm_num)]
    have hw_eq : w = basisVec 2 := by
      funext j
      fin_cases j
      · simp [basisVec, hw_other 0 (by norm_num)]
      · simp [basisVec, hw_other 1 (by norm_num)]
      · simp [basisVec, hw2]
      · simp [basisVec, hw_other 3 (by norm_num)]
      · simp [basisVec, hw_other 4 (by norm_num)]
      · simp [basisVec, hw_other 5 (by norm_num)]
    exact Or.inl ⟨hu_eq, hw_eq⟩

end N11
end ZpdAffineRank

namespace ZpdAffineRank
namespace N11

@[simp] lemma combV5_33 (c : Fin 5 → F2) : combV5 c 3 3 = c 0 := by
  rw [combV5_entry]; simp

lemma outer_mem_V5_col {v z : Fin 6 → F2} (hv : v ≠ 0) (hz : z ≠ 0)
    (hF : outerCol v z ∈ V5) :
    (v = basisVec 2 ∧ z = basisVec 0) ∨ (v = basisVec 5 ∧ z = basisVec 1) := by
  rcases mem_V5_iff.mp hF with ⟨c, hc⟩
  have hcol : ∀ i j, combV5 c i j = z i * v j := by
    intro i j
    rw [hc]
    rfl
  have hc0 : c 0 = 0 := by
    by_cases h0 : c 0 = 0
    · exact h0
    · have hc0one : c 0 = 1 := f2_eq_one_of_ne_zero h0
      have h00 : z 0 * v 0 = 1 := by
        rw [← hcol 0 0, combV5_00, hc0one]
      have h55 : z 5 * v 5 = 1 := by
        rw [← hcol 5 5, combV5_55, hc0one]
      have h05 : z 0 * v 5 = 0 := by
        rw [← hcol 0 5, combV5_05]
      obtain ⟨hz0, hv0⟩ := f2_mul_eq_one h00
      obtain ⟨hz5, hv5⟩ := f2_mul_eq_one h55
      rw [hz0, hv5, one_mul] at h05
      exact absurd h05 (by norm_num)
  by_cases hc1 : c 1 = 0
  · by_cases hc4 : c 4 = 0
    · by_cases hc3 : c 3 = 0
      · have hc2ne : c 2 ≠ 0 := by
          intro h2
          have hczero : c = 0 := by
            funext k
            fin_cases k <;> simp [hc0, hc1, h2, hc3, hc4]
          have hFzero : outerCol v z = 0 := by
            rw [← hc, hczero]
            simp [combV5]
          apply hz
          funext i
          have hcolzero : ∀ j, z i * v j = 0 := by
            intro j
            have := congrFun (congrFun hFzero i) j
            simpa [outerCol] using this
          by_cases hi : z i = 0
          · exact hi
          · exfalso
            obtain ⟨j0, hj0⟩ : ∃ j0, v j0 ≠ 0 := by
              by_contra h
              apply hv
              funext j
              by_contra hvj
              exact h ⟨j, hvj⟩
            have := hcolzero j0
            rw [mul_eq_zero] at this
            rcases this with h | h
            · exact hi h
            · exact hj0 h
        have hc2 : c 2 = 1 := f2_eq_one_of_ne_zero hc2ne
        have hcomb : combV5 c = Eij 1 5 := by
          simp [combV5, Fin.sum_univ_five, hc0, hc1, hc2, hc3, hc4, gen5]
        have hF15 : outerCol v z = Eij 1 5 := by
          rw [← hc, hcomb]
        have h15 : z 1 * v 5 = 1 := by
          have := congrFun (congrFun hF15 1) 5
          simpa [outerCol, Eij] using this
        obtain ⟨hz1, hv5⟩ := f2_mul_eq_one h15
        have hz_eq : z = basisVec 1 := by
          funext i
          fin_cases i
          · have h0 : z 0 * v 5 = 0 := by
              have h0 := congrFun (congrFun hF15 0) 5
              simpa [outerCol, Eij] using h0
            rw [hv5, mul_one] at h0
            simp [basisVec, h0]
          · simp [basisVec, hz1]
          · have h2 : z 2 * v 5 = 0 := by
              have h2 := congrFun (congrFun hF15 2) 5
              simpa [outerCol, Eij] using h2
            rw [hv5, mul_one] at h2
            simp [basisVec, h2]
          · have h3 : z 3 * v 5 = 0 := by
              have h3 := congrFun (congrFun hF15 3) 5
              simpa [outerCol, Eij] using h3
            rw [hv5, mul_one] at h3
            simp [basisVec, h3]
          · have h4 : z 4 * v 5 = 0 := by
              have h4 := congrFun (congrFun hF15 4) 5
              simpa [outerCol, Eij] using h4
            rw [hv5, mul_one] at h4
            simp [basisVec, h4]
          · have h5 : z 5 * v 5 = 0 := by
              have h5 := congrFun (congrFun hF15 5) 5
              simpa [outerCol, Eij] using h5
            rw [hv5, mul_one] at h5
            simp [basisVec, h5]
        have hv_eq : v = basisVec 5 := by
          funext j
          fin_cases j
          · have h := congrFun (congrFun hF15 1) 0
            simp [outerCol, Eij, hz1] at h
            simp [basisVec, h]
          · have h := congrFun (congrFun hF15 1) 1
            simp [outerCol, Eij, hz1] at h
            simp [basisVec, h]
          · have h := congrFun (congrFun hF15 1) 2
            simp [outerCol, Eij, hz1] at h
            simp [basisVec, h]
          · have h := congrFun (congrFun hF15 1) 3
            simp [outerCol, Eij, hz1] at h
            simp [basisVec, h]
          · have h := congrFun (congrFun hF15 1) 4
            simp [outerCol, Eij, hz1] at h
            simp [basisVec, h]
          · simp [basisVec, hv5]
        exact Or.inr ⟨hv_eq, hz_eq⟩
      · have hc3one : c 3 = 1 := f2_eq_one_of_ne_zero hc3
        have h14 : z 1 * v 4 = 1 := by
          rw [← hcol 1 4, combV5_14, hc3one]
        have h35 : z 3 * v 5 = 1 := by
          rw [← hcol 3 5, combV5_35, hc3one]
        obtain ⟨hz1, hv4⟩ := f2_mul_eq_one h14
        obtain ⟨hz3, hv5⟩ := f2_mul_eq_one h35
        have h34 : z 3 * v 4 = 0 := by
          rw [← hcol 3 4, combV5_34, hc4]
        rw [hz3, hv4, one_mul] at h34
        exact absurd h34 (by norm_num)
    · have hc4one : c 4 = 1 := f2_eq_one_of_ne_zero hc4
      have h13 : z 1 * v 3 = 1 := by
        rw [← hcol 1 3, combV5_13, hc4one]
      have h34 : z 3 * v 4 = 1 := by
        rw [← hcol 3 4, combV5_34, hc4one]
      obtain ⟨hz1, hv3⟩ := f2_mul_eq_one h13
      obtain ⟨hz3, hv4⟩ := f2_mul_eq_one h34
      have h33 : z 3 * v 3 = 0 := by
        rw [← hcol 3 3, combV5_33, hc0]
      rw [hz3, hv3, one_mul] at h33
      exact absurd h33 (by norm_num)
  · have hc1one : c 1 = 1 := f2_eq_one_of_ne_zero hc1
    have h02 : z 0 * v 2 = 1 := by
      rw [← hcol 0 2, combV5_02, hc1one]
    obtain ⟨hz0, hv2⟩ := f2_mul_eq_one h02
    have hz_other : ∀ i : Fin 6, i ≠ 0 → z i = 0 := by
      intro i hi
      have hi2 : combV5 c i 2 = 0 := by
        rw [combV5_entry]
        fin_cases i <;> simp [hc0, hc1one] at *
      have hzi : z i * v 2 = 0 := by
        rw [← hcol i 2, hi2]
      rwa [hv2, mul_one] at hzi
    have hv_other : ∀ j : Fin 6, j ≠ 2 → v j = 0 := by
      intro j hj
      have h0j : combV5 c 0 j = 0 := by
        rw [combV5_entry]
        fin_cases j <;> simp [hc0, hc1one] at *
      have hvj : z 0 * v j = 0 := by
        rw [← hcol 0 j, h0j]
      rwa [hz0, one_mul] at hvj
    have hz_eq : z = basisVec 0 := by
      funext i
      fin_cases i
      · simp [basisVec, hz0]
      · simp [basisVec, hz_other 1 (by norm_num)]
      · simp [basisVec, hz_other 2 (by norm_num)]
      · simp [basisVec, hz_other 3 (by norm_num)]
      · simp [basisVec, hz_other 4 (by norm_num)]
      · simp [basisVec, hz_other 5 (by norm_num)]
    have hv_eq : v = basisVec 2 := by
      funext j
      fin_cases j
      · simp [basisVec, hv_other 0 (by norm_num)]
      · simp [basisVec, hv_other 1 (by norm_num)]
      · simp [basisVec, hv2]
      · simp [basisVec, hv_other 3 (by norm_num)]
      · simp [basisVec, hv_other 4 (by norm_num)]
      · simp [basisVec, hv_other 5 (by norm_num)]
    exact Or.inl ⟨hv_eq, hz_eq⟩

end N11
end ZpdAffineRank

namespace ZpdAffineRank
namespace N11

def outerRowLin (u : Fin 6 → F2) : (Fin 6 → F2) →ₗ[F2] Mat6 F2 where
  toFun w := outerRow u w
  map_add' w w' := by
    funext i j
    simp [outerRow, mul_add]
  map_smul' a w := by
    funext i j
    simp [outerRow]
    ring

def outerColLin (v : Fin 6 → F2) : (Fin 6 → F2) →ₗ[F2] Mat6 F2 where
  toFun z := outerCol v z
  map_add' z z' := by
    funext i j
    simp [outerCol, add_mul]
  map_smul' a z := by
    funext i j
    simp [outerCol]
    ring

@[simp] lemma outerRowLin_apply (u w : Fin 6 → F2) :
    outerRowLin u w = outerRow u w := rfl

@[simp] lemma outerColLin_apply (v z : Fin 6 → F2) :
    outerColLin v z = outerCol v z := rfl

def rowSpace (u : Fin 6 → F2) : Submodule F2 (Mat6 F2) :=
  LinearMap.range (outerRowLin u)

def colSpace (v : Fin 6 → F2) : Submodule F2 (Mat6 F2) :=
  LinearMap.range (outerColLin v)

lemma outerRowLin_injective {u : Fin 6 → F2} (hu : u ≠ 0) :
    Function.Injective (outerRowLin u) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  funext j
  by_contra hj
  obtain ⟨i, hui⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    apply hu
    funext i
    by_contra hui
    exact h ⟨i, hui⟩
  have h := congrFun (congrFun hw i) j
  simp [outerRowLin_apply, outerRow] at h
  exact h.elim (fun h0 => hui h0) (fun h0 => hj h0)

lemma outerColLin_injective {v : Fin 6 → F2} (hv : v ≠ 0) :
    Function.Injective (outerColLin v) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  funext i
  by_contra hi
  obtain ⟨j, hvj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    apply hv
    funext j
    by_contra hvj
    exact h ⟨j, hvj⟩
  have h := congrFun (congrFun hz i) j
  simp [outerColLin_apply, outerCol] at h
  exact h.elim (fun h0 => hi h0) (fun h0 => hvj h0)

lemma finrank_rowSpace {u : Fin 6 → F2} (hu : u ≠ 0) :
    Module.finrank F2 (rowSpace u) = 6 := by
  have hker : LinearMap.ker (outerRowLin u) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (outerRowLin_injective hu)
  have h := LinearMap.finrank_range_add_finrank_ker (outerRowLin u)
  rw [hker, finrank_bot, Module.finrank_fin_fun] at h
  have h' : Module.finrank F2 ↥(LinearMap.range (outerRowLin u)) = 6 := by
    simpa using h
  rwa [rowSpace]

lemma finrank_colSpace {v : Fin 6 → F2} (hv : v ≠ 0) :
    Module.finrank F2 (colSpace v) = 6 := by
  have hker : LinearMap.ker (outerColLin v) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (outerColLin_injective hv)
  have h := LinearMap.finrank_range_add_finrank_ker (outerColLin v)
  rw [hker, finrank_bot, Module.finrank_fin_fun] at h
  have h' : Module.finrank F2 ↥(LinearMap.range (outerColLin v)) = 6 := by
    simpa using h
  rwa [colSpace]

lemma finrank_span_singleton_le_one_gen {M : Type*} [AddCommGroup M] [Module F2 M]
    (m : M) : Module.finrank F2 (Submodule.span F2 ({m} : Set M)) ≤ 1 := by
  have hrange : LinearMap.range (LinearMap.toSpanSingleton F2 M m) =
      Submodule.span F2 ({m} : Set M) := by
    ext y
    simp [LinearMap.mem_range, Submodule.mem_span_singleton]
  rw [← hrange]
  calc Module.finrank F2 ↥(LinearMap.range (LinearMap.toSpanSingleton F2 M m))
      ≤ Module.finrank F2 F2 := LinearMap.finrank_range_le _
    _ = 1 := by simp only [Module.finrank_self]

lemma rowSpace_zero : rowSpace (0 : Fin 6 → F2) = ⊥ := by
  apply le_antisymm
  · intro F hF
    rcases LinearMap.mem_range.mp hF with ⟨w, hw⟩
    rw [Submodule.mem_bot]
    rw [← hw, outerRowLin_apply]
    funext i j
    simp [outerRow]
  · intro F hF
    rw [Submodule.mem_bot] at hF
    rw [hF]
    exact Submodule.zero_mem _

lemma colSpace_zero : colSpace (0 : Fin 6 → F2) = ⊥ := by
  apply le_antisymm
  · intro F hF
    rcases LinearMap.mem_range.mp hF with ⟨z, hz⟩
    rw [Submodule.mem_bot]
    rw [← hz, outerColLin_apply]
    funext i j
    simp [outerCol]
  · intro F hF
    rw [Submodule.mem_bot] at hF
    rw [hF]
    exact Submodule.zero_mem _

lemma inter_row_col_le_one {u v : Fin 6 → F2} (hu : u ≠ 0) (hv : v ≠ 0) :
    Module.finrank F2 ↥(rowSpace u ⊓ colSpace v) ≤ 1 := by
  have hle : rowSpace u ⊓ colSpace v ≤
      Submodule.span F2 ({outerRow u v} : Set (Mat6 F2)) := by
    intro F hF
    rcases hF with ⟨hFR, hFC⟩
    rcases LinearMap.mem_range.mp hFR with ⟨w, hw⟩
    rcases LinearMap.mem_range.mp hFC with ⟨z, hz⟩
    rw [← hw]
    have hEq : ∀ i j, u i * w j = z i * v j := by
      intro i j
      have := congrFun (congrFun (hw.trans hz.symm) i) j
      simpa [outerRowLin_apply, outerColLin_apply, outerRow, outerCol] using this
    obtain ⟨i0, hui0⟩ : ∃ i0, u i0 ≠ 0 := by
      by_contra h
      apply hu
      funext i
      by_contra hui
      exact h ⟨i, hui⟩
    have hui0one : u i0 = 1 := f2_eq_one_of_ne_zero hui0
    have hwv : w = z i0 • v := by
      funext j
      have h := hEq i0 j
      rw [hui0one, one_mul] at h
      simpa [Pi.smul_apply, smul_eq_mul] using h
    refine Submodule.mem_span_singleton.mpr ⟨z i0, ?_⟩
    rw [outerRowLin_apply, hwv]
    funext i j
    simp [outerRow, Pi.smul_apply, smul_eq_mul]
    ring
  calc Module.finrank F2 ↥(rowSpace u ⊓ colSpace v)
      ≤ Module.finrank F2 (Submodule.span F2 ({outerRow u v} : Set (Mat6 F2))) :=
        Submodule.finrank_mono hle
    _ ≤ 1 := finrank_span_singleton_le_one_gen (outerRow u v)

def specialRow (u : Fin 6 → F2) : Mat6 F2 :=
  if u = basisVec 0 then Eij 0 2 else if u = basisVec 1 then Eij 1 5 else 0

def specialCol (v : Fin 6 → F2) : Mat6 F2 :=
  if v = basisVec 2 then Eij 0 2 else if v = basisVec 5 then Eij 1 5 else 0

lemma basisVec_one_ne_zero : basisVec (1 : Fin 6) ≠ basisVec 0 := by
  intro h
  have := congrFun h 0
  simp [basisVec] at this

lemma basisVec_five_ne_two : basisVec (5 : Fin 6) ≠ basisVec 2 := by
  intro h
  have := congrFun h 2
  simp [basisVec] at this

lemma outerRow_basisVec_eq_E02 : outerRow (basisVec 0) (basisVec 2) = Eij 0 2 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [outerRow, basisVec, Eij]

lemma outerRow_basisVec_eq_E15 : outerRow (basisVec 1) (basisVec 5) = Eij 1 5 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [outerRow, basisVec, Eij]

lemma outerCol_basisVec_eq_E02 : outerCol (basisVec 2) (basisVec 0) = Eij 0 2 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [outerCol, basisVec, Eij]

lemma outerCol_basisVec_eq_E15 : outerCol (basisVec 5) (basisVec 1) = Eij 1 5 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [outerCol, basisVec, Eij]

lemma inter_V5_rowSpace_le_one {u : Fin 6 → F2} (hu : u ≠ 0) :
    Module.finrank F2 ↥(V5 ⊓ rowSpace u) ≤ 1 := by
  have hle : V5 ⊓ rowSpace u ≤ Submodule.span F2 ({specialRow u} : Set (Mat6 F2)) := by
    intro F hF
    rcases hF with ⟨hFV, hFR⟩
    rcases LinearMap.mem_range.mp hFR with ⟨w, hw⟩
    rw [← hw, outerRowLin_apply] at hFV ⊢
    by_cases hw0 : w = 0
    · subst hw0
      have hzero : outerRow u (0 : Fin 6 → F2) = 0 := by
        funext i j; simp [outerRow]
      rw [hzero]
      exact Submodule.zero_mem _
    · rcases outer_mem_V5_row hu hw0 hFV with hcase | hcase
      · rcases hcase with ⟨rfl, rfl⟩
        rw [outerRow_basisVec_eq_E02]
        have hsp : specialRow (basisVec (0 : Fin 6)) = Eij 0 2 := by
          simp [specialRow]
        rw [hsp]
        exact Submodule.subset_span (by simp)
      · rcases hcase with ⟨rfl, rfl⟩
        rw [outerRow_basisVec_eq_E15]
        have hsp : specialRow (basisVec (1 : Fin 6)) = Eij 1 5 := by
          simp [specialRow, basisVec_one_ne_zero]
        rw [hsp]
        exact Submodule.subset_span (by simp)
  calc Module.finrank F2 ↥(V5 ⊓ rowSpace u)
      ≤ Module.finrank F2 (Submodule.span F2 ({specialRow u} : Set (Mat6 F2))) :=
        Submodule.finrank_mono hle
    _ ≤ 1 := finrank_span_singleton_le_one_gen (specialRow u)

lemma inter_V5_colSpace_le_one {v : Fin 6 → F2} (hv : v ≠ 0) :
    Module.finrank F2 ↥(V5 ⊓ colSpace v) ≤ 1 := by
  have hle : V5 ⊓ colSpace v ≤ Submodule.span F2 ({specialCol v} : Set (Mat6 F2)) := by
    intro F hF
    rcases hF with ⟨hFV, hFC⟩
    rcases LinearMap.mem_range.mp hFC with ⟨z, hz⟩
    rw [← hz, outerColLin_apply] at hFV ⊢
    by_cases hz0 : z = 0
    · subst hz0
      have hzero : outerCol v (0 : Fin 6 → F2) = 0 := by
        funext i j; simp [outerCol]
      rw [hzero]
      exact Submodule.zero_mem _
    · rcases outer_mem_V5_col hv hz0 hFV with hcase | hcase
      · rcases hcase with ⟨rfl, rfl⟩
        rw [outerCol_basisVec_eq_E02]
        have hsp : specialCol (basisVec (2 : Fin 6)) = Eij 0 2 := by
          simp [specialCol]
        rw [hsp]
        exact Submodule.subset_span (by simp)
      · rcases hcase with ⟨rfl, rfl⟩
        rw [outerCol_basisVec_eq_E15]
        have hsp : specialCol (basisVec (5 : Fin 6)) = Eij 1 5 := by
          simp [specialCol, basisVec_five_ne_two]
        rw [hsp]
        exact Submodule.subset_span (by simp)
  calc Module.finrank F2 ↥(V5 ⊓ colSpace v)
      ≤ Module.finrank F2 (Submodule.span F2 ({specialCol v} : Set (Mat6 F2))) :=
        Submodule.finrank_mono hle
    _ ≤ 1 := finrank_span_singleton_le_one_gen (specialCol v)

end N11
end ZpdAffineRank

namespace ZpdAffineRank
namespace N11

def dualVec (φ : Module.Dual F2 (Fin 6 → F2)) : Fin 6 → F2 :=
  fun i => φ (basisVec i)

lemma dual_apply_eq_sum (φ : Module.Dual F2 (Fin 6 → F2)) (x : Fin 6 → F2) :
    φ x = ∑ i, dualVec φ i * x i := by
  have hx : x = ∑ i, x i • basisVec i := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single k]
    · simp [basisVec]
    · intro i _ hik
      have hki : k ≠ i := fun h => hik h.symm
      simp [basisVec, hki]
    · intro hnot
      simp at hnot
  calc φ x = φ (∑ i, x i • basisVec i) := by conv_lhs => rw [hx]
    _ = ∑ i, φ (x i • basisVec i) := by rw [map_sum]
    _ = ∑ i, dualVec φ i * x i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul]
        simp only [dualVec]
        rw [smul_eq_mul, mul_comm]

lemma dualVec_eq_zero_iff (φ : Module.Dual F2 (Fin 6 → F2)) :
    dualVec φ = 0 ↔ φ = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    rw [dual_apply_eq_sum]
    simp [h]
  · intro h
    funext i
    simp [dualVec, h]

def rowBoundary (lb : Module.Dual F2 (Fin 6 → F2)) :
    Mat6 F2 →ₗ[F2] (Fin 6 → F2) where
  toFun A := fun j => lb (A.col j)
  map_add' A B := by
    funext j
    have hcol : (A + B).col j = A.col j + B.col j := by
      funext i
      rfl
    rw [hcol, map_add]
    rfl
  map_smul' a A := by
    funext j
    have hcol : (a • A).col j = a • A.col j := by
      funext i
      rfl
    rw [hcol, map_smul]
    rfl

def colBoundary (lc : Module.Dual F2 (Fin 6 → F2)) :
    Mat6 F2 →ₗ[F2] (Fin 6 → F2) where
  toFun A := fun i => lc (A.row i)
  map_add' A B := by
    funext i
    have hrow : (A + B).row i = A.row i + B.row i := by
      funext j
      rfl
    rw [hrow, map_add]
    rfl
  map_smul' a A := by
    funext i
    have hrow : (a • A).row i = a • A.row i := by
      funext j
      rfl
    rw [hrow, map_smul]
    rfl

lemma rowBoundary_apply_sum (lb : Module.Dual F2 (Fin 6 → F2)) (A : Mat6 F2) (j : Fin 6) :
    rowBoundary lb A j = ∑ i, dualVec lb i * A i j := by
  change lb (A.col j) = _
  rw [dual_apply_eq_sum]
  rfl

lemma colBoundary_apply_sum (lc : Module.Dual F2 (Fin 6 → F2)) (A : Mat6 F2) (i : Fin 6) :
    colBoundary lc A i = ∑ j, dualVec lc j * A i j := by
  change lc (A.row i) = _
  rw [dual_apply_eq_sum]
  rfl

lemma traceDotL_outerRow (u w : Fin 6 → F2) (A : Mat6 F2) :
    traceDotL (outerRow u w) A = ∑ j, w j * (∑ i, u i * A i j) := by
  change (∑ i : Fin 6, ∑ j : Fin 6, (u i * w j) * A i j) =
    ∑ j : Fin 6, w j * ∑ i : Fin 6, u i * A i j
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma traceDotL_outerCol (v z : Fin 6 → F2) (A : Mat6 F2) :
    traceDotL (outerCol v z) A = ∑ i, z i * (∑ j, v j * A i j) := by
  change (∑ i : Fin 6, ∑ j : Fin 6, (z i * v j) * A i j) =
    ∑ i : Fin 6, z i * ∑ j : Fin 6, v j * A i j
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end N11
end ZpdAffineRank

namespace ZpdAffineRank
namespace N11

lemma map_rowSpace_le_ker_rowBoundary_dualAnnihilator
    (lb : Module.Dual F2 (Fin 6 → F2)) :
    (rowSpace (dualVec lb)).map traceEquiv.toLinearMap ≤
      (LinearMap.ker (rowBoundary lb)).dualAnnihilator := by
  intro φ hφ
  rcases Submodule.mem_map.mp hφ with ⟨F, hF, rfl⟩
  rw [Submodule.mem_dualAnnihilator]
  intro A hA
  have hA0 : rowBoundary lb A = 0 := LinearMap.mem_ker.mp hA
  rcases LinearMap.mem_range.mp hF with ⟨w, hw⟩
  change traceDotL F A = 0
  rw [← hw, outerRowLin_apply, traceDotL_outerRow]
  apply Finset.sum_eq_zero
  intro j _
  have hrow : (∑ i, dualVec lb i * A i j) = 0 := by
    have h := congrFun hA0 j
    rw [rowBoundary_apply_sum] at h
    exact h
  rw [hrow, mul_zero]

lemma map_colSpace_le_ker_colBoundary_dualAnnihilator
    (lc : Module.Dual F2 (Fin 6 → F2)) :
    (colSpace (dualVec lc)).map traceEquiv.toLinearMap ≤
      (LinearMap.ker (colBoundary lc)).dualAnnihilator := by
  intro φ hφ
  rcases Submodule.mem_map.mp hφ with ⟨F, hF, rfl⟩
  rw [Submodule.mem_dualAnnihilator]
  intro A hA
  have hA0 : colBoundary lc A = 0 := LinearMap.mem_ker.mp hA
  rcases LinearMap.mem_range.mp hF with ⟨z, hz⟩
  change traceDotL F A = 0
  rw [← hz, outerColLin_apply, traceDotL_outerCol]
  apply Finset.sum_eq_zero
  intro i _
  have hcol : (∑ j, dualVec lc j * A i j) = 0 := by
    have h := congrFun hA0 i
    rw [colBoundary_apply_sum] at h
    exact h
  rw [hcol, mul_zero]

lemma rowBoundary_surjective (lb : Module.Dual F2 (Fin 6 → F2))
    (hu : dualVec lb ≠ 0) : Function.Surjective (rowBoundary lb) := by
  intro p
  have hex : ∃ i0 : Fin 6, dualVec lb i0 = 1 := by
    by_contra h
    apply hu
    funext i
    by_contra hi
    exact h ⟨i, f2_eq_one_of_ne_zero hi⟩
  rcases hex with ⟨i0, hi0⟩
  let A : Mat6 F2 := fun i j => if i = i0 then p j else 0
  refine ⟨A, ?_⟩
  funext j
  rw [rowBoundary_apply_sum]
  rw [Finset.sum_eq_single i0]
  · simp [A, hi0]
  · intro i _ hii
    simp [A, hii]
  · intro hnot
    simp at hnot

lemma colBoundary_surjective (lc : Module.Dual F2 (Fin 6 → F2))
    (hv : dualVec lc ≠ 0) : Function.Surjective (colBoundary lc) := by
  intro p
  have hex : ∃ j0 : Fin 6, dualVec lc j0 = 1 := by
    by_contra h
    apply hv
    funext j
    by_contra hj
    exact h ⟨j, f2_eq_one_of_ne_zero hj⟩
  rcases hex with ⟨j0, hj0⟩
  let A : Mat6 F2 := fun i j => if j = j0 then p i else 0
  refine ⟨A, ?_⟩
  funext i
  rw [colBoundary_apply_sum]
  rw [Finset.sum_eq_single j0]
  · simp [A, hj0]
  · intro j _ hjj
    simp [A, hjj]
  · intro hnot
    simp at hnot

lemma ker_rowBoundary_dualAnnihilator_eq (lb : Module.Dual F2 (Fin 6 → F2)) :
    (LinearMap.ker (rowBoundary lb)).dualAnnihilator =
      (rowSpace (dualVec lb)).map traceEquiv.toLinearMap := by
  by_cases hu : dualVec lb = 0
  · have hrowzero : rowBoundary lb = 0 := by
      apply LinearMap.ext
      intro A
      funext j
      rw [rowBoundary_apply_sum]
      simp [hu]
    rw [hrowzero, LinearMap.ker_zero, Submodule.dualAnnihilator_top, hu, rowSpace_zero,
      Submodule.map_bot]
  · refine (Submodule.eq_of_le_of_finrank_eq
      (map_rowSpace_le_ker_rowBoundary_dualAnnihilator lb) ?_).symm
    have hfr : Module.finrank F2 (LinearMap.ker (rowBoundary lb)) = 30 := by
      have h := LinearMap.finrank_range_add_finrank_ker (rowBoundary lb)
      rw [LinearMap.range_eq_top.mpr (rowBoundary_surjective lb hu), finrank_top,
        Module.finrank_fin_fun, finrank_mat6] at h
      linarith
    have hfin : Module.finrank F2 (LinearMap.ker (rowBoundary lb)).dualAnnihilator = 6 := by
      have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker (rowBoundary lb))
      rw [hfr, finrank_mat6] at hann
      linarith
    rw [LinearEquiv.finrank_map_eq, finrank_rowSpace hu, hfin]

lemma ker_colBoundary_dualAnnihilator_eq (lc : Module.Dual F2 (Fin 6 → F2)) :
    (LinearMap.ker (colBoundary lc)).dualAnnihilator =
      (colSpace (dualVec lc)).map traceEquiv.toLinearMap := by
  by_cases hv : dualVec lc = 0
  · have hcolzero : colBoundary lc = 0 := by
      apply LinearMap.ext
      intro A
      funext i
      rw [colBoundary_apply_sum]
      simp [hv]
    rw [hcolzero, LinearMap.ker_zero, Submodule.dualAnnihilator_top, hv, colSpace_zero,
      Submodule.map_bot]
  · refine (Submodule.eq_of_le_of_finrank_eq
      (map_colSpace_le_ker_colBoundary_dualAnnihilator lc) ?_).symm
    have hfr : Module.finrank F2 (LinearMap.ker (colBoundary lc)) = 30 := by
      have h := LinearMap.finrank_range_add_finrank_ker (colBoundary lc)
      rw [LinearMap.range_eq_top.mpr (colBoundary_surjective lc hv), finrank_top,
        Module.finrank_fin_fun, finrank_mat6] at h
      linarith
    have hfin : Module.finrank F2 (LinearMap.ker (colBoundary lc)).dualAnnihilator = 6 := by
      have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker (colBoundary lc))
      rw [hfr, finrank_mat6] at hann
      linarith
    rw [LinearEquiv.finrank_map_eq, finrank_colSpace hv, hfin]

lemma map_MSet_eq_sandwich (lb lc : Module.Dual F2 (Fin 6 → F2)) :
    (MSet lb lc).map (KNf F2).subtype =
      (KNf F2 ⊓ LinearMap.ker (rowBoundary lb)) ⊓ LinearMap.ker (colBoundary lc) := by
  ext A
  constructor
  · intro hA
    rcases Submodule.mem_map.mp hA with ⟨B, hB, rfl⟩
    rw [mem_MSet] at hB
    refine ⟨⟨B.2, ?_⟩, ?_⟩
    · change rowBoundary lb (B : Mat6 F2) = 0
      funext j
      exact hB.1 j
    · change colBoundary lc (B : Mat6 F2) = 0
      funext i
      exact hB.2 i
  · intro hA
    rcases hA with ⟨⟨hAK, hArow⟩, hAcol⟩
    refine Submodule.mem_map.mpr ⟨⟨A, hAK⟩, ?_, rfl⟩
    rw [mem_MSet]
    constructor
    · intro j
      exact congrFun (LinearMap.mem_ker.mp hArow) j
    · intro i
      exact congrFun (LinearMap.mem_ker.mp hAcol) i

theorem s1_codim_bound : S1CodimBound := by
  intro lb lc hne
  let S : Submodule F2 (Mat6 F2) :=
    (KNf F2 ⊓ LinearMap.ker (rowBoundary lb)) ⊓ LinearMap.ker (colBoundary lc)
  have hMS : Module.finrank F2 (MSet lb lc) = Module.finrank F2 ↥S := by
    calc Module.finrank F2 (MSet lb lc)
        = Module.finrank F2 ↥((MSet lb lc).map (KNf F2).subtype) :=
          (Submodule.finrank_map_subtype_eq (KNf F2) (MSet lb lc)).symm
      _ = Module.finrank F2 ↥S := by rw [map_MSet_eq_sandwich]
  have hann : S.dualAnnihilator =
      ((V5.map traceEquiv.toLinearMap) ⊔
        ((rowSpace (dualVec lb)).map traceEquiv.toLinearMap)) ⊔
        ((colSpace (dualVec lc)).map traceEquiv.toLinearMap) := by
    dsimp [S]
    rw [Subspace.dualAnnihilator_inf_eq]
    rw [Subspace.dualAnnihilator_inf_eq]
    rw [KNf_dualAnnihilator_eq, ker_rowBoundary_dualAnnihilator_eq lb,
      ker_colBoundary_dualAnnihilator_eq lc]
  let Dsub : Submodule F2 (Mat6 F2) :=
    (V5 ⊔ rowSpace (dualVec lb)) ⊔ colSpace (dualVec lc)
  have hannfin : Module.finrank F2 (S.dualAnnihilator) =
      Module.finrank F2 ↥Dsub := by
    rw [hann]
    dsimp [Dsub]
    rw [← Submodule.map_sup, ← Submodule.map_sup, LinearEquiv.finrank_map_eq]
  have hD : 10 ≤ Module.finrank F2 ↥Dsub := by
    by_cases hu : dualVec lb = 0
    · by_cases hv : dualVec lc = 0
      · have hlb0 : lb = 0 := (dualVec_eq_zero_iff lb).mp hu
        have hlc0 : lc = 0 := (dualVec_eq_zero_iff lc).mp hv
        rcases hne with h | h
        · exact absurd hlb0 h
        · exact absurd hlc0 h
      · have hDsub_eq : Dsub = V5 ⊔ colSpace (dualVec lc) := by
          dsimp [Dsub]
          rw [hu, rowSpace_zero, sup_bot_eq]
        rw [hDsub_eq]
        have h := Submodule.finrank_sup_add_finrank_inf_eq V5 (colSpace (dualVec lc))
        rw [finrank_V5, finrank_colSpace hv] at h
        have hinter := inter_V5_colSpace_le_one hv
        linarith
    · by_cases hv : dualVec lc = 0
      · have hDsub_eq : Dsub = V5 ⊔ rowSpace (dualVec lb) := by
          dsimp [Dsub]
          rw [hv, colSpace_zero, sup_bot_eq]
        rw [hDsub_eq]
        have h := Submodule.finrank_sup_add_finrank_inf_eq V5 (rowSpace (dualVec lb))
        rw [finrank_V5, finrank_rowSpace hu] at h
        have hinter := inter_V5_rowSpace_le_one hu
        linarith
      · have hrowcol : 11 ≤
            Module.finrank F2 ↥(rowSpace (dualVec lb) ⊔ colSpace (dualVec lc)) := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq
            (rowSpace (dualVec lb)) (colSpace (dualVec lc))
          rw [finrank_rowSpace hu, finrank_colSpace hv] at h
          have hinter := inter_row_col_le_one hu hv
          linarith
        have hle : rowSpace (dualVec lb) ⊔ colSpace (dualVec lc) ≤ Dsub := by
          dsimp [Dsub]
          apply sup_le
          · exact le_trans le_sup_right le_sup_left
          · exact le_sup_right
        have hmono := Submodule.finrank_mono hle
        linarith
  rw [hMS]
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  rw [hannfin, finrank_mat6] at hsum
  linarith


/-- With `S1CodimBound` proved, the `s = 1` reduction of `AffineRankN11NoS1`
needs only the three remaining named inputs. -/
theorem prop_no_s1_of_inputs' (h0 : cor_no_s0) (hro : lem_s1_rank_one)
    (hrt : S1RankTwoAvoid) : prop_no_s1 :=
  prop_no_s1_of_inputs h0 hro s1_codim_bound hrt

end N11
end ZpdAffineRank
