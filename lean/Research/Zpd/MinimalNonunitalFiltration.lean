import Research.Zpd.NonunitalPart7

/-!
# Supporting linear algebra for `zpd-minimal-nonunital.tex`

This module collects the general lemmas on the filtration `R_n`, the matrix-unit
contraction `π = matrixContract`, and `n_0` that are used by the paper
"Minimal Nonunital Matrix Counterexamples and the `R_n`-Filtration in Zero
Product Determined Algebras".  It builds on the definitions in
`NonunitalBase.lean` and the matrix-tensor toolkit in `NonunitalPart7.lean`.
-/

open scoped TensorProduct
open LinearMap BigOperators
open Research.Zpd

set_option linter.unusedSectionVars false

namespace ZpdPapers

/-! ## Representing elements of `R_n` by sums over finite types -/

section RnSum

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Reindexing a tensor sum and a multiplication sum along an equivalence. -/
lemma sum_tmul_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (a b : ι → A) :
    (∑ x : κ, a (e.symm x) ⊗ₜ[K] b (e.symm x)) =
      ∑ x : ι, a x ⊗ₜ[K] b x := by
  exact Fintype.sum_equiv e.symm
    (fun x : κ => a (e.symm x) ⊗ₜ[K] b (e.symm x))
    (fun x : ι => a x ⊗ₜ[K] b x) (fun _ => rfl)

lemma sum_mul_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (a b : ι → A) :
    (∑ x : κ, a (e.symm x) * b (e.symm x)) =
      ∑ x : ι, a x * b x := by
  exact Fintype.sum_equiv e.symm
    (fun x : κ => a (e.symm x) * b (e.symm x))
    (fun x : ι => a x * b x) (fun _ => rfl)

/-- A finite sum of simple tensors whose total product is zero, with at most
`N` terms, belongs to `R_N(A)`. -/
lemma mem_Rn_of_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (a b : ι → A) (hcard : Fintype.card ι ≤ N)
    (hprod : ∑ x : ι, a x * b x = 0) :
    (∑ x : ι, a x ⊗ₜ[K] b x) ∈ Rn (K := K) (A := A) N := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcard' : Fintype.card ι ≤ N := hcard
  let a' : Fin (Fintype.card ι) → A := fun k => a (e.symm k)
  let b' : Fin (Fintype.card ι) → A := fun k => b (e.symm k)
  have ht : (∑ x : ι, a x ⊗ₜ[K] b x) =
      ∑ k : Fin (Fintype.card ι), a' k ⊗ₜ[K] b' k := by
    exact (sum_tmul_reindex (K := K) (A := A) e a b).symm
  have hp : (∑ k : Fin (Fintype.card ι), a' k * b' k) = 0 := by
    rw [sum_mul_reindex e a b]
    exact hprod
  rw [ht]
  refine Submodule.subset_span ⟨Fintype.card ι, hcard', a', b', hp, rfl⟩

/-- A tensor sum over a product index type stays in `R_N` when the total number
of terms is at most `N`. -/
lemma mem_Rn_of_prod_sum {m n N : ℕ} (hmn : m * n ≤ N)
    (a b : Fin m × Fin n → A)
    (hprod : ∑ x : Fin m × Fin n, a x * b x = 0) :
    (∑ x : Fin m × Fin n, a x ⊗ₜ[K] b x) ∈ Rn (K := K) (A := A) N := by
  classical
  refine mem_Rn_of_sum (K := K) (A := A) a b ?_ hprod
  rw [Fintype.card_prod]
  simp only [Fintype.card_fin]
  exact hmn

end RnSum

/-! ## Existence of `n_0(A)` in finite dimension -/

section RnFull

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Every element of `A ⊗ A` is a sum of at most `dim A` simple tensors, via a
basis on the left factor. -/
lemma tensor_eq_sum_basis_of_finiteDimensional [FiniteDimensional K A]
    (z : A ⊗[K] A) :
    ∃ (c : Fin (Module.finrank K A) → A),
      z = ∑ i : Fin (Module.finrank K A),
        (Module.finBasis K A i) ⊗ₜ[K] c i := by
  classical
  let b := Module.finBasis K A
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_left (R := K) (M := A) (N := A) b (x := z)
  refine ⟨fun i => c i, ?_⟩
  have hsum : c.sum (fun i n => b i ⊗ₜ[K] n) =
      ∑ i : Fin (Module.finrank K A), b i ⊗ₜ[K] c i := by
    rw [Finsupp.sum]
    refine Finset.sum_subset (Finset.subset_univ c.support) ?_
    intro i _ hnot
    have hzero : c i = 0 := Finsupp.notMem_support_iff.mp hnot
    rw [hzero, TensorProduct.tmul_zero]
  rw [← hc]
  exact hsum

/-- In finite dimension, `ker m_A ⊆ R_{dim A}(A)`. -/
lemma ker_le_Rn_finrank [FiniteDimensional K A] :
    LinearMap.ker (mulMap (K := K) (A := A)) ≤
      Rn (K := K) (A := A) (Module.finrank K A) := by
  classical
  intro z hz
  obtain ⟨c, hc⟩ := tensor_eq_sum_basis_of_finiteDimensional (K := K) (A := A) z
  rw [hc]
  apply mem_Rn_of_sum (K := K) (A := A)
    (fun i : Fin (Module.finrank K A) => Module.finBasis K A i)
    (fun i : Fin (Module.finrank K A) => c i)
  · simpa only [Fintype.card_fin] using le_rfl
  · have hm : mulMap (K := K) (A := A)
        (∑ i : Fin (Module.finrank K A),
          (Module.finBasis K A i) ⊗ₜ[K] c i) = 0 := by
      rw [← hc]
      exact hz
    simpa only [map_sum, mulMap_tmul] using hm

/-- The equality `R_N(A) = ker m_A` holds for some positive `N` in finite
dimension. -/
lemma exists_Rn_eq_ker [FiniteDimensional K A] :
    ∃ N : ℕ, 1 ≤ N ∧
      Rn (K := K) (A := A) N =
        LinearMap.ker (mulMap (K := K) (A := A)) := by
  classical
  let N := max 1 (Module.finrank K A)
  refine ⟨N, le_max_left _ _, le_antisymm ?_ ?_⟩
  · exact le_trans (Rn_le_ker N) (by
      rw [← tensorMul_mulBilin_eq_mulMap])
  · rw [← tensorMul_mulBilin_eq_mulMap]
    exact le_trans (ker_le_Rn_finrank (K := K) (A := A)) (Rn_mono (le_max_right _ _))

/-- The defining property of `n_0(A)` in finite dimension: it is positive and
`R_{n_0}(A) = ker m_A`. -/
lemma n0_spec_fin [FiniteDimensional K A] :
    1 ≤ n0 (K := K) (A := A) ∧
      Rn (K := K) (A := A) (n0 (K := K) (A := A)) =
        LinearMap.ker (mulMap (K := K) (A := A)) := by
  have h := n0_spec (K := K) (A := A) (exists_Rn_eq_ker (K := K) (A := A))
  refine ⟨h.1, ?_⟩
  rw [tensorMul_mulBilin_eq_mulMap] at h
  exact h.2

/-- For positive `n`, `R_n(A) = ker m_A` iff `n_0(A) ≤ n`. -/
lemma Rn_eq_ker_iff_n0_le_fin [FiniteDimensional K A] {n : ℕ} (hn : 1 ≤ n) :
    Rn (K := K) (A := A) n = LinearMap.ker (mulMap (K := K) (A := A)) ↔
      n0 (K := K) (A := A) ≤ n := by
  constructor
  · intro h
    rw [← tensorMul_mulBilin_eq_mulMap] at h
    exact n0_le (K := K) (A := A) hn h
  · intro h
    have hspec := n0_spec_fin (K := K) (A := A)
    have hle : Rn (K := K) (A := A) (n0 (K := K) (A := A)) ≤
        Rn (K := K) (A := A) n := Rn_mono h
    rw [hspec.2] at hle
    exact le_antisymm (by
      rw [← tensorMul_mulBilin_eq_mulMap] at hle
      exact Rn_le_ker n) hle

end RnFull

end ZpdPapers

namespace ZpdPapers

/-! ## The matrix-unit contraction and the filtration `R_r(M_n(A))` -/

section MatrixFiltration

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Forward inclusion of `thm:matrix-filtration`: the contraction `π` sends
`R_r(M_n(A))` into matrices whose entries lie in `R_{r n}(A)`. -/
lemma matrixContract_Rn_le (n r : ℕ) :
    Rn (K := K) (A := Matrix (Fin n) (Fin n) A) r ≤
      Submodule.comap (matrixContract (K := K) (A := A) n)
        (matrixEntrySubmodule (K := K) (A := A) n
          (Rn (K := K) (A := A) (r * n))) := by
  classical
  rw [Rn, Submodule.span_le]
  rintro t ⟨m, hm, X, Y, hprod, rfl⟩
  change matrixContract (K := K) (A := A) n
      (∑ s : Fin m, X s ⊗ₜ[K] Y s) ∈
    matrixEntrySubmodule (K := K) (A := A) n
      (Rn (K := K) (A := A) (r * n))
  intro i l
  -- The `(i,l)` entry of `π(∑ X_s ⊗ Y_s)` is indexed by `Fin n × Fin m`.
  let a : Fin n × Fin m → A := fun x => X x.2 i x.1
  let b : Fin n × Fin m → A := fun x => Y x.2 x.1 l
  have hcard : Fintype.card (Fin n × Fin m) ≤ r * n := by
    rw [Fintype.card_prod]
    simp only [Fintype.card_fin]
    calc n * m ≤ n * r := Nat.mul_le_mul_left n hm
      _ = r * n := Nat.mul_comm n r
  have hsum : matrixContract (K := K) (A := A) n
      (∑ s : Fin m, X s ⊗ₜ[K] Y s) i l =
      ∑ x : Fin n × Fin m, a x ⊗ₜ[K] b x := by
    rw [map_sum]
    change (∑ s : Fin m, matrixContract (K := K) (A := A) n
      (X s ⊗ₜ[K] Y s)) i l = _
    rw [Matrix.sum_apply]
    calc (∑ s : Fin m, matrixContract (K := K) (A := A) n
            (X s ⊗ₜ[K] Y s) i l)
        = ∑ s : Fin m, ∑ j : Fin n, X s i j ⊗ₜ[K] Y s j l := by
          refine Finset.sum_congr rfl ?_
          intro s _
          exact matrixContract_tmul_apply (K := K) (A := A) n (X s) (Y s) i l
      _ = ∑ x : Fin n × Fin m, a x ⊗ₜ[K] b x := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hprod' : ∑ x : Fin n × Fin m, a x * b x = 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h := congrFun (congrFun hprod i) l
    rw [Matrix.sum_apply] at h
    simpa only [Matrix.mul_apply, Matrix.zero_apply] using h
  rw [hsum]
  exact mem_Rn_of_sum (K := K) (A := A) a b hcard hprod'

/-- A single matrix entry of a tensor in `R_{r n}(A)` lies in the image under
`π` of `R_r(M_n(A))`.  This is the constructive core of the reverse inclusion
in `thm:matrix-filtration`. -/
lemma single_entry_mem_map_matrixContract_Rn_Rr (n r : ℕ) (hr : 1 ≤ r)
    (i l : Fin n) {t : A ⊗[K] A}
    (ht : t ∈ Rn (K := K) (A := A) (r * n)) :
    Matrix.single i l t ∈
      Submodule.map (matrixContract (K := K) (A := A) n)
        (Rn (K := K) (A := Matrix (Fin n) (Fin n) A) r) := by
  classical
  rw [Rn] at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
      rcases ht with ⟨m, hm, a, b, hprod, rfl⟩
      let N := r * n
      let a0 : Fin N → A := fun j =>
        if h : (j : ℕ) < m then a ⟨j, h⟩ else 0
      let b0 : Fin N → A := fun j =>
        if h : (j : ℕ) < m then b ⟨j, h⟩ else 0
      have hpad_t : (∑ j : Fin N, a0 j ⊗ₜ[K] b0 j) =
          ∑ j : Fin m, a j ⊗ₜ[K] b j := by
        have h := pad_fin_binop (m := m) (n := N) hm
          (fun x y : A => x ⊗ₜ[K] y)
          (fun x => ⟨by rw [TensorProduct.tmul_zero], by
            rw [TensorProduct.zero_tmul]⟩) a b
        simpa only [a0, b0] using h
      have hpad_m : (∑ j : Fin N, a0 j * b0 j) =
          ∑ j : Fin m, a j * b j := by
        have h := pad_fin_binop (m := m) (n := N) hm
          (fun x y : A => x * y)
          (fun x => ⟨mul_zero x, zero_mul x⟩) a b
        simpa only [a0, b0] using h
      let e : Fin r × Fin n ≃ Fin (r * n) := finProdFinEquiv
      let aR : Fin r → Fin n → A := fun s k => a0 (e (s, k))
      let bR : Fin r → Fin n → A := fun s k => b0 (e (s, k))
      let X : Fin r → Matrix (Fin n) (Fin n) A := fun s =>
        Matrix.of fun p k => if p = i then aR s k else 0
      let Y : Fin r → Matrix (Fin n) (Fin n) A := fun s =>
        Matrix.of fun k q => if q = l then bR s k else 0
      have hXval : ∀ (s : Fin r) (p k : Fin n), p = i → X s p k = aR s k := by
        intro s p k hp
        simp only [X, Matrix.of_apply, hp, if_pos]
      have hYval : ∀ (s : Fin r) (k q : Fin n), q = l → Y s k q = bR s k := by
        intro s k q hq
        simp only [Y, Matrix.of_apply, hq, if_pos]
      have hXzero : ∀ (s : Fin r) (p k : Fin n), p ≠ i → X s p k = 0 := by
        intro s p k hp
        simp only [X, Matrix.of_apply, if_neg hp]
      have hYzero : ∀ (s : Fin r) (k q : Fin n), q ≠ l → Y s k q = 0 := by
        intro s k q hq
        simp only [Y, Matrix.of_apply, if_neg hq]
      have hXY : (∑ s : Fin r, X s * Y s) = 0 := by
        ext p q
        rw [Matrix.sum_apply, Matrix.zero_apply]
        by_cases hpi : p = i
        · by_cases hql : q = l
          · have hterm : ∀ s : Fin r, (X s * Y s) p q =
                ∑ k : Fin n, aR s k * bR s k := by
              intro s
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl ?_
              intro k _
              rw [hXval s p k hpi, hYval s k q hql]
            calc (∑ s : Fin r, (X s * Y s) p q)
                = ∑ s : Fin r, ∑ k : Fin n, aR s k * bR s k := by
                  refine Finset.sum_congr rfl ?_
                  intro s _
                  exact hterm s
              _ = ∑ x : Fin r × Fin n, aR x.1 x.2 * bR x.1 x.2 := by
                  rw [Fintype.sum_prod_type]
              _ = ∑ j : Fin N, a0 j * b0 j := by
                  exact Fintype.sum_equiv e
                    (fun x : Fin r × Fin n => aR x.1 x.2 * bR x.1 x.2)
                    (fun j : Fin N => a0 j * b0 j) (fun x => rfl)
              _ = 0 := by
                  rw [hpad_m, hprod]
          · apply Finset.sum_eq_zero
            intro s _
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero ?_
            intro k _
            rw [hYzero s k q hql, mul_zero]
        · apply Finset.sum_eq_zero
          intro s _
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero ?_
          intro k _
          rw [hXzero s p k hpi, zero_mul]
      have hmem_source : (∑ s : Fin r, X s ⊗ₜ[K] Y s) ∈
          Rn (K := K) (A := Matrix (Fin n) (Fin n) A) r := by
        refine Submodule.subset_span ⟨r, le_rfl, X, Y, hXY, rfl⟩
      refine Submodule.mem_map.mpr ⟨∑ s : Fin r, X s ⊗ₜ[K] Y s, hmem_source, ?_⟩
      ext p q
      have hcalc : matrixContract (K := K) (A := A) n
          (∑ s : Fin r, X s ⊗ₜ[K] Y s) p q =
          ∑ s : Fin r, ∑ k : Fin n, X s p k ⊗ₜ[K] Y s k q := by
        rw [map_sum]
        change (∑ s : Fin r, matrixContract (K := K) (A := A) n
          (X s ⊗ₜ[K] Y s)) p q = _
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl ?_
        intro s _
        exact matrixContract_tmul_apply (K := K) (A := A) n (X s) (Y s) p q
      by_cases hpi : p = i
      · by_cases hql : q = l
        · rw [Matrix.single_apply, if_pos ⟨hpi.symm, hql.symm⟩, hcalc, hpi, hql]
          have hterm : ∀ s : Fin r, (∑ k : Fin n, X s i k ⊗ₜ[K] Y s k l) =
              ∑ k : Fin n, aR s k ⊗ₜ[K] bR s k := by
            intro s
            refine Finset.sum_congr rfl ?_
            intro k _
            rw [hXval s i k rfl, hYval s k l rfl]
          calc (∑ s : Fin r, ∑ k : Fin n, X s i k ⊗ₜ[K] Y s k l)
              = ∑ s : Fin r, ∑ k : Fin n, aR s k ⊗ₜ[K] bR s k := by
                refine Finset.sum_congr rfl ?_
                intro s _
                exact hterm s
            _ = ∑ x : Fin r × Fin n, aR x.1 x.2 ⊗ₜ[K] bR x.1 x.2 := by
                rw [Fintype.sum_prod_type]
            _ = ∑ j : Fin N, a0 j ⊗ₜ[K] b0 j := by
                exact Fintype.sum_equiv e
                  (fun x : Fin r × Fin n => aR x.1 x.2 ⊗ₜ[K] bR x.1 x.2)
                  (fun j : Fin N => a0 j ⊗ₜ[K] b0 j) (fun x => rfl)
            _ = ∑ j : Fin m, a j ⊗ₜ[K] b j := hpad_t
        · rw [Matrix.single_apply, if_neg (fun h => hql h.2.symm), hcalc, hpi]
          apply Finset.sum_eq_zero
          intro s _
          apply Finset.sum_eq_zero
          intro k _
          rw [hYzero s k q hql, TensorProduct.tmul_zero]
      · rw [Matrix.single_apply, if_neg (fun h => hpi h.1.symm), hcalc]
        apply Finset.sum_eq_zero
        intro s _
        apply Finset.sum_eq_zero
        intro k _
        rw [hXzero s p k hpi, TensorProduct.zero_tmul]
  | zero =>
      rw [Matrix.single_zero]
      exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
      rw [Matrix.single_add]
      exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih =>
      rw [← Matrix.smul_single]
      exact Submodule.smul_mem _ c ih

end MatrixFiltration

end ZpdPapers

namespace ZpdPapers

section MatrixFiltrationTheorem

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The image under `π` of `R_r(M_n(A))` is the space of matrices whose
entries lie in `R_{r n}(A)`. -/
lemma map_matrixContract_Rn (n r : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r) :
    Submodule.map (matrixContract (K := K) (A := A) n)
      (Rn (K := K) (A := Matrix (Fin n) (Fin n) A) r) =
      matrixEntrySubmodule (K := K) (A := A) n
        (Rn (K := K) (A := A) (r * n)) := by
  classical
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    exact matrixContract_Rn_le (K := K) (A := A) n r
  · intro M hM
    have hMsum : M = ∑ i : Fin n, ∑ l : Fin n, Matrix.single i l (M i l) :=
      Matrix.matrix_eq_sum_single M
    rw [hMsum]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro l _
    exact single_entry_mem_map_matrixContract_Rn_Rr (K := K) (A := A) n r hr i l (hM i l)

/-- Theorem `thm:matrix-filtration`: for `n ≥ 2` and `r ≥ 1`,
`R_r(M_n(A)) = π⁻¹(M_n(R_{r n}(A)))`. -/
theorem matrix_filtration (n r : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r) :
    Rn (K := K) (A := Matrix (Fin n) (Fin n) A) r =
      Submodule.comap (matrixContract (K := K) (A := A) n)
        (matrixEntrySubmodule (K := K) (A := A) n
          (Rn (K := K) (A := A) (r * n))) := by
  classical
  apply le_antisymm
  · exact matrixContract_Rn_le (K := K) (A := A) n r
  · intro T hT
    let S := Rn (K := K) (A := Matrix (Fin n) (Fin n) A) r
    have hmap : Submodule.map (matrixContract (K := K) (A := A) n) S =
        matrixEntrySubmodule (K := K) (A := A) n
          (Rn (K := K) (A := A) (r * n)) :=
      map_matrixContract_Rn (K := K) (A := A) n r hn hr
    have hTmap : matrixContract (K := K) (A := A) n T ∈
        Submodule.map (matrixContract (K := K) (A := A) n) S := by
      rw [hmap]
      exact hT
    rcases Submodule.mem_map.mp hTmap with ⟨s, hs, hπs⟩
    have hdiff : T - s ∈ LinearMap.ker (matrixContract (K := K) (A := A) n) := by
      rw [LinearMap.mem_ker, map_sub, hπs, sub_self]
    have hdiffZ : T - s ∈ Z2Algebra (K := K)
        (A := Matrix (Fin n) (Fin n) A) :=
      ker_matrixContract_le_Z2 (K := K) (A := A) n hn hdiff
    have hZle : Z2Algebra (K := K) (A := Matrix (Fin n) (Fin n) A) ≤ S :=
      Z2Algebra_le_Rn (K := K) (A := Matrix (Fin n) (Fin n) A) r hr
    have hdiffS : T - s ∈ S := hZle hdiffZ
    have hTeq : T = s + (T - s) := by abel
    rw [hTeq]
    exact Submodule.add_mem _ hs hdiffS

/-- The equality `R_r(M_n(A)) = ker m_{M_n(A)}` is equivalent to
`R_{r n}(A) = ker m_A`. -/
lemma matrix_Rn_eq_ker_iff (n r : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r) :
    Rn (K := K) (A := Matrix (Fin n) (Fin n) A) r =
        LinearMap.ker (mulMap (K := K) (A := Matrix (Fin n) (Fin n) A)) ↔
      Rn (K := K) (A := A) (r * n) =
        LinearMap.ker (mulMap (K := K) (A := A)) := by
  classical
  let B := Matrix (Fin n) (Fin n) A
  have hfilter := matrix_filtration (K := K) (A := A) n r hn hr
  have hkerB : LinearMap.ker (mulMap (K := K) (A := B)) =
      Submodule.comap (matrixContract (K := K) (A := A) n)
        (matrixEntrySubmodule (K := K) (A := A) n
          (LinearMap.ker (mulMap (K := K) (A := A)))) :=
    ker_mulMap_matrix_eq_comap_contract (K := K) (A := A) n
  let i0 : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩
  constructor
  · intro h
    refine le_antisymm ?_ ?_
    · rw [← tensorMul_mulBilin_eq_mulMap]
      exact Rn_le_ker (K := K) (A := A) (r * n)
    · intro z hz
      let M : Matrix (Fin n) (Fin n) (A ⊗[K] A) := Matrix.single i0 i0 z
      have hM : M ∈ matrixEntrySubmodule (K := K) (A := A) n
          (LinearMap.ker (mulMap (K := K) (A := A))) := by
        intro i l
        change Matrix.single i0 i0 z i l ∈ LinearMap.ker (mulMap (K := K) (A := A))
        rw [Matrix.single_apply]
        split_ifs with h'
        · simpa only [Matrix.zero_apply] using hz
        · exact Submodule.zero_mem _
      obtain ⟨T, hT⟩ := matrixContract_surjective (K := K) (A := A) n M
      have hmemker : T ∈ LinearMap.ker (mulMap (K := K) (A := B)) := by
        rw [hkerB]
        change matrixContract (K := K) (A := A) n T ∈
          matrixEntrySubmodule (K := K) (A := A) n
            (LinearMap.ker (mulMap (K := K) (A := A)))
        rw [hT]
        exact hM
      rw [← h] at hmemker
      have hmemcomap : T ∈ Submodule.comap (matrixContract (K := K) (A := A) n)
          (matrixEntrySubmodule (K := K) (A := A) n
            (Rn (K := K) (A := A) (r * n))) := by
        rw [← hfilter]
        exact hmemker
      have hentry : M ∈ matrixEntrySubmodule (K := K) (A := A) n
          (Rn (K := K) (A := A) (r * n)) := by
        have h' := hmemcomap
        change matrixContract (K := K) (A := A) n T ∈
          matrixEntrySubmodule (K := K) (A := A) n
            (Rn (K := K) (A := A) (r * n)) at h'
        rwa [hT] at h'
      have hz' := hentry i0 i0
      change Matrix.single i0 i0 z i0 i0 ∈ Rn (K := K) (A := A) (r * n) at hz'
      rwa [Matrix.single_apply, if_pos (And.intro rfl rfl)] at hz'
  · intro h
    rw [hfilter, hkerB, h]

end MatrixFiltrationTheorem

end ZpdPapers

namespace ZpdPapers

section MatrixThreshold

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Corollary `cor:filtration-threshold`: `n₀(M_n(A)) = ⌈n₀(A)/n⌉` in
finite dimension. -/
theorem filtration_threshold [FiniteDimensional K A] (n : ℕ) (hn : 2 ≤ n) :
    n0 (K := K) (A := Matrix (Fin n) (Fin n) A) =
      n0 (K := K) (A := A) ⌈/⌉ n := by
  classical
  let B := Matrix (Fin n) (Fin n) A
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hn
  have hn1 : 1 ≤ n := hnpos
  have hA := n0_spec_fin (K := K) (A := A)
  let c : ℕ := n0 (K := K) (A := A) ⌈/⌉ n
  have hle_mul : n0 (K := K) (A := A) ≤ n * c := by
    have h := le_smul_ceilDiv (α := ℕ) (β := ℕ) (a := n)
      (b := n0 (K := K) (A := A)) hnpos
    simpa only [c, smul_eq_mul] using h
  have hcpos : 1 ≤ c := by
    by_contra hlt
    have hc0 : c = 0 := Nat.eq_zero_of_not_pos hlt
    have hzero : n0 (K := K) (A := A) ≤ 0 := by
      simpa only [hc0, mul_zero] using hle_mul
    have hpos := hA.1
    have hzero' : n0 (K := K) (A := A) = 0 := Nat.le_zero.mp hzero
    rw [hzero'] at hpos
    exact absurd hpos (Nat.not_succ_le_zero 0)
  have hcprop : Rn (K := K) (A := B) c =
      LinearMap.ker (mulMap (K := K) (A := B)) := by
    have hcn : 1 ≤ c * n := Nat.mul_pos hcpos hnpos
    have hle_cn : n0 (K := K) (A := A) ≤ c * n := by
      rw [Nat.mul_comm c n]
      exact hle_mul
    exact (matrix_Rn_eq_ker_iff (K := K) (A := A) n c hn hcpos).mpr
      ((Rn_eq_ker_iff_n0_le_fin (K := K) (A := A) (n := c * n) hcn).mpr hle_cn)
  have hle1 : n0 (K := K) (A := B) ≤ c := by
    have hcprop' : Rn (K := K) (A := B) c =
        LinearMap.ker (tensorMul (mulBilin (K := K) (A := B))) := by
      rw [tensorMul_mulBilin_eq_mulMap]
      exact hcprop
    exact n0_le (K := K) (A := B) hcpos hcprop'
  have hle2 : c ≤ n0 (K := K) (A := B) := by
    have hspecB := n0_spec_fin (K := K) (A := B)
    have hRB : Rn (K := K) (A := B) (n0 (K := K) (A := B)) =
        LinearMap.ker (mulMap (K := K) (A := B)) := hspecB.2
    have hRA : Rn (K := K) (A := A) (n0 (K := K) (A := B) * n) =
        LinearMap.ker (mulMap (K := K) (A := A)) :=
      (matrix_Rn_eq_ker_iff (K := K) (A := A) n
        (n0 (K := K) (A := B)) hn hspecB.1).mp hRB
    have hpos_prod : 1 ≤ n0 (K := K) (A := B) * n :=
      Nat.mul_pos hspecB.1 hnpos
    have hleA : n0 (K := K) (A := A) ≤ n0 (K := K) (A := B) * n :=
      (Rn_eq_ker_iff_n0_le_fin (K := K) (A := A)
        (n := n0 (K := K) (A := B) * n) hpos_prod).mp hRA
    have hleA' : n0 (K := K) (A := A) ≤ n * n0 (K := K) (A := B) := by
      simpa only [Nat.mul_comm] using hleA
    exact (ceilDiv_le_iff_le_mul (α := ℕ) hnpos).mpr hleA'
  exact le_antisymm hle1 hle2

/-- The matrix zpd criterion: `M_n(A)` is zpd iff `R_n(A) = ker m_A`. -/
theorem matrix_isZPD_iff (n : ℕ) (hn : 2 ≤ n) :
    IsZPDAlgebra (K := K) (A := Matrix (Fin n) (Fin n) A) ↔
      Rn (K := K) (A := A) n =
        LinearMap.ker (mulMap (K := K) (A := A)) := by
  classical
  let B := Matrix (Fin n) (Fin n) A
  have hR1 := matrix_Rn_eq_ker_iff (K := K) (A := A) n 1 hn le_rfl
  constructor
  · intro hzpd
    have hker : LinearMap.ker (mulMap (K := K) (A := B)) =
        Z2Algebra (K := K) (A := B) := by
      have h := (isZPD_iff_ker_eq (mulBilin (K := K) (A := B))).mp hzpd
      change LinearMap.ker (tensorMul (mulBilin (K := K) (A := B))) =
        Z2Algebra (K := K) (A := B) at h
      simpa only [tensorMul_mulBilin_eq_mulMap] using h
    have hR1B : Rn (K := K) (A := B) 1 =
        LinearMap.ker (mulMap (K := K) (A := B)) := by
      rw [← Z2Algebra_eq_Rn_one]
      exact hker.symm
    have h := hR1.mp hR1B
    simpa only [one_mul] using h
  · intro hR
    have hR1B : Rn (K := K) (A := B) 1 =
        LinearMap.ker (mulMap (K := K) (A := B)) := by
      apply hR1.mpr
      simpa only [one_mul] using hR
    have hZeq : Z2Algebra (K := K) (A := B) =
        LinearMap.ker (mulMap (K := K) (A := B)) := by
      rw [Z2Algebra_eq_Rn_one]
      exact hR1B
    have hz : IsZPDAlgebra (K := K) (A := B) := by
      apply (isZPD_iff_ker_eq (mulBilin (K := K) (A := B))).mpr
      show LinearMap.ker (tensorMul (mulBilin (K := K) (A := B))) =
        Z2Algebra (K := K) (A := B)
      rw [tensorMul_mulBilin_eq_mulMap]
      exact hZeq.symm
    exact hz

end MatrixThreshold

end ZpdPapers

namespace ZpdPapers

section MatrixThresholdZPD

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- First part of `thm:matrix-threshold`: `M_n(A)` is zpd iff `n ≥ n₀(A)`. -/
theorem matrix_threshold_zpd [FiniteDimensional K A] (n : ℕ) (hn : 2 ≤ n) :
    IsZPDAlgebra (K := K) (A := Matrix (Fin n) (Fin n) A) ↔
      n0 (K := K) (A := A) ≤ n := by
  rw [matrix_isZPD_iff (K := K) (A := A) n hn]
  have hn1 : 1 ≤ n := lt_of_lt_of_le Nat.zero_lt_two hn
  exact Rn_eq_ker_iff_n0_le_fin (K := K) (A := A) hn1

/-- The matrix amplification implication: if `A` is zpd, then `M_n(A)` is zpd
for every `n ≥ 2` (no finite-dimensionality needed). -/
theorem matrix_isZPD_of_isZPD (n : ℕ) (hn : 2 ≤ n)
    (h : IsZPDAlgebra (K := K) (A := A)) :
    IsZPDAlgebra (K := K) (A := Matrix (Fin n) (Fin n) A) := by
  rw [matrix_isZPD_iff (K := K) (A := A) n hn]
  have hn1 : 1 ≤ n := lt_of_lt_of_le Nat.zero_lt_two hn
  have hker : LinearMap.ker (mulMap (K := K) (A := A)) =
      Z2Algebra (K := K) (A := A) := by
    have h' := (isZPD_iff_ker_eq (mulBilin (K := K) (A := A))).mp h
    change LinearMap.ker (tensorMul (mulBilin (K := K) (A := A))) =
      Z2Algebra (K := K) (A := A) at h'
    simpa only [tensorMul_mulBilin_eq_mulMap] using h'
  have hR1 : Rn (K := K) (A := A) 1 = LinearMap.ker (mulMap (K := K) (A := A)) := by
    rw [← Z2Algebra_eq_Rn_one, hker]
  have hle : Rn (K := K) (A := A) n ≤ LinearMap.ker (mulMap (K := K) (A := A)) :=
    Rn_le_ker (K := K) (A := A) n
  refine le_antisymm hle ?_
  rw [← hR1]
  exact Rn_mono hn1

end MatrixThresholdZPD

end ZpdPapers

namespace ZpdPapers

section MatrixOneThreshold

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Embedding `a ↦ E_{00}(a)` of `A` into `M_1(A)`. -/
noncomputable def mat1Single : A →ₗ[K] Matrix (Fin 1) (Fin 1) A where
  toFun a := Matrix.single (0 : Fin 1) (0 : Fin 1) a
  map_add' a b := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    change Matrix.single (0 : Fin 1) (0 : Fin 1) a 0 0 +
        Matrix.single (0 : Fin 1) (0 : Fin 1) b 0 0 =
      Matrix.single (0 : Fin 1) (0 : Fin 1) (a + b) 0 0
    simp only [Matrix.single_apply, Pi.add_apply, and_self, if_true]
  map_smul' c a := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi; subst hj
    change c • Matrix.single (0 : Fin 1) (0 : Fin 1) a 0 0 =
      Matrix.single (0 : Fin 1) (0 : Fin 1) (c • a) 0 0
    simp only [Matrix.single_apply, Pi.smul_apply, and_self, if_true]

lemma mat1Single_mul (a b : A) :
    mat1Single (K := K) a * mat1Single (K := K) b =
      mat1Single (K := K) (a * b) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi; subst hj
  simp [mat1Single, Matrix.mul_apply]

lemma mat1_mul_entry (X Y : Matrix (Fin 1) (Fin 1) A) :
    (X * Y) 0 0 = X 0 0 * Y 0 0 := by
  simp [Matrix.mul_apply]

lemma mat1_eq_single (X : Matrix (Fin 1) (Fin 1) A) :
    X = mat1Single (K := K) (X 0 0) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi; subst hj
  simp [mat1Single]

@[simp] lemma mat1Single_apply00 (a : A) :
    (mat1Single (K := K) a) 0 0 = a := by
  simp only [mat1Single, LinearMap.coe_mk, AddHom.coe_mk, Matrix.single_apply,
    and_self, if_true]

/-- Entry `(0,0)` as a linear map. -/
noncomputable def mat1Entry00 : Matrix (Fin 1) (Fin 1) A →ₗ[K] A where
  toFun X := X 0 0
  map_add' X Y := rfl
  map_smul' c X := rfl

/-- `M_1(A)` is zpd if and only if `A` is zpd. -/
theorem matrix_one_isZPD_iff :
    IsZPDAlgebra (K := K) (A := Matrix (Fin 1) (Fin 1) A) ↔
      IsZPDAlgebra (K := K) (A := A) := by
  constructor
  · intro hM ψ hψ
    let φ : Matrix (Fin 1) (Fin 1) A →ₗ[K] Matrix (Fin 1) (Fin 1) A →ₗ[K] K :=
      LinearMap.mk₂ K (fun X Y => ψ (X 0 0) (Y 0 0))
        (by
          intro X₁ X₂ Y
          simp only [Matrix.add_apply, map_add, LinearMap.add_apply])
        (by
          intro c X Y
          simp only [Matrix.smul_apply, map_smul, LinearMap.smul_apply])
        (by
          intro X Y₁ Y₂
          simp only [Matrix.add_apply, map_add, LinearMap.add_apply])
        (by
          intro c X Y
          simp only [Matrix.smul_apply, map_smul, LinearMap.smul_apply])
    have hφ : ∀ X Y : Matrix (Fin 1) (Fin 1) A, X * Y = 0 → φ X Y = 0 := by
      intro X Y hXY
      apply hψ
      have h00 := congrFun (congrFun hXY 0) 0
      simpa [Matrix.mul_apply] using h00
    obtain ⟨τ, hτ⟩ := hM φ hφ
    refine ⟨τ.comp (mat1Single (K := K)), ?_⟩
    intro x y
    have h := hτ (mat1Single (K := K) x) (mat1Single (K := K) y)
    have hmul : mulBilin (K := K) (mat1Single (K := K) x)
        (mat1Single (K := K) y) = mat1Single (K := K) (x * y) := by
      rw [show mulBilin (K := K) (mat1Single (K := K) x)
          (mat1Single (K := K) y) =
          mat1Single (K := K) x * mat1Single (K := K) y from
        LinearMap.mul_apply_apply K (Matrix (Fin 1) (Fin 1) A) _ _]
      exact mat1Single_mul (K := K) x y
    rw [hmul] at h
    have hφval : φ (mat1Single (K := K) x) (mat1Single (K := K) y) = ψ x y := by
      change ψ ((mat1Single (K := K) x) 0 0) ((mat1Single (K := K) y) 0 0) = ψ x y
      simp only [mat1Single_apply00]
    rw [hφval] at h
    exact h
  · intro hA φ hφ
    let ψ : A →ₗ[K] A →ₗ[K] K :=
      LinearMap.mk₂ K (fun x y => φ (mat1Single (K := K) x) (mat1Single (K := K) y))
        (by
          intro x₁ x₂ y
          simp only [map_add, LinearMap.add_apply])
        (by
          intro c x y
          simp only [map_smul, LinearMap.smul_apply])
        (by
          intro x y₁ y₂
          simp only [map_add, LinearMap.add_apply])
        (by
          intro c x y
          simp only [map_smul, LinearMap.smul_apply])
    have hψ : ∀ x y : A, x * y = 0 → ψ x y = 0 := by
      intro x y hxy
      apply hφ
      have hm : mulBilin (K := K) (mat1Single (K := K) x)
          (mat1Single (K := K) y) = 0 := by
        rw [show mulBilin (K := K) (mat1Single (K := K) x)
            (mat1Single (K := K) y) =
            mat1Single (K := K) x * mat1Single (K := K) y from
          LinearMap.mul_apply_apply K (Matrix (Fin 1) (Fin 1) A) _ _]
        rw [mat1Single_mul, hxy, map_zero]
      exact hm
    obtain ⟨τ, hτ⟩ := hA ψ hψ
    let τ' : Matrix (Fin 1) (Fin 1) A →ₗ[K] K :=
      τ.comp (mat1Entry00 (K := K) (A := A))
    refine ⟨τ', ?_⟩
    intro X Y
    change φ X Y = τ ((X * Y) 0 0)
    have hX : X = mat1Single (K := K) (X 0 0) := mat1_eq_single (K := K) X
    have hY : Y = mat1Single (K := K) (Y 0 0) := mat1_eq_single (K := K) Y
    have hψval : ψ (X 0 0) (Y 0 0) = φ X Y := by
      change φ (mat1Single (K := K) (X 0 0)) (mat1Single (K := K) (Y 0 0)) = φ X Y
      rw [← hX, ← hY]
    have hmul : mulBilin (K := K) (X 0 0) (Y 0 0) = (X * Y) 0 0 := by
      rw [mat1_mul_entry]
      rfl
    have h := hτ (X 0 0) (Y 0 0)
    rw [hmul] at h
    rw [← hψval]
    exact h

end MatrixOneThreshold

end ZpdPapers

namespace ZpdPapers

section MatrixMatrixThreshold

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The iterated matrix threshold in `thm:matrix-threshold`:
`M_k(M_n(A))` is zpd iff `k n ≥ n_0(A)` for all `k ≥ 1, n ≥ 2`. -/
theorem matrix_matrix_threshold_zpd [FiniteDimensional K A]
    (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    IsZPDAlgebra (K := K)
        (A := Matrix (Fin k) (Fin k) (Matrix (Fin n) (Fin n) A)) ↔
      n0 (K := K) (A := A) ≤ k * n := by
  classical
  by_cases hk2 : 2 ≤ k
  · let B := Matrix (Fin n) (Fin n) A
    have hn1 : 1 ≤ n := le_trans (Nat.le_succ 1) hn
    have hkn : 1 ≤ k * n := Nat.mul_pos hk hn1
    constructor
    · intro hz
      have h1 : Rn (K := K) (A := B) k =
          LinearMap.ker (mulMap (K := K) (A := B)) :=
        (matrix_isZPD_iff (K := K) (A := B) k hk2).mp hz
      have h2 : Rn (K := K) (A := A) (k * n) =
          LinearMap.ker (mulMap (K := K) (A := A)) :=
        (matrix_Rn_eq_ker_iff (K := K) (A := A) n k hn hk).mp h1
      exact (Rn_eq_ker_iff_n0_le_fin (K := K) (A := A) hkn).mp h2
    · intro hle
      have h2 : Rn (K := K) (A := A) (k * n) =
          LinearMap.ker (mulMap (K := K) (A := A)) :=
        (Rn_eq_ker_iff_n0_le_fin (K := K) (A := A) hkn).mpr hle
      have h1 : Rn (K := K) (A := B) k =
          LinearMap.ker (mulMap (K := K) (A := B)) :=
        (matrix_Rn_eq_ker_iff (K := K) (A := A) n k hn hk).mpr h2
      exact (matrix_isZPD_iff (K := K) (A := B) k hk2).mpr h1
  · have hlt : k < 2 := Nat.lt_of_not_ge hk2
    have hle1 : k ≤ 1 := Nat.lt_succ_iff.mp (by simpa only [Nat.succ_eq_add_one] using hlt)
    have hk1 : k = 1 := Nat.le_antisymm hle1 hk
    subst k
    simp only [one_mul]
    rw [matrix_one_isZPD_iff (K := K) (A := Matrix (Fin n) (Fin n) A)]
    exact matrix_threshold_zpd (K := K) (A := A) n hn

end MatrixMatrixThreshold

end ZpdPapers

