import Research.Zpd.Dim7Alg
import Research.Zpd.Dim7Table
import Research.Zpd.Dim7ModelProducts

/-!
# Shared infrastructure for the model layer

Coordinate subspaces of `V7 K = K^7`, coordinate evaluation of products,
`powStep` on coordinate subspaces, and basic nilpotence helpers.
-/

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

open Zpd.Dim7
open scoped BigOperators

namespace ZpdDim7ModelSep

variable {K : Type*} [Field K]

/-! ## Coordinate subspaces -/

/-- The coordinate subspace spanned by the standard basis vectors indexed by `I`. -/
def coordSub (I : Finset (Fin 7)) : Submodule K (V7 K) :=
  Submodule.span K (bvec (K := K) '' (I : Set (Fin 7)))

lemma coordSub_eq_pi (I : Finset (Fin 7)) :
    coordSub (K := K) I = Pi.spanSubset K (I : Set (Fin 7)) := by
  rw [coordSub, Pi.spanSubset]
  congr 1
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp only [Pi.basisFun_apply, bvec]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, by simp only [Pi.basisFun_apply, bvec]⟩

lemma mem_coordSub_iff {I : Finset (Fin 7)} {x : V7 K} :
    x ∈ coordSub (K := K) I ↔ ∀ i, i ∉ I → x i = 0 := by
  rw [coordSub_eq_pi, Pi.mem_spanSubset_iff]
  rfl

lemma finrank_coordSub (I : Finset (Fin 7)) :
    Module.finrank K (coordSub (K := K) I) = I.card := by
  rw [coordSub_eq_pi, Pi.dim_spanSubset]
  simp only [Set.ncard_coe_finset]

lemma bvec_mem_coordSub {I : Finset (Fin 7)} {i : Fin 7} (hi : i ∈ I) :
    bvec (K := K) i ∈ coordSub I := by
  rw [mem_coordSub_iff]
  intro j hj
  simp only [bvec, Pi.single_apply]
  have hne : j ≠ i := fun h => hj (h ▸ hi)
  simp only [hne, ite_false]

lemma coordSub_le_iff_bvec {I : Finset (Fin 7)} {S : Submodule K (V7 K)} :
    coordSub (K := K) I ≤ S ↔ ∀ i ∈ I, bvec (K := K) i ∈ S := by
  constructor
  · intro h i hi
    exact h (Submodule.subset_span ⟨i, by simpa using hi, rfl⟩)
  · intro h
    refine Submodule.span_le.mpr ?_
    rintro z ⟨i, hi, rfl⟩
    exact h i (by simpa using hi)

lemma coordSub_mono {I J : Finset (Fin 7)} (h : I ⊆ J) :
    coordSub (K := K) I ≤ coordSub J := by
  rw [coordSub_le_iff_bvec]
  intro i hi
  exact bvec_mem_coordSub (h hi)

lemma coordSub_empty : coordSub (K := K) (∅ : Finset (Fin 7)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [mem_coordSub_iff] at hx
  ext i
  exact hx i (Finset.notMem_empty i)

lemma coordSub_inter (I J : Finset (Fin 7)) :
    coordSub (K := K) (I ∩ J) = coordSub I ⊓ coordSub J := by
  ext x
  rw [Submodule.mem_inf]
  constructor
  · intro hx
    rw [mem_coordSub_iff] at hx
    constructor
    · rw [mem_coordSub_iff]
      intro i hi
      exact hx i (fun hmem => hi (Finset.mem_inter.mp hmem).1)
    · rw [mem_coordSub_iff]
      intro i hi
      exact hx i (fun hmem => hi (Finset.mem_inter.mp hmem).2)
  · intro hx
    rw [mem_coordSub_iff]
    intro i hi
    by_cases hiI : i ∈ I
    · have hiJ : i ∉ J := fun hj => hi (Finset.mem_inter.mpr ⟨hiI, hj⟩)
      exact (mem_coordSub_iff.mp hx.2) i hiJ
    · exact (mem_coordSub_iff.mp hx.1) i hiI

/-! ## Coordinate evaluation of multiplication -/

lemma mul_right_bvec_apply (A : Alg7 K) (x : V7 K) (j k : Fin 7) :
    A.mul x (bvec j) k = ∑ i : Fin 7, x i * (A.n i j k : K) := by
  rw [mul_eq_sum_bvec_left, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_bvec_bvec_apply]

lemma mul_left_bvec_apply (A : Alg7 K) (j : Fin 7) (x : V7 K) (k : Fin 7) :
    A.mul (bvec j) x k = ∑ i : Fin 7, x i * (A.n j i k : K) := by
  rw [mul_eq_sum_bvec_right, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_bvec_bvec_apply]

lemma mul_mem_coordSub_of_bvec {A : Alg7 K} {I : Finset (Fin 7)}
    (h : ∀ i j : Fin 7, A.mul (bvec i) (bvec j) ∈ coordSub (K := K) I)
    (x y : V7 K) :
    A.mul x y ∈ coordSub I := by
  rw [mul_eq_sum_bvec_left]
  apply Submodule.sum_mem
  intro i _
  rw [mul_eq_sum_bvec_right, Finset.smul_sum]
  apply Submodule.sum_mem
  intro j _
  rw [smul_smul]
  exact Submodule.smul_mem _ _ (h i j)

lemma powStep_coordSub_eq {A : Alg7 K} {I J : Finset (Fin 7)}
    (hle : ∀ i ∈ I, ∀ j : Fin 7, A.mul (bvec i) (bvec j) ∈ coordSub (K := K) J)
    (hge : ∀ k ∈ J, ∃ i ∈ I, ∃ j : Fin 7, A.mul (bvec i) (bvec j) = bvec k) :
    powStep A (coordSub (K := K) I) = coordSub J := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro z ⟨x, hx, y, rfl⟩
    rw [mul_eq_sum_bvec_left]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ I
    · rw [mul_eq_sum_bvec_right, Finset.smul_sum]
      apply Submodule.sum_mem
      intro j _
      rw [smul_smul]
      exact Submodule.smul_mem _ _ (hle i hi j)
    · have hxi : x i = 0 := (mem_coordSub_iff.mp hx) i hi
      rw [hxi, zero_smul]
      exact (coordSub J).zero_mem
  · rw [coordSub_le_iff_bvec]
    intro k hk
    rcases hge k hk with ⟨i, hi, j, hprod⟩
    rw [← hprod]
    exact Submodule.subset_span ⟨bvec i, bvec_mem_coordSub hi, bvec j, rfl⟩

/-! ## Generic decomposition-class and nilpotence helpers -/

lemma exists_four_sub_coordSub {I : Finset (Fin 7)} (h : 4 ≤ I.card) :
    ∃ X0 : Submodule K (V7 K), X0 ≤ coordSub (K := K) I ∧
      Module.finrank K X0 = 4 := by
  obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq (s := I) (n := 4) h
  refine ⟨coordSub J, coordSub_mono hJI, ?_⟩
  rw [finrank_coordSub, hJcard]

lemma finrank_compl_eq_three {X0 X1 : Submodule K (V7 K)}
    (hcompl : IsCompl X0 X1) (hX0 : Module.finrank K X0 = 4) :
    Module.finrank K X1 = 3 := by
  have h := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [hX0, finrank_V7] at h
  have h' : 4 + Module.finrank K X1 = 4 + 3 := by simpa using h
  exact Nat.add_left_cancel h'

lemma bvec_ne_zero (i : Fin 7) : bvec (K := K) i ≠ 0 := by
  intro h
  have hc := congrFun h i
  simp only [bvec, Pi.single_eq_same, Pi.zero_apply] at hc
  exact one_ne_zero hc

lemma idempotent_mem_apow {A : Alg7 K} {e : V7 K} (he : A.mul e e = e) :
    ∀ n : ℕ, e ∈ apow A n := by
  intro n
  induction n with
  | zero => exact Submodule.mem_top
  | succ n ih =>
      have hmem : A.mul e e ∈ powStep A (apow A n) := mul_mem_powStep ih e
      rwa [he] at hmem

lemma isNonNilpotent_of_idempotent {A : Alg7 K} {e : V7 K}
    (he : A.mul e e = e) (hne : e ≠ 0) : IsNonNilpotentAlg A := by
  intro hnil
  rcases hnil with ⟨n, hn⟩
  have hmem := idempotent_mem_apow he n
  rw [hn] at hmem
  have hzero : e = 0 := by simpa only [Submodule.mem_bot] using hmem
  exact hne hzero


lemma mul_sub_left (A : Alg7 K) (x y z : V7 K) :
    A.mul (x - y) z = A.mul x z - A.mul y z := by
  exact congrArg (fun f : V7 K →ₗ[K] V7 K => f z) (map_sub A.mulBilin x y)

lemma mul_sub_right (A : Alg7 K) (x y z : V7 K) :
    A.mul x (y - z) = A.mul x y - A.mul x z := by
  exact map_sub (A.mulBilin x) y z

end ZpdDim7ModelSep
