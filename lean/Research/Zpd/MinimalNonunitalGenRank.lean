import Research.Zpd.MinimalNonunitalFiltration

/-!
# The generating-number bound for the `R_n`-filtration

This module formalizes `thm:gen-rank` and its corollaries
(`cor:nzero-gen`, `cor:two-gen`, `cor:two-gen-zpd`, and the nilpotent
generating-number lemma `lem:nilpotent-gen`) from
`papers/zpd-minimal-nonunital.tex`.
-/

open scoped TensorProduct
open LinearMap BigOperators
open Research.Zpd

set_option linter.unusedSectionVars false

namespace ZpdPapers

section WordBasics

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Associativity relation in `R_2(A)`: `(p*q) ⊗ s - p ⊗ (q*s) ∈ R_2(A)`. -/
lemma assoc_tensor_mem_Rn_two (p q s : A) :
    (p * q) ⊗ₜ[K] s - p ⊗ₜ[K] (q * s) ∈ Rn (K := K) (A := A) 2 := by
  classical
  let a : Fin 2 → A := ![p * q, p]
  let b : Fin 2 → A := ![s, -(q * s)]
  have hprod : (∑ j : Fin 2, a j * b j) = 0 := by
    have hsum : (∑ j : Fin 2, a j * b j) = (p * q) * s + p * (-(q * s)) := by
      simp only [Fin.sum_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsum]
    change (p * q) * s + p * (-(q * s)) = 0
    rw [mul_neg, NonUnitalRing.mul_assoc p q s]
    exact add_neg_cancel _
  have ht : (p * q) ⊗ₜ[K] s - p ⊗ₜ[K] (q * s) =
      ∑ j : Fin 2, a j ⊗ₜ[K] b j := by
    have hsum : (∑ j : Fin 2, a j ⊗ₜ[K] b j) =
        (p * q) ⊗ₜ[K] s + p ⊗ₜ[K] (-(q * s)) := by
      simp only [Fin.sum_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsum, TensorProduct.tmul_neg, sub_eq_add_neg]
  rw [ht]
  exact Submodule.subset_span ⟨2, le_rfl, a, b, hprod, rfl⟩

/-- Value of a word under a generating family, with the convention that the
empty tail acts as the identity on a multiplier. -/
def tailMul {d : ℕ} (g : Fin d → A) : List (Fin d) → A → A
  | [], b => b
  | w :: rest, b => wordVal g (w :: rest) * b

lemma wordVal_cons_of_ne_nil {d : ℕ} (g : Fin d → A) (i : Fin d)
    (rest : List (Fin d)) (h : rest ≠ []) :
    wordVal g (i :: rest) = g i * wordVal g rest := by
  cases rest with
  | nil => exact (h rfl).elim
  | cons a t => rfl

/-- For a nonempty word `w = i :: rest`, the difference between
`wordVal g w ⊗ b` and `g i ⊗ (tailMul rest b)` lies in `R_2(A)`. -/
lemma word_tensor_sub_mem_Rn_two {d : ℕ} (g : Fin d → A) (i : Fin d)
    (rest : List (Fin d)) (b : A) :
    wordVal g (i :: rest) ⊗ₜ[K] b - g i ⊗ₜ[K] tailMul g rest b ∈
      Rn (K := K) (A := A) 2 := by
  cases rest with
  | nil =>
      change wordVal g [i] ⊗ₜ[K] b - g i ⊗ₜ[K] b ∈ Rn (K := K) (A := A) 2
      have : wordVal g [i] = g i := rfl
      rw [this, sub_self]
      exact Submodule.zero_mem _
  | cons a t =>
      change wordVal g (i :: a :: t) ⊗ₜ[K] b -
        g i ⊗ₜ[K] (wordVal g (a :: t) * b) ∈ Rn (K := K) (A := A) 2
      have hw : wordVal g (i :: a :: t) = g i * wordVal g (a :: t) := rfl
      rw [hw]
      exact assoc_tensor_mem_Rn_two (K := K) (A := A) (g i) (wordVal g (a :: t)) b

/-- Any element of `A ⊗ A` can be expanded along a finite spanning family of
the first factor. -/
lemma exists_tensor_expansion_of_span {m : ℕ} (v : Fin m → A)
    (hv : Submodule.span K (Set.range v) = ⊤) (z : A ⊗[K] A) :
    ∃ b : Fin m → A, z = ∑ i : Fin m, v i ⊗ₜ[K] b i := by
  classical
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨b₁, hb₁⟩ := ih₁
      obtain ⟨b₂, hb₂⟩ := ih₂
      refine ⟨b₁ + b₂, ?_⟩
      rw [hb₁, hb₂]
      have hsum : (∑ i : Fin m, v i ⊗ₜ[K] b₁ i) +
          (∑ i : Fin m, v i ⊗ₜ[K] b₂ i) =
          ∑ i : Fin m, v i ⊗ₜ[K] (b₁ i + b₂ i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [TensorProduct.tmul_add]
      rw [hsum]
      rfl
  | tmul x y =>
      have hx : x ∈ Submodule.span K (Set.range v) := by
        rw [hv]
        exact Submodule.mem_top
      obtain ⟨c, hc⟩ :=
        (Submodule.mem_span_range_iff_exists_fun K).mp hx
      refine ⟨fun i => c i • y, ?_⟩
      rw [← hc]
      calc (∑ i : Fin m, c i • v i) ⊗ₜ[K] y
          = (∑ i : Fin m, (c i • v i)) ⊗ₜ[K] y := rfl
        _ = ∑ i : Fin m, (c i • v i) ⊗ₜ[K] y := by
              rw [TensorProduct.sum_tmul]
        _ = ∑ i : Fin m, v i ⊗ₜ[K] (c i • y) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              exact TensorProduct.smul_tmul (c i) (v i) y

end WordBasics

end ZpdPapers

namespace ZpdPapers

section GenRankMain

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]


/-- A linear combination of nonempty words can be written with a finite
`Fin`-indexed family of nonempty words. -/
lemma exists_word_repr {d : ℕ} (g : Fin d → A) {x : A}
    (hx : x ∈ wordSpan (K := K) g) :
    ∃ (m : ℕ) (w : Fin m → List (Fin d)) (c : Fin m → K),
      (∀ i, w i ≠ []) ∧ x = ∑ i : Fin m, c i • wordVal g (w i) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨w, hw, rfl⟩
      refine ⟨1, fun _ => w, fun _ => 1, fun _ => hw, ?_⟩
      simp only [Fin.sum_univ_one, one_smul]
  | zero =>
      refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
  | add x y hx hy ihx ihy =>
      obtain ⟨m₁, w₁, c₁, hw₁, hxeq⟩ := ihx
      obtain ⟨m₂, w₂, c₂, hw₂, hyeq⟩ := ihy
      let w : Fin (m₁ + m₂) → List (Fin d) := Fin.addCases
        (fun i => w₁ i) (fun i => w₂ i)
      let c : Fin (m₁ + m₂) → K := Fin.addCases
        (fun i => c₁ i) (fun i => c₂ i)
      refine ⟨m₁ + m₂, w, c, ?_, ?_⟩
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          simp only [w, Fin.addCases_left]
          exact hw₁ j
        · intro j
          simp only [w, Fin.addCases_right]
          exact hw₂ j
      · rw [hxeq, hyeq, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl ?_
          intro i _
          simp only [w, c, Fin.addCases_left]
        · refine Finset.sum_congr rfl ?_
          intro i _
          simp only [w, c, Fin.addCases_right]
  | smul a x hx ihx =>
      obtain ⟨m, w, c, hw, hxeq⟩ := ihx
      refine ⟨m, w, fun i => a * c i, hw, ?_⟩
      rw [hxeq, Finset.smul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [smul_smul]

/-- Any tensor can be expanded as a finite sum of word tensors once the word
values span `A`.  No finite-dimensionality assumption is needed: the finite
family is extracted from the particular tensor. -/
lemma exists_word_tensor_expansion {d : ℕ} (g : Fin d → A)
    (hg : wordSpan (K := K) g = ⊤) (z : A ⊗[K] A) :
    ∃ (m : ℕ) (w : Fin m → List (Fin d)) (b : Fin m → A),
      (∀ i, w i ≠ []) ∧
        z = ∑ i : Fin m, wordVal g (w i) ⊗ₜ[K] b i := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
      have hx : x ∈ wordSpan (K := K) g := by
        rw [hg]
        exact Submodule.mem_top
      obtain ⟨m, w, c, hw, hxeq⟩ := exists_word_repr (K := K) (A := A) g hx
      refine ⟨m, w, fun i => c i • y, hw, ?_⟩
      rw [hxeq]
      calc (∑ i : Fin m, c i • wordVal g (w i)) ⊗ₜ[K] y
          = ∑ i : Fin m, (c i • wordVal g (w i)) ⊗ₜ[K] y := by
              rw [TensorProduct.sum_tmul]
        _ = ∑ i : Fin m, wordVal g (w i) ⊗ₜ[K] (c i • y) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              exact TensorProduct.smul_tmul (c i) (wordVal g (w i)) y
  | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨m₁, w₁, b₁, hw₁, hz₁⟩ := ih₁
      obtain ⟨m₂, w₂, b₂, hw₂, hz₂⟩ := ih₂
      let w : Fin (m₁ + m₂) → List (Fin d) := Fin.addCases
        (fun i => w₁ i) (fun i => w₂ i)
      let b : Fin (m₁ + m₂) → A := Fin.addCases
        (fun i => b₁ i) (fun i => b₂ i)
      refine ⟨m₁ + m₂, w, b, ?_, ?_⟩
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          simp only [w, Fin.addCases_left]
          exact hw₁ j
        · intro j
          simp only [w, Fin.addCases_right]
          exact hw₂ j
      · rw [hz₁, hz₂, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl ?_
          intro i _
          simp only [w, b, Fin.addCases_left]
        · refine Finset.sum_congr rfl ?_
          intro i _
          simp only [w, b, Fin.addCases_right]

/-- Extract a finite spanning family of nonempty words from `wordSpan g = ⊤`. -/
lemma exists_word_span_family [FiniteDimensional K A] {d : ℕ} (g : Fin d → A)
    (hg : wordSpan (K := K) g = ⊤) :
    ∃ (m : ℕ) (v : Fin m → A) (w : Fin m → List (Fin d)),
      (∀ i, w i ≠ []) ∧ (∀ i, v i = wordVal g (w i)) ∧
        Submodule.span K (Set.range v) = ⊤ := by
  classical
  let s : Set A := {x | ∃ w : List (Fin d), w ≠ [] ∧ x = wordVal g w}
  have hs : Submodule.span K s = ⊤ := by
    change wordSpan (K := K) g = ⊤
    exact hg
  haveI : Module.Finite K (Submodule.span K s) := by
    rw [hs]
    infer_instance
  obtain ⟨v, hv_mem, hv_span, _hv_li⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq (K := K) s
  let m := Module.finrank K (Submodule.span K s)
  have hvtop : Submodule.span K (Set.range v) = ⊤ := by
    rw [hv_span, hs]
  have hmem : ∀ i : Fin m, ∃ w : List (Fin d), w ≠ [] ∧ v i = wordVal g w := by
    intro i
    exact hv_mem i
  let w : Fin m → List (Fin d) := fun i => Classical.choose (hmem i)
  have hw_ne : ∀ i, w i ≠ [] := fun i => (Classical.choose_spec (hmem i)).1
  have hw_eq : ∀ i, v i = wordVal g (w i) := fun i => (Classical.choose_spec (hmem i)).2
  exact ⟨m, v, w, hw_ne, hw_eq, hvtop⟩

/-- The heart of `thm:gen-rank`: if `d` nonunital generators span `A` and
`D ≥ max {2,d}`, then `R_D(A) = ker m_A`. -/
lemma Rn_eq_ker_of_isGenBy {d : ℕ}
    (g : Fin d → A) (hg : wordSpan (K := K) g = ⊤)
    {D : ℕ} (hD2 : 2 ≤ D) (hDd : d ≤ D) :
    Rn (K := K) (A := A) D = LinearMap.ker (mulMap (K := K) (A := A)) := by
  classical
  apply le_antisymm (Rn_le_ker (K := K) (A := A) D)
  intro z hz
  obtain ⟨m, w, b, hwne, hb⟩ :=
    exists_word_tensor_expansion (K := K) (A := A) g hg z
  let head : Fin m → Fin d := fun i => List.head (w i) (hwne i)
  let rest : Fin m → List (Fin d) := fun i => List.tail (w i)
  have hw_cons : ∀ i, w i = head i :: rest i := fun i =>
    (List.cons_head_tail (hwne i)).symm
  let c : Fin m → A := fun i => tailMul g (rest i) (b i)
  have hdiff_i : ∀ i : Fin m,
      wordVal g (w i) ⊗ₜ[K] b i - g (head i) ⊗ₜ[K] c i ∈
        Rn (K := K) (A := A) D := by
    intro i
    have hwi : w i = head i :: rest i := hw_cons i
    rw [hwi]
    exact Rn_mono hD2 (word_tensor_sub_mem_Rn_two (K := K) (A := A)
      g (head i) (rest i) (b i))
  have hzsub : z - (∑ i : Fin m, g (head i) ⊗ₜ[K] c i) ∈
      Rn (K := K) (A := A) D := by
    have hsub : z - (∑ i : Fin m, g (head i) ⊗ₜ[K] c i) =
        ∑ i : Fin m, (wordVal g (w i) ⊗ₜ[K] b i - g (head i) ⊗ₜ[K] c i) := by
      rw [hb, Finset.sum_sub_distrib]
    rw [hsub]
    exact Submodule.sum_mem _ (fun i _ => hdiff_i i)
  let u : Fin d → A := fun j =>
    ∑ i : Fin m, if head i = j then c i else 0
  have hy_eq : (∑ i : Fin m, g (head i) ⊗ₜ[K] c i) =
      ∑ j : Fin d, g j ⊗ₜ[K] u j := by
    simp only [u]
    simp only [TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_eq_single (head i)]
    · rw [if_pos rfl]
    · intro j _ hj
      have hne : ¬ head i = j := fun h => hj h.symm
      rw [if_neg hne, TensorProduct.tmul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ (head i)) hnot
  have hy0_ker : (∑ i : Fin m, g (head i) ⊗ₜ[K] c i) ∈
      LinearMap.ker (mulMap (K := K) (A := A)) := by
    have hdker : z - (∑ i : Fin m, g (head i) ⊗ₜ[K] c i) ∈
        LinearMap.ker (mulMap (K := K) (A := A)) :=
      Rn_le_ker (K := K) (A := A) D hzsub
    have hy0_eq : (∑ i : Fin m, g (head i) ⊗ₜ[K] c i) =
        z - (z - (∑ i : Fin m, g (head i) ⊗ₜ[K] c i)) := by abel
    rw [hy0_eq]
    exact Submodule.sub_mem _ hz hdker
  have hy_ker : (∑ j : Fin d, g j ⊗ₜ[K] u j) ∈
      LinearMap.ker (mulMap (K := K) (A := A)) := by
    rw [← hy_eq]
    exact hy0_ker
  have hprod_sum : (∑ j : Fin d, g j * u j) = 0 := by
    have h := hy_ker
    rw [LinearMap.mem_ker] at h
    simpa only [map_sum, mulMap_tmul] using h
  have hy_mem : (∑ j : Fin d, g j ⊗ₜ[K] u j) ∈ Rn (K := K) (A := A) D := by
    refine mem_Rn_of_sum (K := K) (A := A) g u ?_ hprod_sum
    simpa only [Fintype.card_fin] using hDd
  have hz_eq : z = (∑ j : Fin d, g j ⊗ₜ[K] u j) +
      (z - (∑ i : Fin m, g (head i) ⊗ₜ[K] c i)) := by
    rw [hy_eq]
    abel
  rw [hz_eq]
  exact Submodule.add_mem _ hy_mem hzsub

end GenRankMain

end ZpdPapers

namespace ZpdPapers

section GenRankTheorems

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A finite basis is a nonunital generating family (using words of length one). -/
lemma wordSpan_basis_eq_top [FiniteDimensional K A] :
    wordSpan (K := K) (fun i : Fin (Module.finrank K A) => Module.finBasis K A i) = ⊤ := by
  classical
  apply top_unique
  rw [← Module.Basis.span_eq (Module.finBasis K A)]
  apply Submodule.span_mono
  intro x hx
  rcases hx with ⟨i, rfl⟩
  exact ⟨[i], List.cons_ne_nil _ _, rfl⟩

lemma isGenBy_finrank [FiniteDimensional K A] :
    IsGenBy (K := K) (A := A) (Module.finrank K A) :=
  ⟨fun i => Module.finBasis K A i, wordSpan_basis_eq_top (K := K) (A := A)⟩

/-- In finite dimension, `gen(A)` is attained by a nonunital generating family. -/
lemma isGenBy_gen [FiniteDimensional K A] :
    IsGenBy (K := K) (A := A) (gen (K := K) (A := A)) := by
  classical
  have hex : ∃ d : ℕ, IsGenBy (K := K) (A := A) d :=
    ⟨Module.finrank K A, isGenBy_finrank (K := K) (A := A)⟩
  unfold gen
  rw [dif_pos hex]
  exact Nat.find_spec hex

/-- Theorem `thm:gen-rank`: for a finite-dimensional nonzero (in fact arbitrary
finite-dimensional) associative algebra, `R_d(A) = ker m_A` for every
`d ≥ max {2, gen(A)}`. -/
theorem gen_rank [FiniteDimensional K A] (D : ℕ)
    (hD : max 2 (gen (K := K) (A := A)) ≤ D) :
    Rn (K := K) (A := A) D = LinearMap.ker (mulMap (K := K) (A := A)) := by
  have hD2 : 2 ≤ D := le_trans (le_max_left _ _) hD
  have hDg : gen (K := K) (A := A) ≤ D := le_trans (le_max_right _ _) hD
  obtain ⟨g, hg⟩ := isGenBy_gen (K := K) (A := A)
  exact Rn_eq_ker_of_isGenBy (K := K) (A := A) g hg hD2 hDg

/-- Corollary `cor:nzero-gen`: `n_0(A) ≤ max {2, gen(A)}`. -/
theorem n0_le_max_two_gen [FiniteDimensional K A] :
    n0 (K := K) (A := A) ≤ max 2 (gen (K := K) (A := A)) := by
  let D := max 2 (gen (K := K) (A := A))
  have hD2 : 2 ≤ D := le_max_left _ _
  have hD1 : 1 ≤ D := le_trans (Nat.le_succ 1) hD2
  have hR := gen_rank (K := K) (A := A) D le_rfl
  have hR' : Rn (K := K) (A := A) D =
      LinearMap.ker (tensorMul (mulBilin (K := K) (A := A))) := by
    rw [tensorMul_mulBilin_eq_mulMap]
    exact hR
  exact n0_le (K := K) (A := A) hD1 hR'

/-- Corollary `cor:two-gen`: an algebra generated nonunitally by at most two
elements satisfies `R_2(A) = ker m_A` and `n_0(A) ≤ 2`. -/
theorem two_gen_Rn_two_eq_ker
    (h : ∃ d : ℕ, d ≤ 2 ∧ IsGenBy (K := K) (A := A) d) :
    Rn (K := K) (A := A) 2 = LinearMap.ker (mulMap (K := K) (A := A)) := by
  obtain ⟨d, hd, g, hg⟩ := h
  exact Rn_eq_ker_of_isGenBy (K := K) (A := A) g hg le_rfl hd

theorem two_gen_n0_le_two
    (h : ∃ d : ℕ, d ≤ 2 ∧ IsGenBy (K := K) (A := A) d) :
    n0 (K := K) (A := A) ≤ 2 := by
  have hR := two_gen_Rn_two_eq_ker (K := K) (A := A) h
  have hR' : Rn (K := K) (A := A) 2 =
      LinearMap.ker (tensorMul (mulBilin (K := K) (A := A))) := by
    rw [tensorMul_mulBilin_eq_mulMap]
    exact hR
  exact n0_le (K := K) (A := A) (Nat.le_succ 1) hR'

/-- Corollary `cor:two-gen-zpd`: a nonunitally two-generated algebra has
`M_2(A)` zero product determined. -/
theorem two_gen_matrix_two_isZPD
    (h : ∃ d : ℕ, d ≤ 2 ∧ IsGenBy (K := K) (A := A) d) :
    IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) A) := by
  rw [matrix_isZPD_iff (K := K) (A := A) 2 (le_refl 2)]
  exact two_gen_Rn_two_eq_ker (K := K) (A := A) h

end GenRankTheorems

end ZpdPapers
