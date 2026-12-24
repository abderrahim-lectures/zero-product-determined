import Research.Zpd.NonunitalPapers

/-!
# Direction F: minimal nonunital matrix counterexamples and `d_min`

This file belongs to member `m6` of swarm `smy1fuai4`.
It formalizes, for finite-dimensional nonunital associative algebras over a
field:

* the power filtration `A^k` and `lem:nilpotent-gen`:
  `gen(A) = dim_K (A / A^2)` for nilpotent `A`;
* the definition of `d_min(K)` and the proved upper bound `d_min(K) ≤ 8`;
* conditional forms of `thm:general-bounds` and `thm:dmin-eight`;
* the `R_2`-form duality and the nilpotent codimension-one factor theorem
  used in the paper's dimension-seven analysis.

All proofs use only `propext`, `Classical.choice` and `Quot.sound`.
-/

open scoped TensorProduct
open Research.Zpd ZpdPapers

set_option linter.unusedSectionVars false

namespace Zpd.MinimalF

/-! ## List products and the power filtration `A^k` -/

section ListProd

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]

/-- Product of a nonempty list in a nonunital ring, parenthesised on the right;
the empty list is mapped to `0` (unused).  This is the list version of
`ZpdPapers.wordVal`. -/
def listProd : List A → A
  | [] => 0
  | a :: t =>
      match t with
      | [] => a
      | _ => a * listProd t

@[simp] lemma listProd_nil : listProd ([] : List A) = 0 := rfl

@[simp] lemma listProd_single (a : A) : listProd [a] = a := rfl

lemma listProd_cons_of_ne_nil {a : A} {t : List A} (ht : t ≠ []) :
    listProd (a :: t) = a * listProd t := by
  cases t with
  | nil => exact (ht rfl).elim
  | cons b u => rfl

/-- Splitting a list product along a concatenation of two nonempty lists. -/
lemma listProd_append {l₁ l₂ : List A} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    listProd (l₁ ++ l₂) = listProd l₁ * listProd l₂ := by
  induction l₁ with
  | nil => exact (h₁ rfl).elim
  | cons a t ih =>
      cases t with
      | nil =>
          simpa only [List.singleton_append, listProd_single] using
            (listProd_cons_of_ne_nil (a := a) (t := l₂) h₂)
      | cons b u =>
          have htu : (b :: u) ≠ [] := List.cons_ne_nil b u
          have htuApp : ((b :: u) ++ l₂) ≠ [] :=
            List.append_ne_nil_of_left_ne_nil htu l₂
          calc
            listProd ((a :: b :: u) ++ l₂)
                = listProd (a :: ((b :: u) ++ l₂)) := rfl
            _ = a * listProd ((b :: u) ++ l₂) :=
                  listProd_cons_of_ne_nil htuApp
            _ = a * (listProd (b :: u) * listProd l₂) := by
                  rw [ih htu]
            _ = (a * listProd (b :: u)) * listProd l₂ :=
                  (mul_assoc a (listProd (b :: u)) (listProd l₂)).symm
            _ = listProd (a :: b :: u) * listProd l₂ := by
                  rw [listProd_cons_of_ne_nil htu]

end ListProd

section Powers

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]

/-- `A^k` as the span of products of lists of length at least `k`. -/
noncomputable def powSubmodule (k : ℕ) : Submodule K A :=
  Submodule.span K {x : A | ∃ l : List A, k ≤ l.length ∧ x = listProd l}

lemma mem_powSubmodule_of_list {k : ℕ} {l : List A} (hl : k ≤ l.length) :
    listProd l ∈ powSubmodule (K := K) (A := A) k :=
  Submodule.subset_span ⟨l, hl, rfl⟩

lemma powSubmodule_antitone {a b : ℕ} (h : a ≤ b) :
    powSubmodule (K := K) (A := A) b ≤ powSubmodule (K := K) (A := A) a := by
  apply Submodule.span_mono
  rintro x ⟨l, hl, rfl⟩
  exact ⟨l, le_trans h hl, rfl⟩

/-- `A^1 = A`. -/
lemma powSubmodule_one : powSubmodule (K := K) (A := A) 1 = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro a
  apply Submodule.subset_span
  exact ⟨[a], Nat.le_refl 1, rfl⟩

/-- `A^0 = A`, with `0` included via the empty list. -/
lemma powSubmodule_zero : powSubmodule (K := K) (A := A) 0 = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro a
  apply Submodule.subset_span
  exact ⟨[a], Nat.zero_le 1, rfl⟩

lemma powSubmodule_succ_le (k : ℕ) :
    powSubmodule (K := K) (A := A) (k + 1) ≤ powSubmodule (K := K) (A := A) k :=
  powSubmodule_antitone (Nat.le_succ k)

section MulPow

variable [IsScalarTower K A A] [SMulCommClass K A A]

/-- Product of an element of `A^i` and an element of `A^j` lies in `A^{i+j}`. -/
lemma mul_mem_powSubmodule {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {x y : A} (hx : x ∈ powSubmodule (K := K) (A := A) i)
    (hy : y ∈ powSubmodule (K := K) (A := A) j) :
    x * y ∈ powSubmodule (K := K) (A := A) (i + j) := by
  classical
  have key : ∀ x ∈ powSubmodule (K := K) (A := A) i,
      ∀ y ∈ powSubmodule (K := K) (A := A) j,
        x * y ∈ powSubmodule (K := K) (A := A) (i + j) := by
    intro x hx
    refine Submodule.span_induction
      (p := fun z _ => ∀ y, y ∈ powSubmodule (K := K) (A := A) j →
        z * y ∈ powSubmodule (K := K) (A := A) (i + j))
      ?_ ?_ ?_ ?_ hx
    · intro x hxmem y hy
      obtain ⟨lx, hlx, rfl⟩ := hxmem
      refine Submodule.span_induction
        (p := fun w _ => listProd lx * w ∈ powSubmodule (K := K) (A := A) (i + j))
        ?_ ?_ ?_ ?_ hy
      · intro y hymem
        obtain ⟨ly, hly, rfl⟩ := hymem
        have hlx0 : lx ≠ [] := by
          intro h
          rw [h] at hlx
          exact (Nat.not_le.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hi)) hlx
        have hly0 : ly ≠ [] := by
          intro h
          rw [h] at hly
          exact (Nat.not_le.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)) hly
        rw [← listProd_append hlx0 hly0]
        apply mem_powSubmodule_of_list
        rw [List.length_append]
        exact Nat.add_le_add hlx hly
      · simp only [mul_zero]
        exact Submodule.zero_mem _
      · intro y₁ y₂ _ _ h₁ h₂
        rw [mul_add]
        exact Submodule.add_mem _ h₁ h₂
      · intro c y _ h
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c h
    · intro y _
      simp only [zero_mul]
      exact Submodule.zero_mem _
    · intro x₁ x₂ _ _ h₁ h₂ y hy
      rw [add_mul]
      exact Submodule.add_mem _ (h₁ y hy) (h₂ y hy)
    · intro c x _ h y hy
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c (h y hy)
  exact key x hx y hy

end MulPow

/-- The square `A^2` is the span of all binary products. -/
lemma powSubmodule_two_eq_span_mul :
    powSubmodule (K := K) (A := A) 2 =
      Submodule.span K {x : A | ∃ y z : A, y * z = x} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨l, hl, rfl⟩
    cases l with
    | nil =>
        exact absurd hl (Nat.not_succ_le_zero 1)
    | cons a t =>
        cases t with
        | nil =>
            exact absurd hl (Nat.not_succ_le_self 1)
        | cons b u =>
            refine Submodule.subset_span ⟨a, listProd (b :: u), ?_⟩
            rw [listProd_cons_of_ne_nil (List.cons_ne_nil b u)]
  · apply Submodule.span_le.mpr
    rintro x ⟨y, z, rfl⟩
    have hmem : y * z = listProd [y, z] := rfl
    rw [hmem]
    apply mem_powSubmodule_of_list
    exact Nat.le_refl 2

end Powers

/-! ## The generating number and list words -/

section WordVal

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

lemma wordVal_eq_listProd_map {d : ℕ} (g : Fin d → A) (w : List (Fin d)) :
    wordVal g w = listProd (w.map g) := by
  induction w with
  | nil => rfl
  | cons i t ih =>
      cases t with
      | nil => rfl
      | cons j u =>
          simp only [wordVal, List.map_cons]
          rw [listProd_cons_of_ne_nil (List.cons_ne_nil _ _)]
          exact congrArg (fun z => g i * z) ih

lemma wordVal_mem_powSubmodule {d : ℕ} (g : Fin d → A) {w : List (Fin d)}
    {k : ℕ} (hk : k ≤ w.length) :
    wordVal g w ∈ powSubmodule (K := K) (A := A) k := by
  rw [wordVal_eq_listProd_map]
  apply mem_powSubmodule_of_list
  rw [List.length_map]
  exact hk

lemma wordVal_append {d : ℕ} (g : Fin d → A) {w₁ w₂ : List (Fin d)}
    (h₁ : w₁ ≠ []) (h₂ : w₂ ≠ []) :
    wordVal g (w₁ ++ w₂) = wordVal g w₁ * wordVal g w₂ := by
  rw [wordVal_eq_listProd_map, wordVal_eq_listProd_map, wordVal_eq_listProd_map,
    List.map_append]
  apply listProd_append
  · intro h
    exact h₁ (List.map_eq_nil_iff.mp h)
  · intro h
    exact h₂ (List.map_eq_nil_iff.mp h)

lemma wordVal_single_mem_wordSpan {d : ℕ} (g : Fin d → A) (i : Fin d) :
    g i ∈ wordSpan (K := K) g := by
  have h : wordVal g [i] = g i := rfl
  rw [← h]
  exact Submodule.subset_span ⟨[i], List.cons_ne_nil i [], rfl⟩

/-- `wordSpan g` is closed under multiplication. -/
lemma mul_mem_wordSpan {d : ℕ} (g : Fin d → A) {x y : A}
    (hx : x ∈ wordSpan (K := K) g) (hy : y ∈ wordSpan (K := K) g) :
    x * y ∈ wordSpan (K := K) g := by
  classical
  have key : ∀ x ∈ wordSpan (K := K) g,
      ∀ y ∈ wordSpan (K := K) g, x * y ∈ wordSpan (K := K) g := by
    intro x hx
    refine Submodule.span_induction
      (p := fun z _ => ∀ y ∈ wordSpan (K := K) g, z * y ∈ wordSpan (K := K) g)
      ?_ ?_ ?_ ?_ hx
    · intro x hxmem
      obtain ⟨wx, hwx, rfl⟩ := hxmem
      intro y hy
      refine Submodule.span_induction
        (p := fun w _ => wordVal g wx * w ∈ wordSpan (K := K) g)
        ?_ ?_ ?_ ?_ hy
      · intro y hymem
        obtain ⟨wy, hwy, rfl⟩ := hymem
        rw [← wordVal_append g hwx hwy]
        exact Submodule.subset_span
          ⟨wx ++ wy, List.append_ne_nil_of_left_ne_nil hwx wy, rfl⟩
      · rw [mul_zero]
        exact Submodule.zero_mem _
      · intro y₁ y₂ _ _ h₁ h₂
        rw [mul_add]
        exact Submodule.add_mem _ h₁ h₂
      · intro c y _ h
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c h
    · intro y _
      rw [zero_mul]
      exact Submodule.zero_mem _
    · intro x₁ x₂ _ _ h₁ h₂ y hy
      rw [add_mul]
      exact Submodule.add_mem _ (h₁ y hy) (h₂ y hy)
    · intro c x _ h y hy
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c (h y hy)
  exact key x hx y hy

end WordVal

/-! ## Existence and minimality of `gen` -/

section Gen

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Every finite-dimensional algebra is generated by finitely many elements. -/
lemma gen_exists [FiniteDimensional K A] : ∃ d : ℕ, IsGenBy (K := K) (A := A) d := by
  classical
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := K) (M := A)
  refine ⟨n, s, ?_⟩
  apply top_le_iff.mp ?_
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro x ⟨i, rfl⟩
  exact wordVal_single_mem_wordSpan (K := K) s i

lemma gen_spec [FiniteDimensional K A] : IsGenBy (K := K) (A := A) (gen (K := K) (A := A)) := by
  classical
  unfold gen
  rw [dif_pos (gen_exists (K := K) (A := A))]
  exact Nat.find_spec (gen_exists (K := K) (A := A))

lemma gen_le [FiniteDimensional K A] {d : ℕ} (h : IsGenBy (K := K) (A := A) d) :
    gen (K := K) (A := A) ≤ d := by
  classical
  unfold gen
  rw [dif_pos (gen_exists (K := K) (A := A))]
  exact Nat.find_min' (gen_exists (K := K) (A := A)) h

/-- If `A` is generated by `d` elements, then `dim_K (A / A^2) ≤ d`. -/
lemma finrank_quotient_sq_le_of_isGenBy [FiniteDimensional K A]
    {d : ℕ} (h : IsGenBy (K := K) (A := A) d) :
    Module.finrank K (A ⧸ powSubmodule (K := K) (A := A) 2) ≤ d := by
  classical
  obtain ⟨g, hg⟩ := h
  let P : Submodule K A := powSubmodule (K := K) (A := A) 2
  let q : A →ₗ[K] A ⧸ P := Submodule.mkQ P
  have hspan : Submodule.span K (Set.range (fun i : Fin d => q (g i))) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro z
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective P z
    change q a ∈ Submodule.span K (Set.range (fun i : Fin d => q (g i)))
    have ha : a ∈ wordSpan (K := K) g := by
      rw [hg]
      exact Submodule.mem_top
    have key : ∀ x ∈ wordSpan (K := K) g,
        q x ∈ Submodule.span K (Set.range (fun i : Fin d => q (g i))) := by
      intro x hx
      refine Submodule.span_induction
        (p := fun z _ => q z ∈ Submodule.span K (Set.range (fun i : Fin d => q (g i))))
        ?_ ?_ ?_ ?_ hx
      · intro x hxmem
        obtain ⟨w, hw, rfl⟩ := hxmem
        cases w with
        | nil => exact (hw rfl).elim
        | cons i t =>
            cases t with
            | nil =>
                have hval : wordVal g [i] = g i := rfl
                rw [hval]
                exact Submodule.subset_span ⟨i, rfl⟩
            | cons j u =>
                have hlen : 2 ≤ (i :: j :: u).length := by
                  simp only [List.length_cons]
                  exact Nat.le_add_left 2 u.length
                have hmem : wordVal g (i :: j :: u) ∈ P :=
                  wordVal_mem_powSubmodule g hlen
                have hq0 : q (wordVal g (i :: j :: u)) = 0 := by
                  change Submodule.Quotient.mk (wordVal g (i :: j :: u)) = 0
                  rw [Submodule.Quotient.mk_eq_zero]
                  exact hmem
                rw [hq0]
                exact Submodule.zero_mem _
      · change q 0 ∈ _
        rw [map_zero]
        exact Submodule.zero_mem _
      · intro x y _ _ hx' hy'
        rw [map_add]
        exact Submodule.add_mem _ hx' hy'
      · intro c x _ hx'
        rw [map_smul]
        exact Submodule.smul_mem _ c hx'
    exact key a ha
  let f : (Fin d → K) →ₗ[K] (A ⧸ P) :=
    Fintype.linearCombination K (fun i : Fin d => q (g i))
  have hf : Function.Surjective f := by
    intro z
    have hz : z ∈ Submodule.span K (Set.range (fun i : Fin d => q (g i))) := by
      rw [hspan]
      exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c, hc⟩ := hz
    refine ⟨c, ?_⟩
    change Fintype.linearCombination K (fun i : Fin d => q (g i)) c = z
    rw [Fintype.linearCombination_apply]
    exact hc
  have hle := LinearMap.finrank_le_finrank_of_surjective (R := K) hf
  simpa only [Module.finrank_fin_fun] using hle

/-- Lifting a basis of `A/A^2` gives a nonunital generating set when `A` is
nilpotent. -/
lemma exists_isGenBy_finrank_quotient_sq [FiniteDimensional K A]
    (hnil : ∃ m : ℕ, 1 ≤ m ∧ powSubmodule (K := K) (A := A) m = ⊥) :
    IsGenBy (K := K) (A := A)
      (Module.finrank K (A ⧸ powSubmodule (K := K) (A := A) 2)) := by
  classical
  let P : Submodule K A := powSubmodule (K := K) (A := A) 2
  let q : A →ₗ[K] A ⧸ P := Submodule.mkQ P
  let s : ℕ := Module.finrank K (A ⧸ P)
  let b : Module.Basis (Fin s) K (A ⧸ P) := Module.finBasis K (A ⧸ P)
  have hsurj : ∀ i : Fin s, ∃ a : A, Submodule.Quotient.mk (p := P) a = b i :=
    fun i => Submodule.Quotient.mk_surjective P (b i)
  let g : Fin s → A := fun i => Classical.choose (hsurj i)
  have hg : ∀ i : Fin s, Submodule.Quotient.mk (p := P) (g i) = b i :=
    fun i => Classical.choose_spec (hsurj i)
  refine ⟨g, ?_⟩
  let C : Submodule K A := wordSpan (K := K) g
  have hC_mul : ∀ x ∈ C, ∀ y ∈ C, x * y ∈ C :=
    fun x hx y hy => mul_mem_wordSpan g hx hy
  -- Every element of `A` is congruent modulo `A^2` to an element of `C`.
  have hA_le : ∀ a : A, a ∈ C ⊔ P := by
    intro a
    let qa : A ⧸ P := Submodule.Quotient.mk (p := P) a
    have hrepr := b.sum_repr qa
    let coeff : Fin s → K := fun i => (b.repr qa) i
    have hqg : ∀ i : Fin s, q (g i) = b i := fun i => hg i
    have hsum_basis : ∑ i : Fin s, coeff i • q (g i) = ∑ i : Fin s, coeff i • b i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hqg i]
    have hsum_qa : ∑ i : Fin s, coeff i • q (g i) = qa := by
      rw [hsum_basis]
      exact hrepr
    let c : A := ∑ i : Fin s, coeff i • g i
    have hcC : c ∈ C := by
      apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ (coeff i) (wordVal_single_mem_wordSpan (K := K) g i)
    have hdiff_mk : q (a - c) = 0 := by
      rw [map_sub]
      change qa - q c = 0
      have hc : q c = ∑ i : Fin s, coeff i • b i := by
        change q (∑ i : Fin s, coeff i • g i) = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, hqg i]
      have hqa : qa = ∑ i : Fin s, coeff i • b i := hsum_qa.symm.trans hsum_basis
      rw [hc, hqa, sub_self]
    have hdiff : a - c ∈ P := by
      have hmk : Submodule.Quotient.mk (p := P) (a - c) = 0 := hdiff_mk
      exact (Submodule.Quotient.mk_eq_zero P).mp hmk
    have ha_eq : a = c + (a - c) := by abel
    rw [ha_eq]
    exact Submodule.add_mem_sup hcC hdiff
  -- Induction step `A = C + A^k → A = C + A^{k+1}` for `k ≥ 2`.
  have hprod : ∀ k : ℕ, 2 ≤ k →
      (∀ a : A, a ∈ C ⊔ powSubmodule (K := K) (A := A) k) →
      ∀ x y : A, x * y ∈ C ⊔ powSubmodule (K := K) (A := A) (k + 1) := by
    intro k hk hAk x y
    rcases Submodule.mem_sup.mp (hAk x) with ⟨cx, hcxC, wx, hwx, hx_eq⟩
    rcases Submodule.mem_sup.mp (hAk y) with ⟨cy, hcyC, wy, hwy, hy_eq⟩
    have h1 : cx * cy ∈ C := hC_mul cx hcxC cy hcyC
    have hk1 : 1 ≤ k := le_trans (Nat.le_succ 1) hk
    have hcxA : cx ∈ powSubmodule (K := K) (A := A) 1 := by
      rw [powSubmodule_one]; exact Submodule.mem_top
    have hcyA : cy ∈ powSubmodule (K := K) (A := A) 1 := by
      rw [powSubmodule_one]; exact Submodule.mem_top
    have h2 : cx * wy ∈ powSubmodule (K := K) (A := A) (1 + k) :=
      mul_mem_powSubmodule (K := K) (A := A) (Nat.le_refl 1) hk1 hcxA hwy
    have h3 : wx * cy ∈ powSubmodule (K := K) (A := A) (k + 1) :=
      mul_mem_powSubmodule (K := K) (A := A) hk1 (Nat.le_refl 1) hwx hcyA
    have h4 : wx * wy ∈ powSubmodule (K := K) (A := A) (k + 1) := by
      have h := mul_mem_powSubmodule (K := K) (A := A) hk1 hk1 hwx hwy
      have hle : k + 1 ≤ k + k := by
        exact Nat.add_le_add_left hk1 k
      exact powSubmodule_antitone hle h
    have h2' : cx * wy ∈ C ⊔ powSubmodule (K := K) (A := A) (k + 1) := by
      have h2eq : (1 + k) = k + 1 := Nat.add_comm 1 k
      rw [h2eq] at h2
      exact Submodule.mem_sup_right h2
    have h3' : wx * cy ∈ C ⊔ powSubmodule (K := K) (A := A) (k + 1) :=
      Submodule.mem_sup_right h3
    have h4' : wx * wy ∈ C ⊔ powSubmodule (K := K) (A := A) (k + 1) :=
      Submodule.mem_sup_right h4
    have hxy : x * y = cx * cy + (cx * wy + (wx * cy + wx * wy)) := by
      rw [← hx_eq, ← hy_eq]
      calc
        (cx + wx) * (cy + wy) = cx * cy + cx * wy + (wx * cy + wx * wy) := by
          rw [add_mul, mul_add, mul_add]
        _ = cx * cy + (cx * wy + (wx * cy + wx * wy)) := by abel
    rw [hxy]
    exact Submodule.add_mem (C ⊔ powSubmodule (K := K) (A := A) (k + 1))
      (Submodule.mem_sup_left h1)
      (Submodule.add_mem _ h2' (Submodule.add_mem _ h3' h4'))
  have hle : ∀ k : ℕ, 2 ≤ k →
      ∀ a : A, a ∈ C ⊔ powSubmodule (K := K) (A := A) k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hA_le
    | succ k hk ih =>
        intro a
        rcases Submodule.mem_sup.mp (hA_le a) with ⟨c, hcC, p, hpP, rfl⟩
        have hp_mem : p ∈ C ⊔ powSubmodule (K := K) (A := A) (k + 1) := by
          change p ∈ powSubmodule (K := K) (A := A) 2 at hpP
          rw [powSubmodule_two_eq_span_mul] at hpP
          refine Submodule.span_induction
            (p := fun z _ => z ∈ C ⊔ powSubmodule (K := K) (A := A) (k + 1))
            ?_ ?_ ?_ ?_ hpP
          · intro z hzmem
            obtain ⟨x, y, rfl⟩ := hzmem
            exact hprod k hk ih x y
          · exact Submodule.zero_mem _
          · intro z₁ z₂ _ _ h₁ h₂
            exact Submodule.add_mem _ h₁ h₂
          · intro c0 z _ hz
            rcases Submodule.mem_sup.mp hz with ⟨u, huC, v, hvP, rfl⟩
            have hsm : c0 • u ∈ C := Submodule.smul_mem _ c0 huC
            have hsp : c0 • v ∈ powSubmodule (K := K) (A := A) (k + 1) :=
              Submodule.smul_mem _ c0 hvP
            rw [smul_add]
            exact Submodule.add_mem (C ⊔ powSubmodule (K := K) (A := A) (k + 1))
              (Submodule.mem_sup_left hsm) (Submodule.mem_sup_right hsp)
        exact Submodule.add_mem (C ⊔ powSubmodule (K := K) (A := A) (k + 1))
          (Submodule.mem_sup_left hcC) hp_mem
  obtain ⟨m, hm1, hm0⟩ := hnil
  have hA_le_C : ∀ a : A, a ∈ C := by
    intro a
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · -- `m = 1`: the algebra is trivial and every element is `0 ∈ C`.
      have hm : m = 1 :=
        Nat.le_antisymm (Nat.le_of_lt_succ hlt) hm1
      have ha : a ∈ (⊥ : Submodule K A) := by
        have htop : a ∈ powSubmodule (K := K) (A := A) 1 := by
          rw [powSubmodule_one]
          exact Submodule.mem_top
        have heq : powSubmodule (K := K) (A := A) 1 = ⊥ := by
          rw [← hm]
          exact hm0
        rw [heq] at htop
        exact htop
      have h0 : a = 0 := (Submodule.mem_bot K).mp ha
      rw [h0]
      exact Submodule.zero_mem _
    · have hm2 : 2 ≤ m := hge
      have ha := hle m hm2 a
      rcases Submodule.mem_sup.mp ha with ⟨c, hcC, z, hzP, hsum⟩
      have hz0 : z = 0 := by
        rw [hm0] at hzP
        exact (Submodule.mem_bot K).mp hzP
      rw [hz0, add_zero] at hsum
      rw [← hsum]
      exact hcC
  apply top_le_iff.mp
  intro a _
  exact hA_le_C a

/-- `lem:nilpotent-gen`: for a nonzero finite-dimensional nilpotent
associative algebra, the nonunital generation number equals
`dim_K (A / A^2)`. -/
theorem nilpotent_gen_eq [FiniteDimensional K A]
    (hnil : ∃ m : ℕ, 1 ≤ m ∧ powSubmodule (K := K) (A := A) m = ⊥) :
    gen (K := K) (A := A) =
      Module.finrank K (A ⧸ powSubmodule (K := K) (A := A) 2) := by
  classical
  apply le_antisymm
  · exact gen_le (K := K) (A := A) (exists_isGenBy_finrank_quotient_sq (K := K) hnil)
  · exact finrank_quotient_sq_le_of_isGenBy (K := K) (gen_spec (K := K) (A := A))

end Gen

/-! ## The minimal counterexample dimension `d_min` and the upper bound 8 -/

section DMin

universe u

/-- Bundled finite-dimensional nonunital associative `K`-algebras.
This avoids universe/typeclass clutter when quantifying over all algebras in the
definition of `d_min(K)`. -/
structure CounterAlg (K : Type u) [Field K] where
  carrier : Type u
  [ring : NonUnitalRing carrier]
  [module : Module K carrier]
  [tower : IsScalarTower K carrier carrier]
  [comm : SMulCommClass K carrier carrier]
  [finite : FiniteDimensional K carrier]

attribute [instance] CounterAlg.ring CounterAlg.module CounterAlg.tower
  CounterAlg.comm CounterAlg.finite

/-- `C` is a counterexample: its `2 × 2` matrix algebra is not zpd. -/
def CounterAlg.IsCounterexample {K : Type u} [Field K] (C : CounterAlg K) : Prop :=
  ¬ IsZPDAlgebra (K := K) (A := Matrix (Fin 2) (Fin 2) C.carrier)

/-- There exists an associative `K`-algebra of dimension `d` whose `2 × 2`
matrix algebra is not zpd. -/
def HasCounterexampleDim (K : Type u) [Field K] (d : ℕ) : Prop :=
  ∃ C : CounterAlg K, Module.finrank K C.carrier = d ∧ C.IsCounterexample

/-- The eight-dimensional counterexample `A_3 = CounterAlgebra K 3`. -/
noncomputable def counterAlgA3 (K : Type u) [Field K] : CounterAlg K where
  carrier := CounterAlgebra K 3
  ring := inferInstance
  module := inferInstance
  tower := inferInstance
  comm := inferInstance
  finite := inferInstance

theorem counterAlgA3_isCounterexample (K : Type u) [Field K] :
    (counterAlgA3 K).IsCounterexample := by
  change ¬ IsZPDAlgebra (K := K)
    (A := Matrix (Fin 2) (Fin 2) (CounterAlgebra K 3))
  exact thm_counterexample (K := K) 2 (le_refl 2)

theorem counterAlgA3_finrank (K : Type u) [Field K] :
    Module.finrank K (counterAlgA3 K).carrier = 8 := by
  change Module.finrank K (CounterAlgebra K 3) = 8
  rw [finrank_CounterAlgebra K 3 (Nat.succ_pos 2)]

theorem hasCounterexampleDim_eight (K : Type u) [Field K] :
    HasCounterexampleDim K 8 :=
  ⟨counterAlgA3 K, counterAlgA3_finrank K, counterAlgA3_isCounterexample K⟩

/-- Existence of at least one finite-dimensional counterexample (over every
field) gives `d_min(K)` by minimization. -/
theorem exists_hasCounterexampleDim (K : Type u) [Field K] :
    ∃ d : ℕ, HasCounterexampleDim K d :=
  ⟨8, hasCounterexampleDim_eight K⟩

/-- `d_min(K)`: the minimal dimension of a finite-dimensional associative
`K`-algebra `A` with `M_2(A)` not zpd. -/
noncomputable def dMin (K : Type u) [Field K] : ℕ := by
  classical
  exact if h : ∃ d : ℕ, HasCounterexampleDim K d then Nat.find h else 0

lemma dMin_spec (K : Type u) [Field K] : HasCounterexampleDim K (dMin K) := by
  classical
  unfold dMin
  rw [dif_pos (exists_hasCounterexampleDim K)]
  exact Nat.find_spec (exists_hasCounterexampleDim K)

lemma dMin_le {K : Type u} [Field K] {d : ℕ} (h : HasCounterexampleDim K d) :
    dMin K ≤ d := by
  classical
  unfold dMin
  rw [dif_pos (exists_hasCounterexampleDim K)]
  exact Nat.find_min' (exists_hasCounterexampleDim K) h

/-- The upper bound half of `thm:general-bounds`: `d_min(K) ≤ 8`. -/
theorem dMin_le_eight (K : Type u) [Field K] : dMin K ≤ 8 :=
  dMin_le (hasCounterexampleDim_eight K)

/-- The upper bound half of `thm:dmin-eight` in the structural form used by
the paper: if every dimension-`7` counterexample is nilpotent with
`dim A^2 = 5`, and two-generated algebras have zpd `2 × 2` matrix algebras,
then `d_min(K) = 8`.

The hypotheses `hseven`, `hstructure`, `htwogen` are exactly the conclusions of
`thm:general-bounds`, `lem:nilpotent-gen` and `cor:two-gen-zpd` combined. -/
theorem dMin_eq_eight_of_dim7_structure (K : Type u) [Field K]
    (hseven : ∀ d : ℕ, HasCounterexampleDim K d → 7 ≤ d)
    (hstructure : ∀ C : CounterAlg K, Module.finrank K C.carrier = 7 →
      C.IsCounterexample →
        (∃ m : ℕ, 1 ≤ m ∧
            powSubmodule (K := K) (A := C.carrier) m = ⊥) ∧
          Module.finrank K (powSubmodule (K := K) (A := C.carrier) 2) = 5)
    (htwogen : ∀ C : CounterAlg K,
      gen (K := K) (A := C.carrier) ≤ 2 → ¬ C.IsCounterexample) :
    dMin K = 8 := by
  classical
  have hle : dMin K ≤ 8 := dMin_le_eight K
  have hge : 8 ≤ dMin K := by
    apply not_lt.mp
    intro hlt8
    have h7le : 7 ≤ dMin K := hseven (dMin K) (dMin_spec K)
    have hdmin7 : dMin K = 7 :=
      le_antisymm (Nat.le_of_lt_succ hlt8) h7le
    obtain ⟨C, hdim, hnot⟩ := dMin_spec K
    have hdim7 : Module.finrank K C.carrier = 7 := by
      rw [hdim, hdmin7]
    obtain ⟨⟨m, hm1, hm0⟩, hsq⟩ := hstructure C hdim7 hnot
    have hgen := nilpotent_gen_eq (K := K) (A := C.carrier) ⟨m, hm1, hm0⟩
    have hquot : Module.finrank K
        (C.carrier ⧸ powSubmodule (K := K) (A := C.carrier) 2) = 2 := by
      rw [Submodule.finrank_quotient, hdim7, hsq]
    have hgen_le : gen (K := K) (A := C.carrier) ≤ 2 := by
      rw [hgen, hquot]
    exact htwogen C hgen_le hnot
  exact le_antisymm hle hge

/-- Statement of `thm:general-bounds` as a proposition. -/
def thm_general_bounds_statement (K : Type u) [Field K] : Prop :=
  7 ≤ dMin K ∧ dMin K ≤ 8

/-- Statement of `thm:dmin-eight` as a proposition. -/
def thm_dmin_eight_statement (K : Type u) [Field K] : Prop :=
  dMin K = 8

/-- The upper bound component proved unconditionally. -/
theorem thm_general_bounds_upper (K : Type u) [Field K] :
    dMin K ≤ 8 :=
  dMin_le_eight K

end DMin

/-! ## The `R_2`-form duality of the dimension-seven analysis -/

section R2FormDuality

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A bilinear form satisfying the three `R_2`-form conditions (4.3)--(4.5) of
the paper. -/
structure IsR2Form (B : A →ₗ[K] A →ₗ[K] K) : Prop where
  zero_prod : ∀ x y : A, x * y = 0 → B x y = 0
  two_prod : ∀ x y u v : A, x * y + u * v = 0 → B x y + B u v = 0
  assoc : ∀ x y z : A, B (x * y) z = B x (y * z)

/-- A form is factorized when it vanishes on the multiplication kernel
(equivalently, `B(x,y) = η(xy)` for a linear functional `η`). -/
def IsFactorized (B : A →ₗ[K] A →ₗ[K] K) : Prop :=
  ∃ η : A →ₗ[K] K, ∀ x y : A, B x y = η (x * y)

lemma tmul_mem_Rn_two_of_mul_eq_zero {x y : A} (h : x * y = 0) :
    x ⊗ₜ[K] y ∈ Rn (K := K) (A := A) 2 :=
  Rn_mono (K := K) (A := A) (Nat.le_succ 1) (tmul_mem_Rn_one (K := K) h)

lemma sum_two_tmul_mem_Rn_two {x y u v : A} (h : x * y + u * v = 0) :
    x ⊗ₜ[K] y + u ⊗ₜ[K] v ∈ Rn (K := K) (A := A) 2 := by
  refine Submodule.subset_span ⟨2, Nat.le_refl 2,
    (![x, u] : Fin 2 → A), (![y, v] : Fin 2 → A), ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    change x * y + u * v = 0
    exact h
  · rw [Fin.sum_univ_two]
    rfl

lemma assoc_tmul_mem_Rn_two (x y z : A) :
    (x * y) ⊗ₜ[K] z + (-x) ⊗ₜ[K] (y * z) ∈ Rn (K := K) (A := A) 2 := by
  refine Submodule.subset_span ⟨2, Nat.le_refl 2,
    (![x * y, -x] : Fin 2 → A), (![z, y * z] : Fin 2 → A), ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    change (x * y) * z + (-x) * (y * z) = 0
    rw [neg_mul, mul_assoc, add_neg_cancel]
  · rw [Fin.sum_univ_two]
    rfl

/-- Every `R_2`-form vanishes on `R_2(A)`. -/
lemma r2Form_vanishes_Rn_two {B : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B) :
    Rn (K := K) (A := A) 2 ≤ LinearMap.ker (TensorProduct.lift B) := by
  rw [Rn, Submodule.span_le]
  rintro t ⟨m, hm, a, b, hprod, rfl⟩
  have hmcases : m = 0 ∨ m = 1 ∨ m = 2 := by
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · rcases Nat.lt_or_ge m 1 with h0 | h1
      · left
        exact Nat.lt_one_iff.mp h0
      · right; left
        exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) h1
    · right; right
      exact Nat.le_antisymm hm hge
  have hsum : TensorProduct.lift B (∑ j : Fin m, a j ⊗ₜ[K] b j) =
      ∑ j : Fin m, B (a j) (b j) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [TensorProduct.lift.tmul]
  change TensorProduct.lift B (∑ j : Fin m, a j ⊗ₜ[K] b j) = 0
  rw [hsum]
  rcases hmcases with rfl | rfl | rfl
  · simp only [Fin.sum_univ_zero]
  · rw [Fin.sum_univ_one]
    have h0 : a 0 * b 0 = 0 := by
      simpa only [Fin.sum_univ_one] using hprod
    exact hB.zero_prod _ _ h0
  · rw [Fin.sum_univ_two]
    have h0 : a 0 * b 0 + a 1 * b 1 = 0 := by
      simpa only [Fin.sum_univ_two] using hprod
    exact hB.two_prod _ _ _ _ h0

/-- Conversely, if the associated functional of `B` vanishes on `R_2(A)`,
then `B` is an `R_2`-form. -/
lemma isR2Form_of_forall_Rn_two_zero (B : A →ₗ[K] A →ₗ[K] K)
    (hB : ∀ t ∈ Rn (K := K) (A := A) 2, TensorProduct.lift B t = 0) :
    IsR2Form B := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have h := hB (x ⊗ₜ[K] y) (tmul_mem_Rn_two_of_mul_eq_zero hxy)
    rwa [TensorProduct.lift.tmul] at h
  · intro x y u v huv
    have h := hB (x ⊗ₜ[K] y + u ⊗ₜ[K] v) (sum_two_tmul_mem_Rn_two huv)
    rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul] at h
    exact h
  · intro x y z
    have h := hB ((x * y) ⊗ₜ[K] z + (-x) ⊗ₜ[K] (y * z))
      (assoc_tmul_mem_Rn_two x y z)
    rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul] at h
    have hneg : B (-x) (y * z) = -B x (y * z) := by
      have hmap := congrArg (fun g : A →ₗ[K] K => g (y * z)) (map_neg B x)
      simpa only [LinearMap.neg_apply] using hmap
    rw [hneg] at h
    have hsub : B (x * y) z - B x (y * z) = 0 := by
      rw [sub_eq_add_neg]
      exact h
    exact sub_eq_zero.mp hsub

/-- `TensorProduct.curry` is inverse to `TensorProduct.lift` on functionals. -/
lemma lift_curry (lam : A ⊗[K] A →ₗ[K] K) :
    TensorProduct.lift (TensorProduct.curry lam) = lam := by
  apply TensorProduct.ext'
  intro x y
  rw [TensorProduct.lift.tmul, TensorProduct.curry_apply]

/-- If `B` vanishes on `ker μ_A`, then it factors through multiplication. -/
lemma isFactorized_of_ker_le_ker_formFunctional {B : A →ₗ[K] A →ₗ[K] K}
    (h : LinearMap.ker (mulMap (K := K) (A := A)) ≤
      LinearMap.ker (TensorProduct.lift B)) :
    IsFactorized B := by
  classical
  let M := mulMap (K := K) (A := A)
  let beta := TensorProduct.lift B
  let betaBar := Submodule.liftQ (LinearMap.ker M) beta h
  let e := LinearMap.quotKerEquivRange M
  let f : LinearMap.range M →ₗ[K] K :=
    betaBar.comp (e.symm : (LinearMap.range M) →ₗ[K]
      ((A ⊗[K] A) ⧸ LinearMap.ker M))
  obtain ⟨eta, heta⟩ := LinearMap.exists_extend (p := LinearMap.range M) f
  refine ⟨eta, ?_⟩
  intro x y
  have hmem : x * y ∈ LinearMap.range M :=
    ⟨x ⊗ₜ[K] y, by rw [mulMap_tmul]⟩
  have hetaapp : eta (x * y) = f ⟨x * y, hmem⟩ := by
    have hc := congrArg (fun g : LinearMap.range M →ₗ[K] K => g ⟨x * y, hmem⟩) heta
    change eta ((LinearMap.range M).subtype ⟨x * y, hmem⟩) = f ⟨x * y, hmem⟩ at hc
    rw [Submodule.subtype_apply] at hc
    exact hc
  rw [hetaapp]
  change (B x) y = betaBar (e.symm ⟨x * y, hmem⟩)
  have hsymm : e.symm ⟨x * y, hmem⟩ =
      Submodule.Quotient.mk (p := LinearMap.ker M) (x ⊗ₜ[K] y) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [LinearMap.quotKerEquivRange_apply_mk]
    rw [mulMap_tmul]
  rw [hsymm]
  change (B x) y = betaBar (Submodule.Quotient.mk (p := LinearMap.ker M) (x ⊗ₜ[K] y))
  rw [Submodule.liftQ_apply]
  change (B x) y = TensorProduct.lift B (x ⊗ₜ[K] y)
  rw [TensorProduct.lift.tmul]

/-- If `R_2(A) ⊊ ker μ_A`, there exists a nonfactorized `R_2`-form. -/
theorem exists_isR2Form_not_factorized_of_Rn_lt
    (h : Rn (K := K) (A := A) 2 <
      LinearMap.ker (mulMap (K := K) (A := A))) :
    ∃ B : A →ₗ[K] A →ₗ[K] K, IsR2Form B ∧ ¬ IsFactorized B := by
  classical
  let R := Rn (K := K) (A := A) 2
  let M := mulMap (K := K) (A := A)
  have hnotle : ¬ LinearMap.ker M ≤ R := (lt_iff_le_not_ge.mp h).2
  have hex : ∃ v : A ⊗[K] A, v ∈ LinearMap.ker M ∧ v ∉ R := by
    by_contra hno
    apply hnotle
    intro v hv
    by_contra hvR
    exact hno ⟨v, hv, hvR⟩
  obtain ⟨v, hvker, hvR⟩ := hex
  let Q := (A ⊗[K] A) ⧸ R
  let q : (A ⊗[K] A) →ₗ[K] Q := Submodule.mkQ R
  have hx : q v ≠ 0 := by
    intro h0
    have hmk : Submodule.Quotient.mk (p := R) v = 0 := h0
    exact hvR ((Submodule.Quotient.mk_eq_zero R).mp hmk)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  let lam : A ⊗[K] A →ₗ[K] K := f.comp q
  have hlam_v : lam v = 1 := by
    change f (q v) = 1
    exact hf
  have hlam_R : ∀ t ∈ R, lam t = 0 := by
    intro t ht
    have hqt : q t = 0 := by
      change Submodule.Quotient.mk (p := R) t = 0
      exact (Submodule.Quotient.mk_eq_zero R).mpr ht
    change f (q t) = 0
    rw [hqt, map_zero]
  let B : A →ₗ[K] A →ₗ[K] K := TensorProduct.curry lam
  have hB_tmul : ∀ x y : A, B x y = lam (x ⊗ₜ[K] y) :=
    fun x y => TensorProduct.curry_apply lam x y
  have hlift : TensorProduct.lift B = lam := lift_curry lam
  have hBform : IsR2Form B := by
    apply isR2Form_of_forall_Rn_two_zero
    intro t ht
    rw [hlift]
    exact hlam_R t ht
  refine ⟨B, hBform, ?_⟩
  rintro ⟨eta, heta⟩
  have hBeq : TensorProduct.lift B = eta.comp M := by
    apply TensorProduct.ext'
    intro x y
    rw [TensorProduct.lift.tmul, LinearMap.comp_apply, mulMap_tmul]
    exact heta x y
  have hcontra : (1 : K) = 0 := by
    calc
      (1 : K) = lam v := hlam_v.symm
      _ = (eta.comp M) v := by rw [← hlift, hBeq]
      _ = eta (M v) := rfl
      _ = eta 0 := by rw [LinearMap.mem_ker.mp hvker]
      _ = 0 := map_zero eta
  exact one_ne_zero hcontra

/-- Duality between a strict `R_2`-defect and nonfactorized `R_2`-forms. -/
theorem Rn_two_lt_ker_iff_exists_isR2Form_not_factorized :
    Rn (K := K) (A := A) 2 <
        LinearMap.ker (mulMap (K := K) (A := A)) ↔
      ∃ B : A →ₗ[K] A →ₗ[K] K, IsR2Form B ∧ ¬ IsFactorized B := by
  constructor
  · exact exists_isR2Form_not_factorized_of_Rn_lt
  · rintro ⟨B, hB, hnot⟩
    have hle : Rn (K := K) (A := A) 2 ≤
        LinearMap.ker (mulMap (K := K) (A := A)) :=
      Rn_le_ker (K := K) (A := A) 2
    have hnotge : ¬ LinearMap.ker (mulMap (K := K) (A := A)) ≤
        Rn (K := K) (A := A) 2 := by
      intro hge
      apply hnot
      have hkerle : LinearMap.ker (mulMap (K := K) (A := A)) ≤
          LinearMap.ker (TensorProduct.lift B) := by
        refine le_trans hge ?_
        exact r2Form_vanishes_Rn_two hB
      exact isFactorized_of_ker_le_ker_formFunctional hkerle
    exact lt_iff_le_not_ge.mpr ⟨hle, hnotge⟩

/-- Equivalence between `R_2(A) = ker μ_A` and the factorization of every
`R_2`-form.  This packages the duality used in the paper to show that a
nilpotent algebra of codimension one (`dim A^2 = dim A - 1`) has no defect. -/
theorem Rn_two_eq_ker_iff_forall_isFactorized :
    Rn (K := K) (A := A) 2 = LinearMap.ker (mulMap (K := K) (A := A)) ↔
      ∀ B : A →ₗ[K] A →ₗ[K] K, IsR2Form B → IsFactorized B := by
  constructor
  · intro heq B hB
    have hkerle : LinearMap.ker (mulMap (K := K) (A := A)) ≤
        LinearMap.ker (TensorProduct.lift B) := by
      rw [← heq]
      exact r2Form_vanishes_Rn_two hB
    exact isFactorized_of_ker_le_ker_formFunctional hkerle
  · intro hfac
    have hle : Rn (K := K) (A := A) 2 ≤
        LinearMap.ker (mulMap (K := K) (A := A)) :=
      Rn_le_ker (K := K) (A := A) 2
    have hnotlt : ¬ Rn (K := K) (A := A) 2 <
        LinearMap.ker (mulMap (K := K) (A := A)) := by
      intro hlt
      obtain ⟨B, hB, hnot⟩ := exists_isR2Form_not_factorized_of_Rn_lt hlt
      exact hnot (hfac B hB)
    exact le_antisymm hle (by
      by_contra hge
      exact hnotlt (lt_iff_le_not_ge.mpr ⟨hle, hge⟩))

end R2FormDuality

/-! ## Nilpotence, dimension seven, and the final reduction -/

section NilpotentCorollaries

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A finite-dimensional nonunital associative algebra is nilpotent when some
power `A^m` (`m ≥ 1`) vanishes. -/
def IsNilpotentAlg : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ powSubmodule (K := K) (A := A) m = ⊥

lemma nilpotent_gen_eq_of_isNilpotent [FiniteDimensional K A]
    (hnil : IsNilpotentAlg (K := K) (A := A)) :
    gen (K := K) (A := A) =
      Module.finrank K (A ⧸ powSubmodule (K := K) (A := A) 2) :=
  nilpotent_gen_eq hnil

/-- The dimension-seven, `dim A^2 = 5` nilpotent case always has generation
number `2`; this is the exact input from `lem:nilpotent-gen` used to prove
`thm:dmin-eight` from `cor:two-gen-zpd`. -/
theorem nilpotent_dim7_sq5_gen_eq_two [FiniteDimensional K A]
    (hnil : IsNilpotentAlg (K := K) (A := A))
    (hdim : Module.finrank K A = 7)
    (hsq : Module.finrank K (powSubmodule (K := K) (A := A) 2) = 5) :
    gen (K := K) (A := A) = 2 := by
  rw [nilpotent_gen_eq_of_isNilpotent hnil, Submodule.finrank_quotient, hdim, hsq]

/-- Variant of `dMin_eq_eight_of_dim7_structure` phrased with the bundled
nilpotence predicate `IsNilpotentAlg`. -/
theorem dMin_eq_eight_of_general_bounds_structure (K : Type u) [Field K]
    (hseven : ∀ d : ℕ, HasCounterexampleDim K d → 7 ≤ d)
    (hstructure : ∀ C : CounterAlg K, Module.finrank K C.carrier = 7 →
      C.IsCounterexample →
        IsNilpotentAlg (K := K) (A := C.carrier) ∧
          Module.finrank K (powSubmodule (K := K) (A := C.carrier) 2) = 5)
    (htwogen : ∀ C : CounterAlg K,
      gen (K := K) (A := C.carrier) ≤ 2 → ¬ C.IsCounterexample) :
    dMin K = 8 :=
  dMin_eq_eight_of_dim7_structure K hseven
    (fun C hdim hnot => let ⟨hnil, hsq⟩ := hstructure C hdim hnot
      ⟨hnil, hsq⟩) htwogen

end NilpotentCorollaries

/-! ## Nilpotent algebras of codimension one -/

section NilpotentCodimOne

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- `a^k` (`k ≥ 1`) as a right-associated product of `k` copies of `a`;
`aPow a 0 = 0`. -/
noncomputable def aPow (a : A) (k : ℕ) : A :=
  listProd (List.replicate k a)

@[simp] lemma aPow_zero (a : A) : aPow a 0 = 0 := rfl

@[simp] lemma aPow_one (a : A) : aPow a 1 = a := rfl

lemma aPow_mem_powSubmodule (a : A) (k : ℕ) :
    aPow a k ∈ powSubmodule (K := K) (A := A) k := by
  unfold aPow
  apply mem_powSubmodule_of_list
  rw [List.length_replicate]

/-- Left recursion of the powers for positive exponents. -/
lemma aPow_succ_eq_mul_left (a : A) {k : ℕ} (hk : 1 ≤ k) :
    aPow a (k + 1) = a * aPow a k := by
  unfold aPow
  rw [show List.replicate (k + 1) a = a :: List.replicate k a from rfl]
  rw [listProd_cons_of_ne_nil]
  exact List.ne_nil_of_length_pos (by rw [List.length_replicate]; exact lt_of_lt_of_le Nat.zero_lt_one hk)

/-- Right recursion of the powers for positive exponents. -/
lemma aPow_succ_eq_mul_right (a : A) {k : ℕ} (hk : 1 ≤ k) :
    aPow a (k + 1) = aPow a k * a := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      calc
        aPow a (k + 1 + 1) = a * aPow a (k + 1) :=
          aPow_succ_eq_mul_left a hk1
        _ = a * (aPow a k * a) := by rw [ih]
        _ = (a * aPow a k) * a := (mul_assoc _ _ _).symm
        _ = aPow a (k + 1) * a := by rw [aPow_succ_eq_mul_left a hk]

/-- Powers of one element multiply additively. -/
lemma aPow_mul_aPow (a : A) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    aPow a (i + j) = aPow a i * aPow a j := by
  induction j, hj using Nat.le_induction with
  | base =>
      rw [Nat.add_one, aPow_succ_eq_mul_right a hi, aPow_one]
  | succ j hj ih =>
      have hij : 1 ≤ i + j := le_trans hi (Nat.le_add_right i j)
      have hj1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      calc
        aPow a (i + (j + 1)) = aPow a ((i + j) + 1) := by rw [Nat.add_assoc]
        _ = aPow a (i + j) * a := aPow_succ_eq_mul_right a hij
        _ = (aPow a i * aPow a j) * a := by rw [ih]
        _ = aPow a i * (aPow a j * a) := mul_assoc _ _ _
        _ = aPow a i * aPow a (j + 1) := by
          rw [aPow_succ_eq_mul_right a hj]

lemma smul_mul_smul_eq (c d : K) (x y : A) :
    (c • x) * (d • y) = (c * d) • (x * y) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The power `A^{k+1}` is the span of binary products `x * y` with
`x ∈ A^k` and `y ∈ A`. -/
lemma powSubmodule_succ_eq_span_mul {k : ℕ} (hk : 1 ≤ k) :
    powSubmodule (K := K) (A := A) (k + 1) =
      Submodule.span K {z : A |
        ∃ x ∈ powSubmodule (K := K) (A := A) k,
        ∃ y ∈ powSubmodule (K := K) (A := A) 1, x * y = z} := by
  classical
  apply le_antisymm
  · rw [powSubmodule, Submodule.span_le]
    rintro z ⟨l, hl, rfl⟩
    let l₁ := l.take k
    let l₂ := l.drop k
    have hkl : k ≤ l.length := le_trans (Nat.le_succ k) hl
    have hlen₁ : l₁.length = k := by
      dsimp only [l₁]
      rw [List.length_take]
      exact Nat.min_eq_left hkl
    have hlen₂ : 1 ≤ l₂.length := by
      dsimp only [l₂]
      rw [List.length_drop]
      exact Nat.le_sub_of_add_le (by rwa [Nat.add_comm] at hl)
    have hne₁ : l₁ ≠ [] :=
      List.ne_nil_of_length_pos (by rw [hlen₁]; exact lt_of_lt_of_le Nat.zero_lt_one hk)
    have hne₂ : l₂ ≠ [] :=
      List.ne_nil_of_length_pos (lt_of_lt_of_le Nat.zero_lt_one hlen₂)
    have hsplit : l = l₁ ++ l₂ := (List.take_append_drop k l).symm
    rw [hsplit, listProd_append hne₁ hne₂]
    refine Submodule.subset_span ⟨listProd l₁, ?_, listProd l₂, ?_, rfl⟩
    · apply mem_powSubmodule_of_list
      rw [hlen₁]
    · apply mem_powSubmodule_of_list
      exact hlen₂
  · apply Submodule.span_le.mpr
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact mul_mem_powSubmodule hk (Nat.le_refl 1) hx hy

/-- If `dim A = dim A^2 + 1`, then `A = K a ⊕ A^2` for any `a ∉ A^2`. -/
lemma powSubmodule_one_eq_span_sup_two [FiniteDimensional K A]
    (hcodim : Module.finrank K A =
      Module.finrank K (powSubmodule (K := K) (A := A) 2) + 1)
    {a : A} (ha : a ∉ powSubmodule (K := K) (A := A) 2) :
    (⊤ : Submodule K A) =
      Submodule.span K {a} ⊔ powSubmodule (K := K) (A := A) 2 := by
  classical
  let P : Submodule K A := powSubmodule (K := K) (A := A) 2
  let q : A →ₗ[K] A ⧸ P := Submodule.mkQ P
  have hqdim : Module.finrank K (A ⧸ P) = 1 := by
    rw [Submodule.finrank_quotient]
    change Module.finrank K A - Module.finrank K P = 1
    rw [show Module.finrank K A = Module.finrank K P + 1 from hcodim]
    exact Nat.add_sub_cancel_left _ _
  have hqa : q a ≠ 0 := by
    intro h0
    have hmk : Submodule.Quotient.mk (p := P) a = 0 := h0
    exact ha ((Submodule.Quotient.mk_eq_zero P).mp hmk)
  have hspanq : Submodule.span K {q a} = ⊤ :=
    (finrank_eq_one_iff_of_ne_zero (q a) hqa).mp hqdim
  symm
  apply top_le_iff.mp
  intro x _
  have hxq : q x ∈ Submodule.span K {q a} := by
    rw [hspanq]
    exact Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hxq
  obtain ⟨c, hc⟩ := hxq
  have hmemP : x - c • a ∈ P := by
    have hmk : Submodule.Quotient.mk (p := P) (x - c • a) = 0 := by
      change q (x - c • a) = 0
      rw [map_sub, map_smul, hc, sub_self]
    exact (Submodule.Quotient.mk_eq_zero P).mp hmk
  refine Submodule.mem_sup.mpr
    ⟨c • a, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self a),
      x - c • a, hmemP, ?_⟩
  abel



/-- In a nilpotent algebra of codimension one, the filtration is generated by
the powers of a lift `a` of a basis of `A / A^2`. -/
lemma powSubmodule_eq_span_aPow_sup [FiniteDimensional K A]
    (hcodim : Module.finrank K A =
      Module.finrank K (powSubmodule (K := K) (A := A) 2) + 1)
    {a : A} (ha : a ∉ powSubmodule (K := K) (A := A) 2) :
    ∀ k : ℕ, 1 ≤ k →
      powSubmodule (K := K) (A := A) k =
        Submodule.span K {aPow a k} ⊔
          powSubmodule (K := K) (A := A) (k + 1) := by
  classical
  have hbase : (⊤ : Submodule K A) =
      Submodule.span K {a} ⊔ powSubmodule (K := K) (A := A) 2 :=
    powSubmodule_one_eq_span_sup_two hcodim ha
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      rw [powSubmodule_one]
      simpa only [aPow_one] using hbase
  | succ k hk ih =>
      let Q : Submodule K A :=
        Submodule.span K {aPow a (k + 1)} ⊔
          powSubmodule (K := K) (A := A) (k + 2)
      apply le_antisymm
      · rw [powSubmodule_succ_eq_span_mul hk]
        apply Submodule.span_le.mpr
        rintro z ⟨x, hx, y, hy, rfl⟩
        have hx' : x ∈ Submodule.span K {aPow a k} ⊔
            powSubmodule (K := K) (A := A) (k + 1) := by
          rw [← ih]
          exact hx
        have hy' : y ∈ Submodule.span K {a} ⊔
            powSubmodule (K := K) (A := A) 2 := by
          rw [← hbase]
          exact Submodule.mem_top
        rcases Submodule.mem_sup.mp hx' with ⟨cx, hcx, zx, hzx, hx_eq⟩
        rcases Submodule.mem_sup.mp hy' with ⟨cy, hcy, py, hpy, hy_eq⟩
        rw [Submodule.mem_span_singleton] at hcx hcy
        obtain ⟨c, hcx⟩ := hcx
        obtain ⟨d, hcy⟩ := hcy
        rw [← hx_eq, ← hy_eq, ← hcx, ← hcy]
        have h1 : (c • aPow a k) * (d • a) ∈ Q := by
          have hval : (c • aPow a k) * (d • a) = (c * d) • aPow a (k + 1) := by
            rw [smul_mul_smul_eq, aPow_succ_eq_mul_right a hk]
          rw [hval]
          exact Submodule.mem_sup_left
            (Submodule.smul_mem _ (c * d) (Submodule.mem_span_singleton_self _))
        have h2 : (c • aPow a k) * py ∈ Q := by
          have hval : (c • aPow a k) * py = c • (aPow a k * py) :=
            smul_mul_assoc c (aPow a k) py
          have hmem : aPow a k * py ∈
              powSubmodule (K := K) (A := A) (k + 2) :=
            mul_mem_powSubmodule hk (Nat.le_succ 1)
              (aPow_mem_powSubmodule (K := K) (A := A) a k) hpy
          rw [hval]
          exact Submodule.mem_sup_right (Submodule.smul_mem _ c hmem)
        have h3 : zx * (d • a) ∈ Q := by
          have hval : zx * (d • a) = d • (zx * a) :=
            mul_smul_comm d zx a
          have ha_mem : a ∈ powSubmodule (K := K) (A := A) 1 := by
            rw [powSubmodule_one]
            exact Submodule.mem_top
          have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
          have hmem : zx * a ∈ powSubmodule (K := K) (A := A) (k + 2) :=
            mul_mem_powSubmodule hk1 (Nat.le_refl 1) hzx ha_mem
          rw [hval]
          exact Submodule.mem_sup_right (Submodule.smul_mem _ d hmem)
        have h4 : zx * py ∈ Q := by
          have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
          have hmem : zx * py ∈ powSubmodule (K := K) (A := A) (k + 3) :=
            mul_mem_powSubmodule hk1 (Nat.le_succ 1) hzx hpy
          have hle : powSubmodule (K := K) (A := A) (k + 3) ≤
              powSubmodule (K := K) (A := A) (k + 2) :=
            powSubmodule_antitone (Nat.le_succ (k + 2))
          exact Submodule.mem_sup_right (hle hmem)
        have hexp : (c • aPow a k + zx) * (d • a + py) =
            (c • aPow a k) * (d • a) + (c • aPow a k) * py +
              (zx * (d • a) + zx * py) := by
          rw [add_mul, mul_add, mul_add]
        change (c • aPow a k + zx) * (d • a + py) ∈ Q
        rw [hexp]
        have h12 : (c • aPow a k) * (d • a) + (c • aPow a k) * py ∈ Q :=
          Submodule.add_mem Q h1 h2
        have h34 : zx * (d • a) + zx * py ∈ Q :=
          Submodule.add_mem Q h3 h4
        exact Submodule.add_mem Q h12 h34
      · apply sup_le
        · apply Submodule.span_le.mpr
          rintro z hz
          rw [Set.mem_singleton_iff] at hz
          subst z
          exact aPow_mem_powSubmodule (K := K) (A := A) a (k + 1)
        · exact powSubmodule_antitone (Nat.le_succ (k + 1))



/-- If `m` is the minimal positive exponent with `A^m = 0` and
`dim A = dim A^2 + 1`, then no power `a^l` with `1 ≤ l < m` lies in
`A^{l+1}`. -/
lemma aPow_not_mem_powSubmodule_succ [FiniteDimensional K A]
    (hcodim : Module.finrank K A =
      Module.finrank K (powSubmodule (K := K) (A := A) 2) + 1)
    {a : A} (ha : a ∉ powSubmodule (K := K) (A := A) 2)
    {m : ℕ} (hmzero : powSubmodule (K := K) (A := A) m = ⊥)
    (hmin : ∀ l : ℕ, 1 ≤ l → l < m →
      powSubmodule (K := K) (A := A) l ≠ ⊥)
    {l : ℕ} (hl : 1 ≤ l) (hlm : l < m) :
    aPow a l ∉ powSubmodule (K := K) (A := A) (l + 1) := by
  intro hmem
  have hrel := powSubmodule_eq_span_aPow_sup hcodim ha
  have hle : powSubmodule (K := K) (A := A) l ≤
      powSubmodule (K := K) (A := A) (l + 1) := by
    rw [hrel l hl]
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      exact hmem
    · exact le_refl _
  have heq : powSubmodule (K := K) (A := A) l =
      powSubmodule (K := K) (A := A) (l + 1) :=
    le_antisymm hle (powSubmodule_antitone (Nat.le_succ l))
  have hprop : ∀ j : ℕ, 1 ≤ j →
      powSubmodule (K := K) (A := A) j =
        powSubmodule (K := K) (A := A) (j + 1) →
      powSubmodule (K := K) (A := A) (j + 1) =
        powSubmodule (K := K) (A := A) (j + 2) := by
    intro j hj hjEq
    have hj1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
    calc
      powSubmodule (K := K) (A := A) (j + 1) =
          Submodule.span K {z : A |
            ∃ x ∈ powSubmodule (K := K) (A := A) j,
            ∃ y ∈ powSubmodule (K := K) (A := A) 1, x * y = z} :=
        powSubmodule_succ_eq_span_mul hj
      _ = Submodule.span K {z : A |
            ∃ x ∈ powSubmodule (K := K) (A := A) (j + 1),
            ∃ y ∈ powSubmodule (K := K) (A := A) 1, x * y = z} := by
        rw [hjEq]
      _ = powSubmodule (K := K) (A := A) (j + 2) :=
        (powSubmodule_succ_eq_span_mul hj1).symm
  have hstep : ∀ d : ℕ,
      powSubmodule (K := K) (A := A) (l + d) =
        powSubmodule (K := K) (A := A) (l + d + 1) := by
    intro d
    induction d with
    | zero => simpa only [Nat.add_zero] using heq
    | succ d ih =>
        have hj : 1 ≤ l + d := le_trans hl (Nat.le_add_right l d)
        have hnext := hprop (l + d) hj ih
        simpa only [Nat.add_assoc] using hnext
  have hchain : ∀ d : ℕ,
      powSubmodule (K := K) (A := A) (l + d) =
        powSubmodule (K := K) (A := A) l := by
    intro d
    induction d with
    | zero => simp only [Nat.add_zero]
    | succ d ih =>
        have hnext := hstep d
        have hgoal : l + (d + 1) = l + d + 1 := rfl
        rw [hgoal, ← hnext]
        exact ih
  have hdl : l + (m - l) = m := Nat.add_sub_of_le (Nat.le_of_lt hlm)
  have hPl : powSubmodule (K := K) (A := A) l = ⊥ := by
    rw [← hchain (m - l), hdl, hmzero]
  exact hmin l hl hlm hPl

/-- The powers `a, a^2, ..., a^N` span `A` whenever `A^{N+1} = 0` and
`dim A = dim A^2 + 1`. -/
lemma powerSpan_eq_top_of_pow_succ_eq_bot [FiniteDimensional K A]
    (hcodim : Module.finrank K A =
      Module.finrank K (powSubmodule (K := K) (A := A) 2) + 1)
    {a : A} (ha : a ∉ powSubmodule (K := K) (A := A) 2)
    (N : ℕ) (hN : 1 ≤ N)
    (hmzero : powSubmodule (K := K) (A := A) (N + 1) = ⊥) :
    Submodule.span K {x : A | ∃ l : ℕ, 1 ≤ l ∧ l ≤ N ∧ x = aPow a l} = ⊤ := by
  classical
  let R : ℕ → Submodule K A := fun k =>
    Submodule.span K {x : A | ∃ l : ℕ, 1 ≤ l ∧ l ≤ k ∧ x = aPow a l}
  have hrel := powSubmodule_eq_span_aPow_sup hcodim ha
  have hRmono : ∀ {i j : ℕ}, i ≤ j → R i ≤ R j := by
    intro i j hij
    apply Submodule.span_mono
    rintro x ⟨l, hl1, hlk, rfl⟩
    exact ⟨l, hl1, le_trans hlk hij, rfl⟩
  have hRone : R 1 = Submodule.span K {aPow a 1} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨l, hl1, hle, rfl⟩
      have hl_eq : l = 1 := Nat.le_antisymm hle hl1
      rw [hl_eq]
      exact Submodule.mem_span_singleton_self _
    · apply Submodule.span_le.mpr
      rintro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact Submodule.subset_span ⟨1, Nat.le_refl 1, Nat.le_refl 1, rfl⟩
  have hRstep : ∀ k : ℕ,
      Submodule.span K {aPow a (k + 1)} ≤ R (k + 1) := by
    intro k
    apply Submodule.span_le.mpr
    rintro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact Submodule.subset_span
      ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), Nat.le_refl (k + 1), rfl⟩
  have hup : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      powSubmodule (K := K) (A := A) 1 ≤
        R k ⊔ powSubmodule (K := K) (A := A) (k + 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
        intro _
        have h1 := hrel 1 (Nat.le_refl 1)
        rw [h1, ← hRone]
    | succ k hk ih =>
        intro hkle
        intro x hx
        have hx_ih := ih (le_trans (Nat.le_succ k) hkle) hx
        rcases Submodule.mem_sup.mp hx_ih with ⟨u, hu, v, hv, hsum⟩
        have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        have hv' : v ∈ Submodule.span K {aPow a (k + 1)} ⊔
            powSubmodule (K := K) (A := A) (k + 2) := by
          rw [← hrel (k + 1) hk1]
          exact hv
        rcases Submodule.mem_sup.mp hv' with ⟨w, hw, z, hz, hv_eq⟩
        have hu' : u ∈ R (k + 1) := hRmono (Nat.le_succ k) hu
        have hw' : w ∈ R (k + 1) := hRstep k hw
        have huw : u + w ∈ R (k + 1) := Submodule.add_mem _ hu' hw'
        refine Submodule.mem_sup.mpr ⟨u + w, huw, z, hz, ?_⟩
        rw [← hsum, ← hv_eq]
        abel
  have hNle := hup N hN (Nat.le_refl N)
  have htop : (⊤ : Submodule K A) ≤ R N := by
    intro x _
    have hx1 : x ∈ powSubmodule (K := K) (A := A) 1 := by
      rw [powSubmodule_one]
      exact Submodule.mem_top
    have hxN := hNle hx1
    rcases Submodule.mem_sup.mp hxN with ⟨u, hu, v, hv, hsum⟩
    rw [hmzero] at hv
    have hv0 : v = 0 := (Submodule.mem_bot K).mp hv
    rw [hv0, add_zero] at hsum
    rw [← hsum]
    exact hu
  change R N = ⊤
  exact le_antisymm le_top htop

/-- Under the codimension-one and nilpotence hypotheses, the powers
`a, a^2, ..., a^N` are linearly independent. -/
lemma aPow_linearIndependent [FiniteDimensional K A]
    (hcodim : Module.finrank K A =
      Module.finrank K (powSubmodule (K := K) (A := A) 2) + 1)
    {a : A} (ha : a ∉ powSubmodule (K := K) (A := A) 2)
    (N : ℕ) (hN : 1 ≤ N)
    (hmzero : powSubmodule (K := K) (A := A) (N + 1) = ⊥)
    (hmin : ∀ l : ℕ, 1 ≤ l → l ≤ N →
      powSubmodule (K := K) (A := A) l ≠ ⊥) :
    LinearIndependent K (fun i : Fin N => aPow a (i.val + 1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hsum i0
  by_contra hg0
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => g i ≠ 0)
  have hSne : S.Nonempty := by
    refine ⟨i0, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i0, hg0⟩
  let j : Fin N := S.min' hSne
  have hjS : j ∈ S := Finset.min'_mem S hSne
  have hgj : g j ≠ 0 := by
    have := (Finset.mem_filter.mp hjS).2
    exact this
  have hbefore : ∀ i : Fin N, i < j → g i = 0 := by
    intro i hij
    by_contra hgi
    have hiS : i ∈ S := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, hgi⟩
    have hle : j ≤ i := Finset.min'_le S i hiS
    exact (not_le_of_gt hij) hle
  let l : ℕ := j.val + 1
  have hl1 : 1 ≤ l := Nat.succ_le_succ (Nat.zero_le j.val)
  have hlN : l ≤ N := Nat.succ_le_of_lt j.isLt
  have hdirect := aPow_not_mem_powSubmodule_succ hcodim ha
    (m := N + 1) hmzero
    (fun r hr1 hrm => hmin r hr1 (Nat.le_of_lt_succ hrm))
    hl1 (Nat.lt_succ_of_le hlN)
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin N => g i • aPow a (i.val + 1)) (Finset.mem_univ j)
  have hzero : g j • aPow a (j.val + 1) +
      ∑ i ∈ Finset.univ.erase j, g i • aPow a (i.val + 1) = 0 := by
    rw [hsplit, hsum]
  have hrest_mem : ∑ i ∈ Finset.univ.erase j,
      g i • aPow a (i.val + 1) ∈
      powSubmodule (K := K) (A := A) (l + 1) := by
    apply Submodule.sum_mem
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hzero_i := hbefore i hlt
      rw [hzero_i, zero_smul]
      exact Submodule.zero_mem _
    · have hle' : l + 1 ≤ i.val + 1 := by
        have hval : j.val < i.val := hgt
        have h1 : j.val + 1 ≤ i.val := Nat.succ_le_of_lt hval
        exact Nat.succ_le_succ h1
      have ha_mem : aPow a (i.val + 1) ∈
          powSubmodule (K := K) (A := A) (i.val + 1) :=
        aPow_mem_powSubmodule (K := K) (A := A) a (i.val + 1)
      have hsub := powSubmodule_antitone hle' ha_mem
      exact Submodule.smul_mem _ (g i) hsub
  have hneg_mem : -(∑ i ∈ Finset.univ.erase j,
      g i • aPow a (i.val + 1)) ∈
      powSubmodule (K := K) (A := A) (l + 1) :=
    Submodule.neg_mem _ hrest_mem
  have hterm_mem : g j • aPow a (j.val + 1) ∈
      powSubmodule (K := K) (A := A) (l + 1) := by
    rw [eq_neg_of_add_eq_zero_left hzero]
    exact hneg_mem
  have haPow_mem : aPow a l ∈ powSubmodule (K := K) (A := A) (l + 1) := by
    have hsmul : (g j)⁻¹ • (g j • aPow a l) = aPow a l := by
      rw [smul_smul, inv_mul_cancel₀ hgj, one_smul]
    rw [← hsmul]
    exact Submodule.smul_mem _ (g j)⁻¹ hterm_mem
  exact hdirect haPow_mem

lemma aPow_eq_zero_of_pow_eq_bot {a : A} {m : ℕ}
    (hmzero : powSubmodule (K := K) (A := A) m = ⊥)
    {k : ℕ} (hmk : m ≤ k) : aPow a k = 0 := by
  have hmem : aPow a k ∈ powSubmodule (K := K) (A := A) m :=
    powSubmodule_antitone hmk (aPow_mem_powSubmodule (K := K) (A := A) a k)
  rw [hmzero] at hmem
  exact (Submodule.mem_bot K).mp hmem

/-- Evaluation of an `R_2`-form on two powers of the same element. -/
lemma R2Form_B_aPow {B : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B) (a : A) :
    ∀ {l r : ℕ}, 1 ≤ l → 1 ≤ r →
      B (aPow a l) (aPow a r) = B a (aPow a (l + r - 1)) := by
  intro l
  induction l with
  | zero =>
      intro r hl
      exact absurd hl (Nat.not_succ_le_zero 0)
  | succ l ih =>
      intro r hl hr
      cases l with
      | zero =>
          have harg : 1 + r - 1 = r := Nat.add_sub_cancel_left 1 r
          simp only [Nat.zero_add, aPow_one, harg]
      | succ l' =>
          have hl' : 1 ≤ l' + 1 := Nat.succ_le_succ (Nat.zero_le l')
          have hstep : B (aPow a (l' + 1 + 1)) (aPow a r) =
              B (aPow a (l' + 1)) (aPow a (r + 1)) := by
            rw [aPow_succ_eq_mul_right a hl', aPow_succ_eq_mul_left a hr]
            exact hB.assoc (aPow a (l' + 1)) a (aPow a r)
          have hr1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
          have hih := ih hl' hr1
          have harg : l' + 1 + (r + 1) - 1 = l' + 1 + 1 + r - 1 := by
            have hL : l' + 1 + (r + 1) = (l' + 1 + r) + 1 :=
              (Nat.add_assoc (l' + 1) r 1).symm
            have hR : l' + 1 + 1 + r = (l' + 1 + r) + 1 := by
              rw [Nat.add_assoc (l' + 1) 1 r, Nat.add_comm 1 r,
                ← Nat.add_assoc (l' + 1) r 1]
            rw [hL, hR, Nat.add_sub_cancel]
          rw [hstep, hih, harg]

/-- **Nilpotent codimension-one factor theorem.** If `A` is a finite-dimensional
nilpotent nonunital associative algebra with `dim A = dim A^2 + 1`, then every
`R_2`-form factors through multiplication. -/
theorem nilpotent_codim_one_isFactorized [FiniteDimensional K A]
    (hnil : IsNilpotentAlg (K := K) (A := A))
    (hcodim : Module.finrank K A =
      Module.finrank K (powSubmodule (K := K) (A := A) 2) + 1)
    {B : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B) :
    IsFactorized B := by
  classical
  let P : ℕ → Submodule K A := fun k => powSubmodule (K := K) (A := A) k
  have hP2ne : P 2 ≠ ⊤ := by
    intro htop
    have hfin : Module.finrank K (P 2) = Module.finrank K A := by
      rw [htop]
      exact (Submodule.topEquiv (R := K) (M := A)).finrank_eq
    have hcodimP : Module.finrank K A = Module.finrank K (P 2) + 1 := hcodim
    have hcontra := hcodimP
    rw [← hfin] at hcontra
    exact (ne_of_lt (Nat.lt_succ_self (Module.finrank K (P 2)))) hcontra
  have hexa : ∃ a : A, a ∉ P 2 := by
    by_contra hno
    apply hP2ne
    apply Submodule.eq_top_iff'.mpr
    intro x
    by_contra hx
    exact hno ⟨x, hx⟩
  obtain ⟨a, ha⟩ := hexa
  obtain ⟨m0, hm0_1, hm0_zero⟩ := hnil
  let hfind : ∃ k : ℕ, 1 ≤ k ∧ P k = ⊥ :=
    ⟨m0, hm0_1, hm0_zero⟩
  let m : ℕ := Nat.find hfind
  have hm_spec := Nat.find_spec hfind
  have hm1 : 1 ≤ m := hm_spec.1
  have hmzero : P m = ⊥ := hm_spec.2
  have hm_ge_two : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · have hm_eq1 : m = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hm1
      have hPone : P 1 = ⊥ := by
        rw [← hm_eq1]
        exact hmzero
      have hbot : (⊤ : Submodule K A) = ⊥ := by
        rw [← powSubmodule_one (K := K) (A := A)]
        change P 1 = ⊥
        exact hPone
      haveI : Subsingleton A := by
        refine ⟨fun x y => ?_⟩
        have hx : x = 0 := by
          have hxmem : x ∈ (⊥ : Submodule K A) := by
            rw [← hbot]
            exact Submodule.mem_top
          exact (Submodule.mem_bot K).mp hxmem
        have hy : y = 0 := by
          have hymem : y ∈ (⊥ : Submodule K A) := by
            rw [← hbot]
            exact Submodule.mem_top
          exact (Submodule.mem_bot K).mp hymem
        rw [hx, hy]
      have hA0 : Module.finrank K A = 0 :=
        Module.finrank_zero_of_subsingleton
      have hcontra : (0 : ℕ) = Module.finrank K (P 2) + 1 := by
        rw [← hA0]
        exact hcodim
      exfalso
      exact Nat.succ_ne_zero (Module.finrank K (P 2)) hcontra.symm
    · exact hge
  let N : ℕ := m - 1
  have hNm : N + 1 = m := Nat.sub_add_cancel hm1
  have hN : 1 ≤ N := by
    have h2 : 2 ≤ N + 1 := by rw [hNm]; exact hm_ge_two
    exact Nat.succ_le_succ_iff.mp h2
  have hmzeroN : P (N + 1) = ⊥ := by
    rw [hNm]
    exact hmzero
  have hminN : ∀ l : ℕ, 1 ≤ l → l ≤ N → P l ≠ ⊥ := by
    intro l hl1 hlN hPl0
    have hlm : l < m := by
      rw [← hNm]
      exact Nat.lt_succ_of_le hlN
    have hle : m ≤ l := Nat.find_min' hfind ⟨hl1, hPl0⟩
    exact (not_le_of_gt hlm) hle
  have hspan := powerSpan_eq_top_of_pow_succ_eq_bot hcodim ha N hN hmzeroN
  have hli := aPow_linearIndependent hcodim ha N hN hmzeroN hminN
  have hsp : (⊤ : Submodule K A) ≤
      Submodule.span K (Set.range (fun i : Fin N => aPow a (i.val + 1))) := by
    rw [← hspan]
    apply Submodule.span_mono
    rintro x ⟨l, hl1, hlN, hx⟩
    rw [hx]
    refine ⟨⟨l - 1, ?_⟩, ?_⟩
    · have h1 : l - 1 + 1 ≤ N := by
        rw [Nat.sub_add_cancel hl1]
        exact hlN
      exact Nat.lt_of_succ_le h1
    · dsimp only
      rw [Nat.sub_add_cancel hl1]
  let b : Module.Basis (Fin N) K A := Module.Basis.mk hli hsp
  have hb_apply : ∀ i : Fin N, b i = aPow a (i.val + 1) := by
    intro i
    exact Module.Basis.mk_apply hli hsp i
  let val : Fin N → K := fun i =>
    if h0 : i.val = 0 then 0 else B a (aPow a i.val)
  let eta : A →ₗ[K] K := (b.constr K) val
  have heta_b : ∀ i : Fin N, eta (b i) = val i := by
    intro i
    exact Module.Basis.constr_basis b K val i
  have hpair : ∀ i j : Fin N, B (b i) (b j) = eta (b i * b j) := by
    intro i j
    set l : ℕ := i.val + 1 with hl_def
    set r : ℕ := j.val + 1 with hr_def
    have hl1 : 1 ≤ l := Nat.succ_le_succ (Nat.zero_le i.val)
    have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le j.val)
    have hlN : l ≤ N := Nat.succ_le_of_lt i.isLt
    have hlr_l : l = i.val + 1 := rfl
    have hlr_r : r = j.val + 1 := rfl
    have hbi : b i = aPow a l := by
      rw [hb_apply i]
    have hbj : b j = aPow a r := by
      rw [hb_apply j]
    have hmul : aPow a l * aPow a r = aPow a (l + r) :=
      (aPow_mul_aPow a hl1 hr1).symm
    rw [hbi, hbj, hmul, R2Form_B_aPow hB a hl1 hr1]
    have hlr_two : 2 ≤ l + r := by
      have h := Nat.add_le_add hl1 hr1
      simpa only [Nat.one_add] using h
    have hlr_one : 1 ≤ l + r := le_trans (Nat.le_succ 1) hlr_two
    have hlr_pos : 1 ≤ l + r - 1 := by
      have h2 : 2 ≤ l + r - 1 + 1 := by
        rw [Nat.sub_add_cancel hlr_one]
        exact hlr_two
      exact Nat.succ_le_succ_iff.mp h2
    by_cases hle : l + r ≤ N
    · let k : Fin N := ⟨l + r - 1, by
        have h1 : l + r - 1 + 1 ≤ N := by
          rw [Nat.sub_add_cancel hlr_one]
          exact hle
        exact Nat.lt_of_succ_le h1⟩
      have hbk : b k = aPow a (l + r) := by
        rw [hb_apply k]
        change aPow a (l + r - 1 + 1) = aPow a (l + r)
        rw [Nat.sub_add_cancel hlr_one]
      have hkne : k.val ≠ 0 := by
        intro h0
        have : 1 ≤ k.val := hlr_pos
        rw [h0] at this
        exact Nat.not_succ_le_zero 0 this
      have hval_k : val k = B a (aPow a k.val) := by
        dsimp only [val]
        rw [dif_neg hkne]
      have hkval : k.val = l + r - 1 := rfl
      rw [← hbk, heta_b k, hval_k, hkval]
    · have hNlt : N < l + r := Nat.lt_of_not_le hle
      have hle_m : m ≤ l + r := by
        rw [← hNm]
        exact Nat.succ_le_of_lt hNlt
      have hzeroPow : aPow a (l + r) = 0 :=
        aPow_eq_zero_of_pow_eq_bot hmzero hle_m
      have hprod0 : a * aPow a (l + r - 1) = 0 := by
        rw [← aPow_succ_eq_mul_left a (k := l + r - 1) hlr_pos]
        rw [Nat.sub_add_cancel hlr_one, hzeroPow]
      have hL0 : B a (aPow a (l + r - 1)) = 0 :=
        hB.zero_prod a _ hprod0
      rw [hzeroPow, hL0, map_zero]
  let B' : A →ₗ[K] A →ₗ[K] K :=
    { toFun := fun x => eta.comp (mulBilin (K := K) (A := A) x)
      map_add' := by
        intro x z
        ext y
        change eta ((x + z) * y) = eta (x * y) + eta (z * y)
        rw [add_mul, map_add]
      map_smul' := by
        intro c x
        ext y
        change eta ((c • x) * y) = c • eta (x * y)
        rw [smul_mul_assoc, map_smul] }
  have hB_eq : B = B' := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change B (b i) (b j) = eta (b i * b j)
    exact hpair i j
  refine ⟨eta, fun x y => ?_⟩
  have hxy := congrArg (fun f : A →ₗ[K] A →ₗ[K] K => f x y) hB_eq
  change B x y = B' x y at hxy
  rw [hxy]
  change B' x y = eta (x * y)
  rfl

/-- Paper's codimension-one form: `dim A = n + 1` and `dim A^2 = n`. -/
theorem nilpotent_codim_one_all_R2Form_factorized [FiniteDimensional K A]
    (hnil : IsNilpotentAlg (K := K) (A := A))
    (n : ℕ)
    (hdim : Module.finrank K A = n + 1)
    (hsq : Module.finrank K (powSubmodule (K := K) (A := A) 2) = n)
    {B : A →ₗ[K] A →ₗ[K] K} (hB : IsR2Form B) :
    IsFactorized B :=
  nilpotent_codim_one_isFactorized (K := K) (A := A) hnil
    (by rw [hdim, hsq]) hB

/-- Consequence for the `R_2` filtration: a nilpotent algebra of codimension
one has `R_2(A) = ker m_A`. -/
theorem Rn_two_eq_ker_of_nilpotent_codim_one [FiniteDimensional K A]
    (hnil : IsNilpotentAlg (K := K) (A := A))
    (n : ℕ)
    (hdim : Module.finrank K A = n + 1)
    (hsq : Module.finrank K (powSubmodule (K := K) (A := A) 2) = n) :
    Rn (K := K) (A := A) 2 = LinearMap.ker (mulMap (K := K) (A := A)) := by
  rw [Rn_two_eq_ker_iff_forall_isFactorized]
  intro B hB
  exact nilpotent_codim_one_all_R2Form_factorized (K := K) (A := A)
    hnil n hdim hsq hB

end NilpotentCodimOne

end Zpd.MinimalF
