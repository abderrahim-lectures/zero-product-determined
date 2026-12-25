import Research.Zpd.Dim8NonSplit
import Research.Zpd.Dim8Local
import Research.Zpd.Dim8SimpleCase

/-!
# The simple-factor reduction of the eight-dimensional classification

This file formalizes the structural reduction at the beginning of the
classification section of `papers/zpd-dim8-nonsplit.tex` (equations
`(3.1)` and `(3.2)`): if `A` is an eight-dimensional unital associative zpd
`F`-algebra, every simple factor of the semisimple quotient `S = A/J` is one
of `F`, `M₂(F)`, or `M₂(L)` with `L/F` a quadratic field extension.

The dimension count is independent of the zpd hypothesis; the zpd hypothesis
is used only for the `n = 1` factor through `lem:local-zpd`
(`Zpd.PaperDim8.lem_local_zpd`).
-/

open Zpd

set_option linter.unusedSectionVars false

namespace Zpd
namespace Dim8Factor

universe u v w

noncomputable section

/-! ## Dimension of a Wedderburn--Artin product -/

/-- The `F`-dimension of a finite product of matrix algebras
`∏ i, M_{d i}(D i)` over finite-dimensional `F`-algebras `D i` is the sum
`∑ i, (d i)² · [D i : F]`. -/
lemma finrank_pi_matrix_division (F : Type u) (n : ℕ) (D : Fin n → Type v) [Field F]
    [∀ i, Ring (D i)] [∀ i, Algebra F (D i)] [∀ i, Module.Finite F (D i)]
    (d : Fin n → ℕ) :
    Module.finrank F (Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) =
      ∑ i, d i * d i * Module.finrank F (D i) := by
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.finrank_matrix]
  simp [Fintype.card_fin]

/-! ## Factor dimensions bounded by the total dimension -/

/-- If a semisimple `F`-algebra `S` of dimension `8` is Wedderburn--Artin
isomorphic to `∏ i, M_{d i}(D i)`, then for every index `i` the simple factor
`M_{d i}(D i)` has dimension at most `8`: `(d i)² · [D i : F] ≤ 8`. -/
lemma factor_prime_dim_le_eight (F : Type u) (S : Type v) [Field F] [Ring S]
    [Algebra F S] [FiniteDimensional F S] [IsSemisimpleRing S]
    (hdim : Module.finrank F S ≤ 8)
    (n : ℕ) (D : Fin n → Type v) (d : Fin n → ℕ)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)] [∀ i, Module.Finite F (D i)]
    (e : S ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i))
    (i : Fin n) :
    d i ^ 2 * Module.finrank F (D i) ≤ 8 := by
  have hsum : ∑ j, d j * d j * Module.finrank F (D j) = Module.finrank F S := by
    have h := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_pi_fintype] at h
    have hterm : ∀ j : Fin n, Module.finrank F (Matrix (Fin (d j)) (Fin (d j)) (D j)) =
        d j * d j * Module.finrank F (D j) := by
      intro j; rw [Module.finrank_matrix]; simp [Fintype.card_fin]
    simp_rw [hterm] at h
    exact h.symm
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ d j * d j * Module.finrank F (D j) := by
    intro j _
    positivity
  have hle := Finset.single_le_sum hnonneg (Finset.mem_univ i)
  calc d i ^ 2 * Module.finrank F (D i)
      = d i * d i * Module.finrank F (D i) := by ring
    _ ≤ ∑ j, d j * d j * Module.finrank F (D j) := hle
    _ = Module.finrank F S := hsum
    _ ≤ 8 := hdim

/-- The matrix block size of a simple factor is at most `2`. -/
lemma factor_dim_le_two (F : Type u) (S : Type v) [Field F] [Ring S]
    [Algebra F S] [FiniteDimensional F S] [IsSemisimpleRing S]
    (hdim : Module.finrank F S ≤ 8)
    (n : ℕ) (D : Fin n → Type v) (d : Fin n → ℕ)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)] [∀ i, Module.Finite F (D i)]
    (e : S ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i))
    (i : Fin n) :
    d i ≤ 2 := by
  have hle := factor_prime_dim_le_eight F S hdim n D d e i
  have hD1 : 1 ≤ Module.finrank F (D i) := Module.finrank_pos
  -- `(d i)² · 1 ≤ (d i)² · [D i : F] ≤ 8`, hence `(d i)² ≤ 8` and `d i ≤ 2`.
  have h1 : d i * d i * 1 ≤ d i * d i * Module.finrank F (D i) :=
    Nat.mul_le_mul_left _ hD1
  rw [Nat.mul_one] at h1
  rw [pow_two] at hle
  have h2 : d i * d i ≤ 8 := le_trans h1 hle
  by_contra h3
  have h4 : 3 ≤ d i := Nat.lt_of_not_le h3
  have h9 : 9 ≤ d i * d i := by
    calc 9 = 3 * 3 := by norm_num
      _ ≤ d i * d i := Nat.mul_le_mul h4 h4
  exact absurd (le_trans h9 h2) (by norm_num)

/-- If the matrix block size of a simple factor equals `2`, then the division
algebra has dimension at most `2`: `4 · [D i : F] ≤ 8`. -/
lemma factor_finrank_le_two_of_dim_two (F : Type u) (S : Type v) [Field F] [Ring S]
    [Algebra F S] [FiniteDimensional F S] [IsSemisimpleRing S]
    (hdim : Module.finrank F S ≤ 8)
    (n : ℕ) (D : Fin n → Type v) (d : Fin n → ℕ)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)] [∀ i, Module.Finite F (D i)]
    (e : S ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i))
    (i : Fin n) (hd : d i = 2) :
    Module.finrank F (D i) ≤ 2 := by
  have hle := factor_prime_dim_le_eight F S hdim n D d e i
  rw [hd] at hle
  have h4 : (2 : ℕ) ^ 2 * Module.finrank F (D i) = 4 * Module.finrank F (D i) := by norm_num
  rw [h4] at hle
  by_contra h3
  have h4' : 3 ≤ Module.finrank F (D i) := Nat.lt_of_not_le h3
  have h12 : 12 ≤ 4 * Module.finrank F (D i) := by
    calc 12 = 4 * 3 := by norm_num
      _ ≤ 4 * Module.finrank F (D i) := Nat.mul_le_mul_left 4 h4'
  exact absurd (le_trans h12 hle) (by norm_num)

/-! ## Division algebras of small dimension -/

/-- A finite-dimensional division `F`-algebra of dimension one is `F`. -/
lemma division_algEquiv_of_finrank_one (F : Type u) (D : Type v) [Field F]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    (h : Module.finrank F D = 1) :
    Nonempty (D ≃ₐ[F] F) := by
  have hfree : Module.Free F D := Module.Free.of_divisionRing F D
  have hbij : Function.Bijective (algebraMap F D) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap (F := F) (E := D)).mp h
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId F D) hbij).symm⟩


/-! ## Every simple factor of a zpd algebra is zpd -/

/-- The projection `∏ j, M_{d j}(D j) →ₐ[F] D i` is surjective when `d i = 1`
(isomorphic to the `i`-th factor `M_1(D i) ≅ D i`). -/
lemma factor_projection_surjective (F : Type u) (n : ℕ) (D : Fin n → Type v)
    (d : Fin n → ℕ) [Field F] [∀ i, Ring (D i)] [∀ i, Algebra F (D i)]
    (i : Fin n) (hd : d i = 1) :
    ∃ (f : (Π j, Matrix (Fin (d j)) (Fin (d j)) (D j)) →ₐ[F] D i),
      Function.Surjective f := by
  let proj : (Π j, Matrix (Fin (d j)) (Fin (d j)) (D j)) →ₐ[F]
      Matrix (Fin (d i)) (Fin (d i)) (D i) :=
    Pi.evalAlgHom F (fun j => Matrix (Fin (d j)) (Fin (d j)) (D j)) i
  have hproj : Function.Surjective proj := by
    intro y
    refine ⟨Pi.single i y, ?_⟩
    show (Pi.single (M := fun j => Matrix (Fin (d j)) (Fin (d j)) (D j)) i y) i = y
    rw [Pi.single_eq_same]
  -- transport `proj` across `d i = 1`: `Matrix (Fin 1) (Fin 1) (D i) ≅ D i`
  let eE : Matrix (Fin (d i)) (Fin (d i)) (D i) ≃ₐ[F] D i :=
    hd.symm ▸ (Zpd.Dim8Main.matrix1AlgEquiv F (D i))
  exact ⟨eE.toAlgHom.comp proj, eE.surjective.comp hproj⟩

/-- Every simple factor `D i` (when `d i = 1`) of a zpd algebra `S ≃ ∏ M_{d j}(D j)`
is zpd, being a quotient of `S`. -/
lemma factor_division_isZPD (F : Type u) (S : Type v) [Field F] [Ring S] [Algebra F S]
    (n : ℕ) (D : Fin n → Type v) (d : Fin n → ℕ)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)]
    (e : S ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i))
    (hzpd : IsZPDAlgebra (K := F) (A := S))
    (i : Fin n) (hd : d i = 1) :
    IsZPDAlgebra (K := F) (A := D i) := by
  obtain ⟨f, hf⟩ := factor_projection_surjective F n D d i hd
  -- the composite `S → ∏ → D i` is surjective
  have hcomp : Function.Surjective (f.comp e.toAlgHom) := by
    intro y
    obtain ⟨x, hx⟩ := hf y
    refine ⟨e.symm x, ?_⟩
    show f (e (e.symm x)) = y
    rw [e.apply_symm_apply, hx]
  exact ZpdPaper.thm_quotient_zpd (F := F) (A := S) (B := D i)
    (f.comp e.toAlgHom) hcomp hzpd


/-! ## The three simple-factor types -/

/-- If the matrix block size `d i` equals `1`, then the division algebra `D i`
is `F`-isomorphic to `F` (it is a local zpd algebra by `lem:local-zpd`). -/
lemma factor_dim_one_algEquiv (F : Type u) (S : Type v) [Field F] [Ring S] [Algebra F S]
    [FiniteDimensional F S] (n : ℕ) (D : Fin n → Type v) (d : Fin n → ℕ)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)] [∀ i, Module.Finite F (D i)]
    (e : S ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i))
    (hzpd : IsZPDAlgebra (K := F) (A := S))
    (i : Fin n) (hd : d i = 1) :
    Nonempty (D i ≃ₐ[F] F) := by
  have hzpdD : IsZPDAlgebra (K := F) (A := D i) :=
    factor_division_isZPD F S n D d e hzpd i hd
  haveI : IsLocalRing (D i) :=
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
      by_cases ha : a = 0
      · exact Or.inr (by rw [ha, sub_zero]; exact isUnit_one)
      · exact Or.inl (isUnit_iff_ne_zero.mpr ha)
  exact Zpd.PaperDim8.lem_local_zpd (F := F) (A := D i) hzpdD

/-- If the matrix block size `d i` equals `2` and the division algebra has
dimension `2`, then it is commutative, hence a quadratic field extension. -/
lemma factor_dim_two_comm (F : Type u) (S : Type v) [Field F] [Ring S] [Algebra F S]
    [FiniteDimensional F S] (n : ℕ) (D : Fin n → Type v) (d : Fin n → ℕ)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)] [∀ i, Module.Finite F (D i)]
    (i : Fin n) (hD : Module.finrank F (D i) = 2) :
    ∀ x y : D i, x * y = y * x := by
  exact Zpd.Dim8Main.division_comm_of_finrank_two (F := F) (D := D i) hD


/-! ## Main result: the simple-factor reduction (paper (3.1)) -/

/-- `0 < k ≤ 2` forces `k = 1` or `k = 2` (a `ℕ` arithmetic helper). -/
lemma eq_one_or_eq_two_of_pos_le_two {k : ℕ} (h1 : 0 < k) (h2 : k ≤ 2) :
    k = 1 ∨ k = 2 := by
  rcases k with _ | _ | _ | m
  · exact absurd h1 (Nat.lt_irrefl 0)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have h2' : m + 1 + 1 ≤ 1 := Nat.succ_le_succ_iff.mp h2
    have h2'' : m + 1 ≤ 0 := Nat.succ_le_succ_iff.mp h2'
    exact absurd h2'' (Nat.not_succ_le_zero m)

/-- **Simple-factor reduction ((3.1)).** Let `S` be a semisimple
finite-dimensional `F`-algebra with Wedderburn--Artin decomposition
`S ≃ₐ[F] ∏ i, M_{d i}(D i)` (`D i` finite-dimensional division `F`-algebras,
`d i ≠ 0`).  If `dim_F S = 8` and `S` is zpd, then every simple factor `D i`
is of one of the three types allowed by (3.1):

* `d i = 1` and `D i ≃ₐ[F] F`, giving the factor `F`;
* `d i = 2` and `D i ≃ₐ[F] F`, giving the factor `M₂(F)`;
* `d i = 2`, `[D i : F] = 2`, and `D i` is commutative, giving `M₂(L)` for a
  quadratic field extension `L/F`. -/
theorem simple_factor_classification (F : Type u) (S : Type v) [Field F] [Ring S]
    [Algebra F S] [FiniteDimensional F S] [IsSemisimpleRing S]
    (hdim : Module.finrank F S ≤ 8)
    (hzpd : IsZPDAlgebra (K := F) (A := S))
    (n : ℕ) (D : Fin n → Type v) (d : Fin n → ℕ)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)] [∀ i, Module.Finite F (D i)]
    (hd : ∀ i, NeZero (d i))
    (e : S ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i))
    (i : Fin n) :
    (d i = 1 ∧ Nonempty (D i ≃ₐ[F] F)) ∨
    (d i = 2 ∧ Nonempty (D i ≃ₐ[F] F)) ∨
    (d i = 2 ∧ Module.finrank F (D i) = 2 ∧ ∀ x y : D i, x * y = y * x) := by
  have hd2 : d i ≤ 2 := factor_dim_le_two F S hdim n D d e i
  have hdpos : 0 < d i := Nat.pos_of_ne_zero (NeZero.ne (d i))
  have h12 : d i = 1 ∨ d i = 2 := eq_one_or_eq_two_of_pos_le_two hdpos hd2
  rcases h12 with h1 | h2
  · -- `d i = 1`: a local zpd algebra `D i`, so `D i ≃ₐ[F] F`
    exact Or.inl ⟨h1, factor_dim_one_algEquiv F S n D d e hzpd i h1⟩
  · -- `d i = 2`: the division algebra has dimension at most two
    have hle := factor_finrank_le_two_of_dim_two F S hdim n D d e i h2
    have hpos : 1 ≤ Module.finrank F (D i) := Module.finrank_pos
    have hcases : Module.finrank F (D i) = 1 ∨ Module.finrank F (D i) = 2 :=
      eq_one_or_eq_two_of_pos_le_two hpos hle
    rcases hcases with hf1 | hf2
    · exact Or.inr (Or.inl ⟨h2, division_algEquiv_of_finrank_one F (D i) hf1⟩)
    · exact Or.inr (Or.inr ⟨h2, hf2, factor_dim_two_comm F S n D d i hf2⟩)


/-! ## The simple branch: a quadratic field factor makes `S` simple -/

/-- **Simple branch of (3.2).** If `S` is semisimple of dimension `8` with
Wedderburn--Artin decomposition `∏ i, M_{d i}(D i)` and some simple factor
`M_{d i}(D i)` with `d i = 2`, `[D i : F] = 2` is a quadratic field extension,
then `S` is a single matrix block: `S ≃ₐ[F] M₂(L)` for the field `L = D i`
of dimension two over `F`.  This is the paper's observation that a factor
`M₂(L)` with `[L:F] = 2` already has dimension eight. -/
theorem simple_branch_of_quadratic_factor (F : Type u) (S : Type v) [Field F] [Ring S]
    [Algebra F S] [FiniteDimensional F S] [IsSemisimpleRing S]
    (hdim : Module.finrank F S ≤ 8)
    (n : ℕ) (D : Fin n → Type v) (d : Fin n → ℕ)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)] [∀ i, Module.Finite F (D i)]
    (hd : ∀ i, NeZero (d i))
    (e : S ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i))
    (i : Fin n) (h2 : d i = 2) (hf : Module.finrank F (D i) = 2) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra F L),
      Module.finrank F L = 2 ∧ Nonempty (S ≃ₐ[F] Matrix (Fin 2) (Fin 2) L) := by
  -- the dimension terms `term j = (d j)² [D j:F]`, all positive, summing to 8
  let term : Fin n → ℕ := fun j => d j * d j * Module.finrank F (D j)
  have hpos : ∀ j, 1 ≤ term j := by
    intro j
    have hdj : 1 ≤ d j := Nat.pos_of_ne_zero (NeZero.ne (d j))
    have hD : 1 ≤ Module.finrank F (D j) := Module.finrank_pos
    have h1 : 1 * 1 * 1 ≤ d j * d j * Module.finrank F (D j) :=
      Nat.mul_le_mul (Nat.mul_le_mul hdj hdj) hD
    simpa using h1
  have hsum_le : ∑ j, term j = Module.finrank F S := by
    have h := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_pi_fintype] at h
    have hterm : ∀ j : Fin n,
        Module.finrank F (Matrix (Fin (d j)) (Fin (d j)) (D j)) = term j := by
      intro j; rw [Module.finrank_matrix]; simp [Fintype.card_fin, term]
    simp_rw [hterm] at h
    exact h.symm
  have htermi : term i = 8 := by
    simp only [term, h2, hf]
  have hsum : ∑ j, term j = 8 := by
    apply le_antisymm
    · rw [hsum_le]
      exact hdim
    · have hsingle := Finset.single_le_sum (s := Finset.univ)
        (f := term) (fun k _ => Nat.zero_le (term k)) (Finset.mem_univ i)
      rw [htermi] at hsingle
      exact hsingle
  -- every index equals `i`
  have hunique : ∀ j : Fin n, j = i := by
    intro j
    by_contra hne
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
    have hsingle : term j ≤ ∑ k ∈ Finset.univ.erase i, term k :=
      Finset.single_le_sum (f := term) (fun k _ => Nat.zero_le _) hj
    have hrest : ∑ j ∈ Finset.univ.erase i, term j = 0 := by
      have h := Finset.sum_erase_add (s := Finset.univ) (f := term) (Finset.mem_univ i)
      rw [htermi, hsum] at h
      exact Nat.add_right_cancel (show ∑ j ∈ Finset.univ.erase i, term j + 8 = 0 + 8 by
        rw [Nat.zero_add]; exact h)
    rw [hrest] at hsingle
    exact (Nat.not_succ_le_zero 0) (le_trans (hpos j) hsingle)
  -- `S ≃ₐ[F] ∏ j, Matrix … ≃ₐ[F] Matrix (Fin 2) (Fin 2) (D i)`
  have hfac : Nonempty (S ≃ₐ[F] Matrix (Fin 2) (Fin 2) (D i)) := by
    -- the projection to the `i`-th factor is bijective
    let proj : (Π j, Matrix (Fin (d j)) (Fin (d j)) (D j)) →ₐ[F]
        Matrix (Fin (d i)) (Fin (d i)) (D i) :=
      Pi.evalAlgHom F (fun j => Matrix (Fin (d j)) (Fin (d j)) (D j)) i
    have hinj : Function.Injective proj := by
      intro f f' hff
      funext j
      have hfi : f i = f' i := hff
      rw [hunique j]
      exact hfi
    have hsurj : Function.Surjective proj := by
      intro y
      refine ⟨fun j => hunique j ▸ y, ?_⟩
      show (hunique i ▸ y) = y
      rfl
    -- convert `Matrix (Fin (d i)) (Fin (d i)) (D i)` to `Matrix (Fin 2) (Fin 2) (D i)`
    let eM : Matrix (Fin (d i)) (Fin (d i)) (D i) ≃ₐ[F] Matrix (Fin 2) (Fin 2) (D i) :=
      h2.symm ▸ (AlgEquiv.refl : Matrix (Fin 2) (Fin 2) (D i) ≃ₐ[F] Matrix (Fin 2) (Fin 2) (D i))
    exact ⟨e.trans ((AlgEquiv.ofBijective proj ⟨hinj, hsurj⟩).trans eM)⟩
  -- package `D i` as a field (it is commutative)
  have hcomm : ∀ x y : D i, x * y = y * x :=
    factor_dim_two_comm F S n D d i hf
  letI : CommRing (D i) := { (inferInstance : DivisionRing (D i)) with mul_comm := hcomm }
  letI hfield : Field (D i) :=
    Field.ofIsUnitOrEqZero fun x => by
      by_cases hx : x = 0
      · exact Or.inr hx
      · exact Or.inl (isUnit_iff_ne_zero.mpr hx)
  exact ⟨D i, hfield, inferInstance, hf, hfac⟩


/-! ## The case split of (3.2) -/

/-- An `F`-algebra equivalence preserves `finrank`. -/
lemma finrank_eq_of_algEquiv (F : Type u) (A : Type v) (B : Type w) [Field F] [Ring A]
    [Algebra F A] [Ring B] [Algebra F B] (e : A ≃ₐ[F] B) :
    Module.finrank F A = Module.finrank F B :=
  e.toLinearEquiv.finrank_eq

/-- **Case split (3.2).** Let `S ≅ ∏ i, M_{d i}(D i)` be a semisimple
zpd `F`-algebra of dimension `8` that is not a product of copies of `F`.
Then either some factor is `M₂(L)` with `L/F` quadratic (the simple branch),
or every factor is `F` or `M₂(F)`, at least one factor is `M₂(F)`, and each
`M₂(F)`-factor has `D i ≃ₐ[F] F`. -/
theorem semisimple_quotient_case_split (F : Type u) (S : Type v) [Field F] [Ring S]
    [Algebra F S] [FiniteDimensional F S] [IsSemisimpleRing S]
    (hdim : Module.finrank F S ≤ 8)
    (hzpd : IsZPDAlgebra (K := F) (A := S))
    (hns : ∀ k : ℕ, ¬ Nonempty (S ≃ₐ[F] (Fin k → F)))
    (n : ℕ) (D : Fin n → Type v) (d : Fin n → ℕ)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)] [∀ i, Module.Finite F (D i)]
    (hd : ∀ i, NeZero (d i))
    (e : S ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) :
    (∃ i : Fin n, d i = 2 ∧ Module.finrank F (D i) = 2) ∨
    ((∀ i : Fin n, d i = 1 ∨ d i = 2) ∧ (∃ i : Fin n, d i = 2) ∧
      (∀ i : Fin n, d i = 2 → Module.finrank F (D i) = 1)) := by
  -- classification applied to every index
  have hclass : ∀ i : Fin n,
      (d i = 1 ∧ Nonempty (D i ≃ₐ[F] F)) ∨
      (d i = 2 ∧ Nonempty (D i ≃ₐ[F] F)) ∨
      (d i = 2 ∧ Module.finrank F (D i) = 2 ∧ ∀ x y : D i, x * y = y * x) :=
    fun i => simple_factor_classification F S hdim hzpd n D d hd e i
  by_cases hquad : ∃ i : Fin n, d i = 2 ∧ Module.finrank F (D i) = 2
  · exact Or.inl hquad
  · right
    -- no index is in the quadratic case
    have hnquad : ∀ i : Fin n, ¬ (d i = 2 ∧ Module.finrank F (D i) = 2) := by
      intro i h; exact hquad ⟨i, h⟩
    have h12 : ∀ i : Fin n, d i = 1 ∨ d i = 2 := by
      intro i
      rcases hclass i with h | h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
      · exact absurd ⟨h.1, h.2.1⟩ (hnquad i)
    have hfr1 : ∀ i : Fin n, d i = 2 → Module.finrank F (D i) = 1 := by
      intro i hi
      rcases hclass i with h | h | h
      · exact absurd h.1 (by rw [h.1] at hi; exact absurd hi (by norm_num))
      · -- `D i ≃ₐ[F] F`
        have : Module.finrank F (D i) = Module.finrank F F :=
          finrank_eq_of_algEquiv F (D i) F h.2.some
        rw [Module.finrank_self] at this
        exact this
      · exact absurd ⟨h.1, h.2.1⟩ (hnquad i)
    -- at least one factor is `M₂(F)`
    have hex : ∃ i : Fin n, d i = 2 := by
      by_contra hno
      push Not at hno
      -- all `d i = 1`, so every factor is `F`, giving `S ≃ₐ[F] Fin n → F`
      have hn1 : ∀ i : Fin n, d i = 1 := by
        intro i
        rcases h12 i with h | h
        · exact h
        · exact absurd h (hno i)
      -- each factor `Matrix (Fin (d i)) (Fin (d i)) (D i)` is `F`
      have hfac : ∀ i : Fin n, Nonempty (Matrix (Fin (d i)) (Fin (d i)) (D i) ≃ₐ[F] F) := by
        intro i
        rcases hclass i with h | h | h
        · obtain ⟨eD⟩ := h.2
          let e1 : Matrix (Fin (d i)) (Fin (d i)) (D i) ≃ₐ[F] D i :=
            (hn1 i).symm ▸ (Zpd.Dim8Main.matrix1AlgEquiv F (D i))
          exact ⟨e1.trans eD⟩
        · exact absurd h.1 (hno i)
        · exact absurd h.1 (hno i)
      -- combine into `S ≃ₐ[F] (Fin n → F)`
      have hall : Nonempty (S ≃ₐ[F] (Fin n → F)) := by
        have eprod : (Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) ≃ₐ[F] (Fin n → F) :=
          AlgEquiv.piCongrRight fun i => (hfac i).some
        exact ⟨e.trans eprod⟩
      exact hns n hall
    exact ⟨h12, hex, hfr1⟩


/-! ## Helpers for the algebraic form of (3.2) -/

/-- Reindexing a product of copies of a fixed `F`-algebra along an equivalence
of index types. -/
def arrowCongrAlgEquiv (F : Type u) [CommSemiring F] {ι ι' : Type*} (e : ι ≃ ι')
    (S : Type v) [Semiring S] [Algebra F S] : (ι → S) ≃ₐ[F] (ι' → S) where
  toFun f i' := f (e.symm i')
  invFun g i := g (e i)
  left_inv f := by funext i; simp only [Equiv.symm_apply_apply]
  right_inv g := by funext i'; simp only [Equiv.apply_symm_apply]
  map_mul' f g := rfl
  map_add' f g := rfl
  map_smul' r f := rfl

/-- `Fin 2 → S ≃ₐ S × S` for an `F`-algebra `S`. -/
def finTwoArrowAlgEquiv (F : Type u) [CommSemiring F] (S : Type v) [Semiring S]
    [Algebra F S] : (Fin 2 → S) ≃ₐ[F] S × S where
  toFun f := (f 0, f 1)
  invFun p := fun i => if i = 0 then p.1 else p.2
  left_inv f := by
    funext i
    fin_cases i
    · show (if (0 : Fin 2) = 0 then f 0 else f 1) = f 0
      rw [if_pos rfl]
    · show (if (1 : Fin 2) = 0 then f 0 else f 1) = f 1
      rw [if_neg (by norm_num)]
  right_inv p := by
    show (if (0 : Fin 2) = 0 then p.1 else p.2,
          if (1 : Fin 2) = 0 then p.1 else p.2) = p
    rw [if_pos rfl, if_neg (by norm_num)]
  map_mul' f g := rfl
  map_add' f g := rfl
  map_smul' r f := rfl

/-- Mapping an `F`-algebra equivalence over the entries of a square matrix
gives an `F`-algebra equivalence of matrix algebras. -/
def matrixMapAlgEquiv {F : Type u} {D : Type v} {E : Type w} [Field F] [Ring D] [Algebra F D]
    [Ring E] [Algebra F E] (f : D ≃ₐ[F] E) (m : ℕ) :
    Matrix (Fin m) (Fin m) D ≃ₐ[F] Matrix (Fin m) (Fin m) E where
  toFun M := M.map (f : D → E)
  invFun M := M.map (f.symm : E → D)
  left_inv M := by ext i j; simp only [Matrix.map_apply, AlgEquiv.symm_apply_apply]
  right_inv M := by ext i j; simp only [Matrix.map_apply, AlgEquiv.apply_symm_apply]
  map_mul' M N := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  map_add' M N := by ext i j; simp only [Matrix.map_apply, Matrix.add_apply, map_add]
  map_smul' r M := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, map_smul]

/-- Splitting a product of `F`-algebras along a decidable predicate, as an
`F`-algebra equivalence. -/
def piSubtypeAlgEquiv (F : Type u) [CommSemiring F] {ι : Type*} (p : ι → Prop) [DecidablePred p]
    (A : ι → Type v) [∀ i, Ring (A i)] [∀ i, Algebra F (A i)] :
    ((i : ι) → A i) ≃ₐ[F] ((i : {x // p x}) → A i.1) × ((i : {x // ¬ p x}) → A i.1) :=
  AlgEquiv.ofCommutes
    (RingEquiv.piEquivPiSubtypeProd (Y := A) p)
    (by intro r; rfl)


/-! ## The algebraic dichotomy (3.2) -/

/-- **The algebraic form of (3.2).** Let `S` be a semisimple zpd `F`-algebra of
dimension `8`, not a product of copies of `F`, with Wedderburn--Artin
decomposition `S ≃ₐ[F] ∏ i, M_{d i}(D i)`.  Then `S` is one of:

* `M₂(L)` for a quadratic field extension `L/F` (simple branch);
* `M₂(F) × M₂(F)`;
* `M₂(F) × F^t` with `0 ≤ t ≤ 4`. -/
theorem semisimple_quotient_dichotomy (F : Type u) (S : Type v) [Field F] [Ring S]
    [Algebra F S] [FiniteDimensional F S] [IsSemisimpleRing S]
    (hdim : Module.finrank F S ≤ 8)
    (hzpd : IsZPDAlgebra (K := F) (A := S))
    (hns : ∀ k : ℕ, ¬ Nonempty (S ≃ₐ[F] (Fin k → F)))
    (n : ℕ) (D : Fin n → Type v) (d : Fin n → ℕ)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)] [∀ i, Module.Finite F (D i)]
    (hd : ∀ i, NeZero (d i))
    (e : S ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) :
    (∃ (L : Type v) (_ : Field L) (_ : Algebra F L),
        Module.finrank F L = 2 ∧ Nonempty (S ≃ₐ[F] Matrix (Fin 2) (Fin 2) L)) ∨
    Nonempty (S ≃ₐ[F] Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F) ∨
    ∃ t : ℕ, t ≤ 4 ∧ Nonempty (S ≃ₐ[F] Matrix (Fin 2) (Fin 2) F × (Fin t → F)) := by
  classical
  rcases semisimple_quotient_case_split F S hdim hzpd hns n D d hd e with hquad | ⟨h12, hex, hfr1⟩
  · -- simple branch
    obtain ⟨i, hi2, hif⟩ := hquad
    exact Or.inl (simple_branch_of_quadratic_factor F S hdim n D d hd e i hi2 hif)
  · -- `M₂(F)`-block branch
    set p : Fin n → Prop := fun i => d i = 2 with hpdef
    -- factor equivalence on the `d i = 2` part
    have hfac2 : ∀ i : {i : Fin n // p i},
        Nonempty (Matrix (Fin (d i.1)) (Fin (d i.1)) (D i.1) ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) := by
      intro i
      have hpi : d i.1 = 2 := i.2
      rcases simple_factor_classification F S hdim hzpd n D d hd e i.1 with h | h | h
      · exact absurd (h.1.symm.trans hpi) (by norm_num : (1 : ℕ) ≠ 2)
      · obtain ⟨eD⟩ := h.2
        let eM : Matrix (Fin (d i.1)) (Fin (d i.1)) (D i.1) ≃ₐ[F]
            Matrix (Fin 2) (Fin 2) (D i.1) := hpi.symm ▸ AlgEquiv.refl
        exact ⟨eM.trans (matrixMapAlgEquiv eD 2)⟩
      · exact absurd ((hfr1 i.1 hpi).symm.trans h.2.1) (by norm_num : (1 : ℕ) ≠ 2)
    -- factor equivalence on the `d i = 1` part
    have hfac1 : ∀ i : {i : Fin n // ¬ p i},
        Nonempty (Matrix (Fin (d i.1)) (Fin (d i.1)) (D i.1) ≃ₐ[F] F) := by
      intro i
      have hni : ¬ p i.1 := i.2
      have hd1 : d i.1 = 1 := by
        rcases h12 i.1 with h | h
        · exact h
        · exact absurd h hni
      rcases simple_factor_classification F S hdim hzpd n D d hd e i.1 with h | h | h
      · obtain ⟨eD⟩ := h.2
        let e1 : Matrix (Fin (d i.1)) (Fin (d i.1)) (D i.1) ≃ₐ[F] D i.1 :=
          hd1.symm ▸ (Zpd.Dim8Main.matrix1AlgEquiv F (D i.1))
        exact ⟨e1.trans eD⟩
      · exact absurd h.1 hni
      · exact absurd h.1 hni
    -- reindex the product
    let A : Fin n → Type v := fun i => Matrix (Fin (d i)) (Fin (d i)) (D i)
    let k : ℕ := Fintype.card {i : Fin n // p i}
    let t : ℕ := Fintype.card {i : Fin n // ¬ p i}
    have hsplit : (Π i, A i) ≃ₐ[F]
        (Π i : {i : Fin n // p i}, A i.1) × (Π i : {i : Fin n // ¬ p i}, A i.1) :=
      piSubtypeAlgEquiv F p A
    have hA2 : (Π i : {i : Fin n // p i}, A i.1) ≃ₐ[F]
        (Π i : {i : Fin n // p i}, Matrix (Fin 2) (Fin 2) F) :=
      AlgEquiv.piCongrRight fun i => (hfac2 i).some
    have hA1 : (Π i : {i : Fin n // ¬ p i}, A i.1) ≃ₐ[F]
        (Π i : {i : Fin n // ¬ p i}, F) :=
      AlgEquiv.piCongrRight fun i => (hfac1 i).some
    have hre2 : (Π i : {i : Fin n // p i}, Matrix (Fin 2) (Fin 2) F) ≃ₐ[F]
        (Fin k → Matrix (Fin 2) (Fin 2) F) :=
      arrowCongrAlgEquiv F (Fintype.equivFin {i : Fin n // p i}) (Matrix (Fin 2) (Fin 2) F)
    have hre1 : (Π i : {i : Fin n // ¬ p i}, F) ≃ₐ[F] (Fin t → F) :=
      arrowCongrAlgEquiv F (Fintype.equivFin {i : Fin n // ¬ p i}) F
    have hS : S ≃ₐ[F] (Fin k → Matrix (Fin 2) (Fin 2) F) × (Fin t → F) :=
      e.trans (hsplit.trans ((hA2.prodCongr hA1).trans (hre2.prodCongr hre1)))
    -- the dimension count `4 * k + t = dim S ≤ 8`
    have hsum : ∑ i : Fin n, d i * d i * Module.finrank F (D i) = Module.finrank F S := by
      have h := e.toLinearEquiv.finrank_eq
      rw [Module.finrank_pi_fintype] at h
      have hterm : ∀ j : Fin n, Module.finrank F (Matrix (Fin (d j)) (Fin (d j)) (D j)) =
          d j * d j * Module.finrank F (D j) := by
        intro j; rw [Module.finrank_matrix]; simp [Fintype.card_fin]
      simp_rw [hterm] at h
      exact h.symm
    have hterm_ite : ∀ i : Fin n, d i * d i * Module.finrank F (D i) =
        if p i then 4 else 1 := by
      intro i
      by_cases hpi : p i
      · have hdi : d i = 2 := hpi
        have hf : Module.finrank F (D i) = 1 := hfr1 i hdi
        rw [if_pos hpi, hdi, hf]
      · have hdi : d i = 1 := by
          rcases h12 i with h | h
          · exact h
          · exact absurd h hpi
        have hf : Module.finrank F (D i) = 1 := by
          rcases simple_factor_classification F S hdim hzpd n D d hd e i with h | h | h
          · obtain ⟨eD⟩ := h.2
            have hfr := finrank_eq_of_algEquiv F (D i) F eD
            rw [Module.finrank_self] at hfr
            exact hfr
          · exact absurd h.1 hpi
          · exact absurd h.1 hpi
        rw [if_neg hpi, hdi, hf]
    have hcount_sum : ∑ i : Fin n, (if p i then (4:ℕ) else 1) =
        Module.finrank F S := by
      rw [← hsum]
      exact Finset.sum_congr rfl (fun i _ => (hterm_ite i).symm)
    have hkcard : k = (Finset.univ.filter p).card := by
      rw [show k = Fintype.card {i : Fin n // p i} from rfl, Fintype.card_subtype]
    have htcard : t = (Finset.univ.filter (fun i => ¬ p i)).card := by
      rw [show t = Fintype.card {i : Fin n // ¬ p i} from rfl, Fintype.card_subtype]
    have hcount : 4 * k + t = Module.finrank F S := by
      rw [Finset.sum_ite (fun _ => (4:ℕ)) (fun _ => (1:ℕ))] at hcount_sum
      rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one] at hcount_sum
      rw [hkcard, htcard, mul_comm]
      exact hcount_sum
    have hk1 : 1 ≤ k := by
      obtain ⟨i, hi⟩ := hex
      rw [hkcard]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hkpos : 0 < k := hk1
    have hkle : k ≤ 2 := by
      have h4 : 4 * k ≤ 8 := by
        have hle : 4 * k ≤ Module.finrank F S := by
          calc 4 * k ≤ 4 * k + t := Nat.le_add_right (4 * k) t
            _ = Module.finrank F S := hcount
        exact le_trans hle hdim
      have h42 : 4 * k ≤ 4 * 2 := by norm_num at h4 ⊢; exact h4
      exact Nat.le_of_mul_le_mul_left h42 (by norm_num)
    have hkcases : k = 1 ∨ k = 2 := eq_one_or_eq_two_of_pos_le_two hkpos hkle
    rcases hkcases with hk | hk
    · -- `k = 1`: `M₂(F) × F^t` with `t ≤ 4`
      have htle : t ≤ 4 := by
        have hc : 4 + t ≤ 8 := by
          have h := hcount
          rw [hk] at h
          rw [show 4 * 1 + t = 4 + t by norm_num] at h
          exact le_trans (le_of_eq h) hdim
        by_contra hgt
        have h5 : 5 ≤ t := Nat.succ_le_of_lt (Nat.lt_of_not_le hgt)
        have h9 : 9 ≤ 4 + t := by
          have h' : 4 + 5 ≤ 4 + t := Nat.add_le_add_left h5 4
          exact le_trans (by norm_num) h' 
        exact absurd (le_trans h9 hc) (by norm_num)
      refine Or.inr (Or.inr ⟨t, htle, ?_⟩)
      have hfun : (Fin 1 → Matrix (Fin 2) (Fin 2) F) ≃ₐ[F] Matrix (Fin 2) (Fin 2) F :=
        AlgEquiv.funUnique F (Fin 1) (Matrix (Fin 2) (Fin 2) F)
      rw [hk] at hS
      exact ⟨hS.trans (hfun.prodCongr (AlgEquiv.refl : (Fin t → F) ≃ₐ[F] (Fin t → F)))⟩
    · -- `k = 2`: `t = 0`, giving `M₂(F) × M₂(F)`
      have ht0 : t = 0 := by
        have hc := hcount
        rw [hk] at hc
        have hle : 8 + t ≤ 8 := by
          have h' : 4 * 2 + t ≤ Module.finrank F S := le_of_eq hc
          exact le_trans (by simpa using h') hdim
        have heq : 8 + t = 8 := le_antisymm hle (Nat.le_add_right 8 t)
        exact Nat.add_left_cancel (n := 8) (by simpa using heq)
      rw [hk, ht0] at hS
      have htwo : (Fin 2 → Matrix (Fin 2) (Fin 2) F) ≃ₐ[F]
          Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F :=
        finTwoArrowAlgEquiv F (Matrix (Fin 2) (Fin 2) F)
      have hdrop := AlgEquiv.prodUnique (R := F)
        (A := Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F) (B := Fin 0 → F)
      exact Or.inr (Or.inl ⟨hS.trans ((htwo.prodCongr (AlgEquiv.refl : (Fin 0 → F) ≃ₐ[F] (Fin 0 → F))).trans hdrop)⟩)

end
end Dim8Factor
end Zpd
