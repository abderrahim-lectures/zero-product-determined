import Research.Zpd.MunnSemisimple
import Research.Zpd.MunnBFieldExtension
import Research.Zpd.MunnBase
import Research.Zpd.MunnSemisimpleTransfer

open Research.Zpd

/-!
# Zero-product balancedness for `thm:semisimple` (iv)

This file proves part (iv) of Theorem `thm:semisimple` of
`zpd-munn-algebras.tex`: for a finite-dimensional semisimple coefficient
algebra `B ≅ ∏ᵢ M_{kᵢ}(Dᵢ)` modelled as `MatProd ι D k`, and a matrix
`P ∈ M_n(B)`, the Munn algebra `M(B,P)` is zero-product balanced if and only
if every component `Pᵢ` has `Dᵢ`-rank `0`, or at least `2`, or rank `1` with
`Dᵢ = F`.

The proof has two layers:

* a component witness: over a finite-dimensional division `F`-algebra `D`
  with `dim_F D ≥ 2`, a rank-one block matrix `P` over `M_k(D)` admits an
  explicit separating functional `ψ` whose value on an associator tensor in
  `T(F_P)` is nonzero, so `T(F_P) ⊄ Z_2(F_P)`;
* an assembly step transporting this witness along the coordinate projection
  from the product algebra `MatProd ι D k` to the failing component.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false

namespace Zpd
namespace MunnPaperM

/-! ## Separating functionals on a division algebra -/

section DualSep

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]

/-- If `ω ∈ D` is not in the image of the structure map `F → D`, there are
`F`-linear functionals `f, g : D →ₗ[F] F` with `f 1 = 1`, `f ω = 0`,
`g 1 = 0`, `g ω = 1`. This is the division-ring version of
`Zpd.MunnB.exists_dual_sep`. -/
lemma exists_dual_sep_div {ω : D} (hω : ∀ c : F, algebraMap F D c ≠ ω) :
    ∃ f g : D →ₗ[F] F, f 1 = 1 ∧ f ω = 0 ∧ g 1 = 0 ∧ g ω = 1 := by
  -- The line `F ∙ 1` is a proper subspace of `D`: `ω` does not lie on it.
  let p : Submodule F D := Submodule.span F ({1} : Set D)
  have h1p : (1 : D) ∈ p := Submodule.subset_span (Set.mem_singleton (1 : D))
  have hωp : ω ∉ p := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hc' : algebraMap F D c = ω := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact hc
    exact hω c hc'
  -- Start with a functional taking value `1` at `1` (defined on `⊥`).
  obtain ⟨f0, -, hf0⟩ := LinearMap.exists_extend_of_notMem
    (p := (⊥ : Submodule F D)) (v := (1 : D)) (f := 0)
    (by
      intro h
      simp only [Submodule.mem_bot] at h
      exact one_ne_zero h) (1 : F)
  -- Extend its restriction to `F ∙ 1`, prescribing value `0` at `ω`.
  let f0p : p →ₗ[F] F := f0.comp p.subtype
  obtain ⟨f, hfcomp, hfω⟩ :=
    LinearMap.exists_extend_of_notMem (p := p) (v := ω) f0p hωp 0
  have hf1 : f 1 = 1 := by
    have h := congrArg (fun L : p →ₗ[F] F => L ⟨1, h1p⟩) hfcomp
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, f0p, hf0] at h
    exact h
  -- A functional vanishing on `F ∙ 1` with value `1` at `ω`.
  obtain ⟨g, hgcomp, hgω⟩ :=
    LinearMap.exists_extend_of_notMem (p := p) (v := ω)
      (0 : p →ₗ[F] F) hωp (1 : F)
  have hg1 : g 1 = 0 := by
    have h := congrArg (fun L : p →ₗ[F] F => L ⟨1, h1p⟩) hgcomp
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_subtype] at h
    exact h
  exact ⟨f, g, hf1, hfω, hg1, hgω⟩

/-- A finite-dimensional division `F`-algebra of `F`-dimension at least `2`
has an element outside the image of `F`. -/
lemma exists_not_mem_algebraMap_range [FiniteDimensional F D]
    (hd : 2 ≤ Module.finrank F D) :
    ∃ ω : D, ∀ c : F, algebraMap F D c ≠ ω := by
  by_contra hall
  have hall' : ∀ x : D, ∃ c : F, algebraMap F D c = x := by
    intro x
    by_contra hx
    exact hall ⟨x, fun c hc => hx ⟨c, hc⟩⟩
  -- Every element is a scalar multiple of `1`, so `D` is spanned by `1`.
  have htop : (⊤ : Submodule F D) ≤ Submodule.span F ({1} : Set D) := by
    intro x _
    obtain ⟨c, hc⟩ := hall' x
    rw [← hc, Algebra.algebraMap_eq_smul_one]
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  have htop' : (⊤ : Submodule F D) = Submodule.span F ({1} : Set D) :=
    le_antisymm htop le_top
  have hfr : Module.finrank F D = 1 := by
    rw [← finrank_top F D, htop']
    exact finrank_span_singleton one_ne_zero
  rw [hfr] at hd
  exact Nat.not_succ_le_self 1 hd

end DualSep

end MunnPaperM
end Zpd

namespace Zpd
namespace MunnPaperM

/-! ## Rank-one block witness over a division algebra -/

section RankOneWitness

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]

/-- Unfolding of the left factor map of a rank-one block factorization. -/
lemma factorLeft_apply' {n k : ℕ} (u : Fin n × Fin k → D)
    (x : Fin n → Matrix (Fin k) (Fin k) D) (a : Fin k) :
    Zpd.MunnPaper.factorLeft (F := F) u x a =
      ∑ j : Fin n, ∑ c : Fin k, x j a c * u (j, c) := rfl

/-- Unfolding of the right factor map of a rank-one block factorization. -/
lemma factorRight_apply' {n k : ℕ} (v : Fin n × Fin k → D)
    (y : Fin n → Matrix (Fin k) (Fin k) D) (b : Fin k) :
    Zpd.MunnPaper.factorRight (F := F) v y b =
      ∑ l : Fin n, ∑ e : Fin k, v (l, e) * y l e b := rfl

/-- Row multiplication of a vector by a rank-one block matrix produces a
rank-one matrix with left factor `factorLeft u x`. -/
lemma rowMul_rankOne {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (u v : Fin n × Fin k → D)
    (hfac : ∀ (j l : Fin n) (c e : Fin k), P j l c e = u (j, c) * v (l, e))
    (x : Fin n → Matrix (Fin k) (Fin k) D) (l' : Fin n) :
    rowMul x P l' =
      Matrix.vecMulVec (Zpd.MunnPaper.factorLeft (F := F) u x) (fun e => v (l', e)) := by
  ext a e
  rw [rowMul_apply]
  simp only [Matrix.sum_apply, Matrix.mul_apply, hfac, Matrix.vecMulVec_apply,
    factorLeft_apply']
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_assoc]

/-- Row multiplication twice by a rank-one block matrix produces a rank-one
matrix whose right factor is `factorRight v` of the corresponding column. -/
lemma rowMul_rowMul_rankOne {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (u v : Fin n × Fin k → D)
    (hfac : ∀ (j l : Fin n) (c e : Fin k), P j l c e = u (j, c) * v (l, e))
    (x : Fin n → Matrix (Fin k) (Fin k) D)
    (Y : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) (j' : Fin n) :
    rowMul (rowMul x P) Y j' =
      Matrix.vecMulVec (Zpd.MunnPaper.factorLeft (F := F) u x)
        (Zpd.MunnPaper.factorRight (F := F) v (fun l => Y l j')) := by
  ext a e
  rw [rowMul_apply]
  simp only [Matrix.sum_apply, Matrix.mul_apply, rowMul_rankOne (F := F) P u v hfac x,
    Matrix.vecMulVec_apply, factorRight_apply']
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_assoc]

/-- The left factor of `rowMul (rowMul x P) Y` for a rank-one block matrix. -/
lemma factorLeft_rowMul_rowMul_rankOne {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (u v : Fin n × Fin k → D)
    (hfac : ∀ (j l : Fin n) (c e : Fin k), P j l c e = u (j, c) * v (l, e))
    (x : Fin n → Matrix (Fin k) (Fin k) D)
    (Y : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)) (a : Fin k) :
    Zpd.MunnPaper.factorLeft (F := F) u (rowMul (rowMul x P) Y) a =
      Zpd.MunnPaper.factorLeft (F := F) u x a *
        (∑ j : Fin n, ∑ c : Fin k,
          Zpd.MunnPaper.factorRight (F := F) v (fun l => Y l j) c * u (j, c)) := by
  rw [factorLeft_apply']
  simp only [rowMul_rowMul_rankOne (F := F) P u v hfac x Y, Matrix.vecMulVec_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_assoc]

/-- Column multiplication by a rank-one block matrix produces a rank-one matrix
with right factor `factorRight v y`. -/
lemma colMul_rankOne {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (u v : Fin n × Fin k → D)
    (hfac : ∀ (j l : Fin n) (c e : Fin k), P j l c e = u (j, c) * v (l, e))
    (y : Fin n → Matrix (Fin k) (Fin k) D) (l' : Fin n) :
    colMul P y l' =
      Matrix.vecMulVec (fun a => u (l', a)) (Zpd.MunnPaper.factorRight (F := F) v y) := by
  ext a e
  rw [colMul_apply]
  simp only [Matrix.sum_apply, Matrix.mul_apply, hfac, Matrix.vecMulVec_apply,
    factorRight_apply']
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_assoc]

/-- Column multiplication of `colMul P y` by a matrix produces a rank-one
matrix with left factor `factorLeft u` of the corresponding row. -/
lemma colMul_colMul_rankOne {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (u v : Fin n × Fin k → D)
    (hfac : ∀ (j l : Fin n) (c e : Fin k), P j l c e = u (j, c) * v (l, e))
    (Y : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (y : Fin n → Matrix (Fin k) (Fin k) D) (i' : Fin n) :
    colMul Y (colMul P y) i' =
      Matrix.vecMulVec (Zpd.MunnPaper.factorLeft (F := F) u (fun l => Y i' l))
        (Zpd.MunnPaper.factorRight (F := F) v y) := by
  ext a e
  rw [colMul_apply]
  simp only [Matrix.sum_apply, Matrix.mul_apply, colMul_rankOne (F := F) P u v hfac y,
    Matrix.vecMulVec_apply, factorLeft_apply']
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_assoc]

/-- The right factor of `colMul Y (colMul P y)` for a rank-one block matrix. -/
lemma factorRight_colMul_colMul_rankOne {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (u v : Fin n × Fin k → D)
    (hfac : ∀ (j l : Fin n) (c e : Fin k), P j l c e = u (j, c) * v (l, e))
    (Y : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (y : Fin n → Matrix (Fin k) (Fin k) D) (e : Fin k) :
    Zpd.MunnPaper.factorRight (F := F) v (colMul Y (colMul P y)) e =
      (∑ j : Fin n, ∑ c : Fin k,
        v (j, c) * Zpd.MunnPaper.factorLeft (F := F) u (fun l => Y j l) c) *
        Zpd.MunnPaper.factorRight (F := F) v y e := by
  rw [factorRight_apply']
  simp only [colMul_colMul_rankOne (F := F) P u v hfac Y y, Matrix.vecMulVec_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_assoc]

end RankOneWitness

end MunnPaperM
end Zpd

namespace Zpd
namespace MunnPaperM

/-! ## Concrete single-entry matrix `Y` and its pairings -/

section ConcreteWitness

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]
  {n k : ℕ} {u v : Fin n × Fin k → D}
  {j0 : Fin n} {c0 : Fin k} {l0 : Fin n} {e0 : Fin k} {α : D}
  {Y : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D)}

/-- The right factor of `Y` at a single-column matrix `j ↦ Y l j`. -/
lemma factorRight_Y
    (hY : ∀ (j l : Fin n) (c e : Fin k),
      Y j l c e = if j = l0 ∧ l = j0 ∧ c = e0 ∧ e = c0 then α else 0)
    (j : Fin n) (c : Fin k) :
    Zpd.MunnPaper.factorRight (F := F) v (fun l => Y l j) c =
      if j = j0 ∧ c = c0 then v (l0, e0) * α else 0 := by
  rw [factorRight_apply']
  by_cases h : j = j0 ∧ c = c0
  · rw [ite_eq_left h]
    rw [Finset.sum_eq_single l0]
    · rw [Finset.sum_eq_single e0]
      · rw [hY l0 j e0 c, ite_eq_left ⟨rfl, h.1, rfl, h.2⟩]
      · intro e _ he
        rw [hY l0 j e c, ite_eq_right (by intro hh; exact he hh.2.2.1), mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ e0) hmem
    · intro l _ hl
      apply Finset.sum_eq_zero
      intro e _
      rw [hY l j e c, ite_eq_right (by intro hh; exact hl hh.1), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ l0) hmem
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro e _
    rw [hY l j e c, ite_eq_right (by intro hh; exact h ⟨hh.2.1, hh.2.2.2⟩), mul_zero]

/-- The left factor of `Y` at a single-row matrix `l ↦ Y j l`. -/
lemma factorLeft_Y
    (hY : ∀ (j l : Fin n) (c e : Fin k),
      Y j l c e = if j = l0 ∧ l = j0 ∧ c = e0 ∧ e = c0 then α else 0)
    (j : Fin n) (c : Fin k) :
    Zpd.MunnPaper.factorLeft (F := F) u (fun l => Y j l) c =
      if j = l0 ∧ c = e0 then α * u (j0, c0) else 0 := by
  rw [factorLeft_apply']
  by_cases h : j = l0 ∧ c = e0
  · rw [ite_eq_left h]
    rw [Finset.sum_eq_single j0]
    · rw [Finset.sum_eq_single c0]
      · rw [hY j j0 c c0, ite_eq_left ⟨h.1, rfl, h.2, rfl⟩]
      · intro c' _ hc'
        rw [hY j j0 c c', ite_eq_right (by intro hh; exact hc' hh.2.2.2), zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ c0) hmem
    · intro l' _ hl'
      apply Finset.sum_eq_zero
      intro c' _
      rw [hY j l' c c', ite_eq_right (by intro hh; exact hl' hh.2.1), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ j0) hmem
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro l' _
    apply Finset.sum_eq_zero
    intro c' _
    rw [hY j l' c c', ite_eq_right (by intro hh; exact h ⟨hh.1, hh.2.2.1⟩), zero_mul]

/-- The left scalar pairing of `Y` equals `v (l0, e0) * α * u (j0, c0)`. -/
lemma sum_factorRight_Y
    (hY : ∀ (j l : Fin n) (c e : Fin k),
      Y j l c e = if j = l0 ∧ l = j0 ∧ c = e0 ∧ e = c0 then α else 0) :
    (∑ j : Fin n, ∑ c : Fin k,
      Zpd.MunnPaper.factorRight (F := F) v (fun l => Y l j) c * u (j, c)) =
      v (l0, e0) * α * u (j0, c0) := by
  rw [Finset.sum_eq_single j0]
  · rw [Finset.sum_eq_single c0]
    · rw [factorRight_Y (F := F) (v := v) hY j0 c0, ite_eq_left ⟨rfl, rfl⟩]
    · intro c _ hc
      rw [factorRight_Y (F := F) (v := v) hY j0 c, ite_eq_right (by intro hh; exact hc hh.2),
        zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ c0) hmem
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro c _
    rw [factorRight_Y (F := F) (v := v) hY j c, ite_eq_right (by intro hh; exact hj hh.1),
      zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ j0) hmem

/-- The right scalar pairing of `Y` equals `v (l0, e0) * α * u (j0, c0)`. -/
lemma sum_factorLeft_Y
    (hY : ∀ (j l : Fin n) (c e : Fin k),
      Y j l c e = if j = l0 ∧ l = j0 ∧ c = e0 ∧ e = c0 then α else 0) :
    (∑ j : Fin n, ∑ c : Fin k,
      v (j, c) * Zpd.MunnPaper.factorLeft (F := F) u (fun l => Y j l) c) =
      v (l0, e0) * α * u (j0, c0) := by
  rw [Finset.sum_eq_single l0]
  · rw [Finset.sum_eq_single e0]
    · rw [factorLeft_Y (F := F) (u := u) hY l0 e0, ite_eq_left ⟨rfl, rfl⟩, mul_assoc]
    · intro c _ hc
      rw [factorLeft_Y (F := F) (u := u) hY l0 c, ite_eq_right (by intro hh; exact hc hh.2),
        mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ e0) hmem
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro c _
    rw [factorLeft_Y (F := F) (u := u) hY j c, ite_eq_right (by intro hh; exact hj hh.1),
      mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ l0) hmem

end ConcreteWitness

end MunnPaperM
end Zpd

namespace Zpd
namespace MunnPaperM

/-! ## Component witness: a rank-one block over a division algebra of
`F`-dimension at least `2` fails zero-product balancedness -/

section RankOneBlockWitness

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D]

/-- Over a division `F`-algebra `D` of `F`-dimension at least `2`, a rank-one
block matrix `P ∈ M_n(M_k(D))` admits an explicit separating functional `ψ`
for which an associator tensor in `T(F_P)` has nonzero image, so
`T(F_P) ⊄ Z_2(F_P)`. -/
theorem exists_zpb_witness_of_blockRankOne {n k : ℕ}
    (P : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D))
    (hrank : Zpd.MunnPaper.blockRankOne (F := F) P)
    (hd : 2 ≤ Module.finrank F D) :
    ∃ (x y : Vec n (Matrix (Fin k) (Fin k) D))
      (Y : Mat n (Matrix (Fin k) (Fin k) D))
      (ψ : Vec n (Matrix (Fin k) (Fin k) D) →ₗ[F]
        Vec n (Matrix (Fin k) (Fin k) D) →ₗ[F] F),
        (∀ u v, sandwich (F := F) P u v = 0 → ψ u v = 0) ∧
        ψ (rowMul (rowMul x P) Y) y - ψ x (colMul Y (colMul P y)) ≠ 0 := by
  classical
  -- Factor the block matrix `\widehat P` as a column times a row.
  obtain ⟨uFin, vFin, huFin, hvFin, hfacFin⟩ :=
    Zpd.MunnPaper.exists_col_row_of_finrank_range_eq (F := F)
      (Zpd.MunnPaper.blockMatrixFin P) hrank
  let u : Fin n × Fin k → D := fun p => uFin (finProdFinEquiv p)
  let v : Fin n × Fin k → D := fun p => vFin (finProdFinEquiv p)
  have hu : ∃ p : Fin n × Fin k, u p ≠ 0 := by
    obtain ⟨i, hi⟩ := huFin
    refine ⟨finProdFinEquiv.symm i, ?_⟩
    simpa only [u, Equiv.apply_symm_apply] using hi
  have hv : ∃ p : Fin n × Fin k, v p ≠ 0 := by
    obtain ⟨i, hi⟩ := hvFin
    refine ⟨finProdFinEquiv.symm i, ?_⟩
    simpa only [v, Equiv.apply_symm_apply] using hi
  have hfac : ∀ (j l : Fin n) (c e : Fin k),
      P j l c e = u (j, c) * v (l, e) := by
    intro j l c e
    have h := hfacFin (finProdFinEquiv (j, c)) (finProdFinEquiv (l, e))
    have hre : Zpd.MunnPaper.blockMatrixFin P (finProdFinEquiv (j, c))
        (finProdFinEquiv (l, e)) = P j l c e := by
      simp only [Zpd.MunnPaper.blockMatrixFin, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Zpd.MunnPaper.blockMatrix]
    rw [hre] at h
    simpa only [u, v, Equiv.symm_apply_apply] using h
  -- Pick nonzero entries of the two factor vectors.
  obtain ⟨j0, c0, huc⟩ : ∃ (j0 : Fin n) (c0 : Fin k), u (j0, c0) ≠ 0 := by
    obtain ⟨⟨j0, c0⟩, h⟩ := hu
    exact ⟨j0, c0, h⟩
  obtain ⟨l0, e0, hve⟩ : ∃ (l0 : Fin n) (e0 : Fin k), v (l0, e0) ≠ 0 := by
    obtain ⟨⟨l0, e0⟩, h⟩ := hv
    exact ⟨l0, e0, h⟩
  -- A separating scalar and the two functionals.
  obtain ⟨ω, hω⟩ := exists_not_mem_algebraMap_range (F := F) (D := D) hd
  obtain ⟨f, g, hf1, hfω, hg1, hgω⟩ := exists_dual_sep_div (F := F) hω
  -- Vectors with prescribed factor values `e_{c0}` and `e_{e0}`.
  obtain ⟨x, hx⟩ :=
    Zpd.MunnPaper.factorLeft_surjective (F := F) u hu (Pi.single c0 (1 : D))
  obtain ⟨y, hy⟩ :=
    Zpd.MunnPaper.factorRight_surjective (F := F) v hv (Pi.single e0 (1 : D))
  -- The single-entry matrix `Y` with entry `α` at `(l0, j0)` row `e0` col `c0`.
  let α : D := (v (l0, e0))⁻¹ * ω * (u (j0, c0))⁻¹
  let Y : Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) D) :=
    fun j l => Matrix.of (fun c e =>
      if j = l0 ∧ l = j0 ∧ c = e0 ∧ e = c0 then α else 0)
  have hY : ∀ (j l : Fin n) (c e : Fin k),
      Y j l c e = if j = l0 ∧ l = j0 ∧ c = e0 ∧ e = c0 then α else 0 :=
    fun _ _ _ _ => rfl
  -- The entry product evaluates to `ω`.
  have hcalc : v (l0, e0) * α * u (j0, c0) = ω := by
    dsimp only [α]
    simp only [mul_assoc, inv_mul_cancel₀ huc, mul_one, mul_inv_cancel_left₀ hve]
  -- The two scalar contractions both equal `ω`.
  have hS1 : Zpd.MunnPaper.factorLeft (F := F) u (rowMul (rowMul x P) Y) c0 = ω := by
    rw [factorLeft_rowMul_rowMul_rankOne (F := F) P u v hfac x Y c0, hx,
      sum_factorRight_Y (F := F) hY, hcalc]
    rw [Pi.single_eq_same, one_mul]
  have hS2 : Zpd.MunnPaper.factorRight (F := F) v (colMul Y (colMul P y)) e0 = ω := by
    rw [factorRight_colMul_colMul_rankOne (F := F) P u v hfac Y y e0, hy,
      sum_factorLeft_Y (F := F) hY, hcalc]
    rw [Pi.single_eq_same, mul_one]
  -- The separating bilinear form.
  let ψ : Vec n (Matrix (Fin k) (Fin k) D) →ₗ[F]
      Vec n (Matrix (Fin k) (Fin k) D) →ₗ[F] F :=
    LinearMap.mk₂ F
      (fun u' v' => f (Zpd.MunnPaper.factorLeft (F := F) u u' c0) *
        g (Zpd.MunnPaper.factorRight (F := F) v v' e0))
      (fun u1 u2 v' => by
        simp only [map_add, Pi.add_apply, add_mul])
      (fun c u' v' => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc])
      (fun u' v1 v2 => by
        simp only [map_add, Pi.add_apply, mul_add])
      (fun c u' v' => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul]
        rw [mul_left_comm])
  have hψeval : ∀ (u' v' : Vec n (Matrix (Fin k) (Fin k) D)),
      ψ u' v' = f (Zpd.MunnPaper.factorLeft (F := F) u u' c0) *
        g (Zpd.MunnPaper.factorRight (F := F) v v' e0) := fun _ _ => rfl
  refine ⟨x, y, Y, ψ, ?_, ?_⟩
  · -- `ψ` vanishes on all zero-product pairs of `F_P`.
    intro u' v' huv
    rw [hψeval]
    have huv' : Zpd.MunnPaper.sandwich (F := F) P u' v' = 0 := by
      rw [Zpd.MunnPaper.sandwich_eq_Munn_sandwich (F := F) P]
      exact huv
    rcases (Zpd.MunnPaper.sandwich_eq_zero_iff_factor (F := F) P u v hfac).mp huv' with
      h | h
    · rw [h]
      simp only [Pi.zero_apply, map_zero, zero_mul]
    · rw [h]
      simp only [Pi.zero_apply, map_zero, mul_zero]
  · -- `ψ` takes value `-1` on the associator tensor.
    have hA : ψ (rowMul (rowMul x P) Y) y = 0 := by
      rw [hψeval, hS1, hy]
      rw [Pi.single_eq_same, hfω, hg1, mul_zero]
    have hB : ψ x (colMul Y (colMul P y)) = 1 := by
      rw [hψeval, hS2, hx]
      rw [Pi.single_eq_same, hf1, hgω, one_mul]
    rw [hA, hB]
    exact sub_ne_zero.mpr zero_ne_one

end RankOneBlockWitness

end MunnPaperM
end Zpd

namespace Zpd
namespace MunnPaperM

/-! ## Assembly: zero-product balancedness for the product model -/

section SemisimpleZpbAssembly

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : ι → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)]
  [∀ i, FiniteDimensional F (D i)] {k : ι → ℕ} {n : ℕ}

/-- The sandwich form of a matrix over a product algebra commutes with
evaluation at a component. -/
lemma sandwich_component (i0 : ι)
    (P : Matrix (Fin n) (Fin n) (Zpd.MunnPaper.MatProd ι D k))
    (z1 z2 : Vec n (Zpd.MunnPaper.MatProd ι D k)) :
    sandwich (F := F) P z1 z2 i0 =
      sandwich (F := F) (Zpd.MunnPaper.componentMatrix P i0)
        (fun j => z1 j i0) (fun j => z2 j i0) := by
  rw [sandwich_apply, sandwich_apply]
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k' _
  rw [Finset.sum_apply]
  rfl

/-- Row multiplication over a product algebra is componentwise. -/
lemma rowMul_component (i0 : ι) (z : Vec n (Zpd.MunnPaper.MatProd ι D k))
    (M : Mat n (Zpd.MunnPaper.MatProd ι D k)) (k' : Fin n) :
    (rowMul z M k') i0 =
      rowMul (fun j => z j i0) (fun j l => M j l i0) k' := by
  simp only [rowMul_apply, Finset.sum_apply]
  rfl

/-- Column multiplication over a product algebra is componentwise. -/
lemma colMul_component (i0 : ι) (M : Mat n (Zpd.MunnPaper.MatProd ι D k))
    (z : Vec n (Zpd.MunnPaper.MatProd ι D k)) (j' : Fin n) :
    (colMul M z j') i0 =
      colMul (fun j l => M j l i0) (fun j => z j i0) j' := by
  simp only [colMul_apply, Finset.sum_apply]
  rfl

/-- Row multiplication is compatible with projecting to a component. -/
lemma rowMul_proj_eq (i0 : ι) (z : Vec n (Zpd.MunnPaper.MatProd ι D k))
    (M : Mat n (Zpd.MunnPaper.MatProd ι D k)) :
    (fun k' => (rowMul z M k') i0) =
      rowMul (fun j => z j i0) (fun j l => M j l i0) := by
  funext k'
  exact rowMul_component i0 z M k'

/-- Column multiplication is compatible with projecting to a component. -/
lemma colMul_proj_eq (i0 : ι) (M : Mat n (Zpd.MunnPaper.MatProd ι D k))
    (z : Vec n (Zpd.MunnPaper.MatProd ι D k)) :
    (fun j' => (colMul M z j') i0) =
      colMul (fun j l => M j l i0) (fun j => z j i0) := by
  funext j'
  exact colMul_component i0 M z j'

/-- Theorem `thm:semisimple` (iv): for a finite product of matrix algebras
`MatProd ι D k` and `P ∈ M_n(MatProd ι D k)`, the Munn algebra `M(B,P)` is
zero-product balanced if and only if every component block has `Dᵢ`-rank `0`,
or at least `2`, or rank `1` with `dim_F Dᵢ = 1`. -/
theorem paper_thm_semisimple_zpb (hn : 1 ≤ n) (hk : ∀ i, 1 ≤ k i)
    (P : Matrix (Fin n) (Fin n) (Zpd.MunnPaper.MatProd ι D k)) :
    Research.Zpd.IsZeroProductBalanced (K := F)
      (A := MunnAlg F (Zpd.MunnPaper.MatProd ι D k) n P) ↔
      ∀ i : ι,
        Zpd.MunnPaper.blockRankZero (F := F) (Zpd.MunnPaper.componentMatrix P i) ∨
        Zpd.MunnPaper.blockRankGeTwo (F := F) (Zpd.MunnPaper.componentMatrix P i) ∨
        (Zpd.MunnPaper.blockRankOne (F := F) (Zpd.MunnPaper.componentMatrix P i) ∧
          Module.finrank F (D i) = 1) := by
  constructor
  · -- Failure direction: a failing component produces a separating functional
    -- on the product tensor space.
    intro hzpb
    by_contra hnot
    obtain ⟨i0, hi0⟩ := not_forall.mp hnot
    -- The failing component has block rank one and `dim_F D i0 ≥ 2`.
    have hnot0 : ¬ Zpd.MunnPaper.blockRankZero (F := F)
        (Zpd.MunnPaper.componentMatrix P i0) := fun h => hi0 (Or.inl h)
    have hnot2 : ¬ Zpd.MunnPaper.blockRankGeTwo (F := F)
        (Zpd.MunnPaper.componentMatrix P i0) := fun h => hi0 (Or.inr (Or.inl h))
    have hnot1 : ¬ (Zpd.MunnPaper.blockRankOne (F := F)
        (Zpd.MunnPaper.componentMatrix P i0) ∧ Module.finrank F (D i0) = 1) :=
      fun h => hi0 (Or.inr (Or.inr h))
    have hrank : Zpd.MunnPaper.blockRankOne (F := F)
        (Zpd.MunnPaper.componentMatrix P i0) := by
      rcases Zpd.MunnPaper.block_rank_cases (F := F)
        (Zpd.MunnPaper.componentMatrix P i0) with h0 | h1 | h2
      · exact absurd h0 hnot0
      · exact h1
      · exact absurd h2 hnot2
    have hdne : Module.finrank F (D i0) ≠ 1 :=
      fun hd1 => hnot1 ⟨hrank, hd1⟩
    have hdpos : 0 < Module.finrank F (D i0) :=
      Zpd.MunnPaper.finrank_pos_of_division (F := F) (D := D i0)
    have hd : 2 ≤ Module.finrank F (D i0) := by
      by_contra hlt
      have hle : Module.finrank F (D i0) ≤ 1 :=
        Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · exact (Nat.ne_of_gt hdpos) h0
      · exact hdne h1
    -- The component witness.
    obtain ⟨x0, y0, Y0, ψ0, hψ0zero, hψ0val⟩ :=
      exists_zpb_witness_of_blockRankOne (F := F) (D := D i0)
        (Zpd.MunnPaper.componentMatrix P i0) hrank hd
    -- Lift the vectors to the product along the `i0` coordinate.
    let x : Vec n (Zpd.MunnPaper.MatProd ι D k) := fun j => Pi.single i0 (x0 j)
    let y : Vec n (Zpd.MunnPaper.MatProd ι D k) := fun j => Pi.single i0 (y0 j)
    let Y : Mat n (Zpd.MunnPaper.MatProd ι D k) := fun j l => Pi.single i0 (Y0 j l)
    -- Projection of the product row space onto the component.
    let proj : Vec n (Zpd.MunnPaper.MatProd ι D k) →ₗ[F]
        Vec n (Matrix (Fin (k i0)) (Fin (k i0)) (D i0)) :=
      { toFun := fun z j => z j i0
        map_add' := fun z1 z2 => by funext j; rfl
        map_smul' := fun c z => by funext j; rfl }
    have hproj_x : proj x = x0 := by
      funext j
      simp only [proj, x, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
    have hproj_y : proj y = y0 := by
      funext j
      simp only [proj, y, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
    have hproj_Y : (fun j l => Y j l i0) = Y0 := by
      funext j l
      simp only [Y, Pi.single_eq_same]
    have hproj_P : (fun j l => P j l i0) =
        Zpd.MunnPaper.componentMatrix P i0 := rfl
    -- Abbreviate the failing component matrix.
    let P0 : Matrix (Fin n) (Fin n) (Matrix (Fin (k i0)) (Fin (k i0)) (D i0)) :=
      Zpd.MunnPaper.componentMatrix P i0
    -- The projected nested row product.
    have hrow1 : proj (rowMul (rowMul x P) Y) = rowMul (rowMul x0 P0) Y0 := by
      change (fun k' => (rowMul (rowMul x P) Y k') i0) =
        rowMul (rowMul x0 P0) Y0
      rw [rowMul_proj_eq i0 (rowMul x P) Y]
      have h1 : (fun j => (rowMul x P j) i0) =
          rowMul (fun j => x j i0) (fun j l => P j l i0) :=
        rowMul_proj_eq i0 x P
      have h2 : (fun j => x j i0) = x0 := by
        funext j
        simp only [x, Pi.single_eq_same]
      rw [h1, hproj_P, h2, hproj_Y]
    -- The projected nested column product.
    have hcol1 : proj (colMul Y (colMul P y)) = colMul Y0 (colMul P0 y0) := by
      change (fun j => (colMul Y (colMul P y) j) i0) =
        colMul Y0 (colMul P0 y0)
      rw [colMul_proj_eq i0 Y (colMul P y)]
      have h1 : (fun j => (colMul P y j) i0) =
          colMul (fun j l => P j l i0) (fun j => y j i0) :=
        colMul_proj_eq i0 P y
      have h2 : (fun j => y j i0) = y0 := by
        funext j
        simp only [y, Pi.single_eq_same]
      rw [h1, hproj_P, hproj_Y, h2]
    -- The separating functional on the product tensor square.
    let L : (Vec n (Zpd.MunnPaper.MatProd ι D k) ⊗[F]
        Vec n (Zpd.MunnPaper.MatProd ι D k)) →ₗ[F] F :=
      (TensorProduct.lift ψ0).comp (TensorProduct.map proj proj)
    have hL_tmul : ∀ (z1 z2 : Vec n (Zpd.MunnPaper.MatProd ι D k)),
        L (z1 ⊗ₜ[F] z2) = ψ0 (proj z1) (proj z2) := by
      intro z1 z2
      simp only [L, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
    -- `L` vanishes on the zero-product tensor space.
    have hLZ : ∀ t ∈ Z2Sand (F := F) P, L t = 0 := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
          rcases ht with ⟨z1, z2, hz, rfl⟩
          rw [hL_tmul]
          apply hψ0zero
          have hcomp := congrFun hz i0
          rw [sandwich_component i0 P z1 z2] at hcomp
          exact hcomp
      | zero => exact map_zero L
      | add z1 z2 _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
      | smul c z _ ih => rw [map_smul, ih, smul_zero]
    -- The associator tensor in the product `T(F_P)`.
    let t : Vec n (Zpd.MunnPaper.MatProd ι D k) ⊗[F]
        Vec n (Zpd.MunnPaper.MatProd ι D k) :=
      rowMul (rowMul x P) Y ⊗ₜ[F] y - x ⊗ₜ[F] colMul Y (colMul P y)
    have htTS : t ∈ TSand (F := F) P := Submodule.subset_span ⟨x, y, Y, rfl⟩
    have hLt : L t =
        ψ0 (rowMul (rowMul x0 P0) Y0) y0 -
          ψ0 x0 (colMul Y0 (colMul P0 y0)) := by
      simp only [t, map_sub, hL_tmul]
      rw [hrow1, hcol1, hproj_y, hproj_x]
    have hLt_ne : L t ≠ 0 := by
      rw [hLt]
      exact hψ0val
    have hnotTSle : ¬ TSand (F := F) P ≤ Z2Sand (F := F) P := by
      intro hle
      exact hLt_ne (hLZ t (hle htTS))
    exact hnotTSle ((paper_thm_zpb_reduction (F := F) hn P).mp hzpb)
  · -- Pass direction: the criterion gives zpd, hence zero-product
    -- balancedness.
    intro hcrit
    have hcore :=
      (Zpd.MunnPaper.paper_thm_semisimple_core (F := F) hn hk P).2.2
    exact Zpd.MunnPaperM.paper_cor_zpd_implies_zpb (F := F) P (hcore.mpr hcrit)

end SemisimpleZpbAssembly

end MunnPaperM
end Zpd

namespace Zpd
namespace MunnPaperM

/-! ## Bridge to the canonical `Zpd.Munn.IsMunnZPB` vocabulary -/

section IsMunnZPBBridge

variable {F : Type*} [Field F] {B : Type*} [Ring B] [Algebra F B] {n : ℕ}

/-- The two zero-product-balancedness vocabularies for a Munn algebra agree:
`Zpd.Munn.IsMunnZPB` on matrices and `Research.Zpd.IsZeroProductBalanced` on the type
synonym `MunnAlg`. -/
lemma isMunnZPB_iff_isZeroProductBalanced_munnAlg (P : Matrix (Fin n) (Fin n) B) :
    Zpd.Munn.IsMunnZPB (F := F) P ↔
      Research.Zpd.IsZeroProductBalanced (K := F) (A := MunnAlg F B n P) := by
  -- The zero-product tensor subspaces agree.
  have hZ2 : Z2 (Zpd.Munn.munnBilin (F := F) P) =
      Z2Algebra (K := F) (A := MunnAlg F B n P) := by
    rw [Z2Algebra, Z2_mulBilin_eq_span (F := F) (A := MunnAlg F B n P)]
    change Submodule.span F
        (zeroProductSet (Zpd.Munn.munnBilin (F := F) P)) =
      Submodule.span F {t : MunnAlg F B n P ⊗[F] MunnAlg F B n P |
        ∃ x y : MunnAlg F B n P, x * y = 0 ∧ t = x ⊗ₜ[F] y}
    congr 1
  constructor
  · intro h a b c
    have hmem := h (MunnAlg.toMat a) (MunnAlg.toMat b) (MunnAlg.toMat c)
    rw [hZ2] at hmem
    exact hmem
  · intro h X Y Z
    have hmem := h (MunnAlg.ofMat X) (MunnAlg.ofMat Y) (MunnAlg.ofMat Z)
    rw [← hZ2] at hmem
    exact hmem

end IsMunnZPBBridge

section SemisimpleZpbMunn

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : ι → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra F (D i)]
  [∀ i, FiniteDimensional F (D i)] {k : ι → ℕ} {n : ℕ}

/-- Theorem `thm:semisimple` (iv) in the canonical `Zpd.Munn.IsMunnZPB`
vocabulary. -/
theorem paper_thm_semisimple_zpb_Munn (hn : 1 ≤ n) (hk : ∀ i, 1 ≤ k i)
    (P : Matrix (Fin n) (Fin n) (Zpd.MunnPaper.MatProd ι D k)) :
    Zpd.Munn.IsMunnZPB (F := F) P ↔
      ∀ i : ι,
        Zpd.MunnPaper.blockRankZero (F := F) (Zpd.MunnPaper.componentMatrix P i) ∨
        Zpd.MunnPaper.blockRankGeTwo (F := F) (Zpd.MunnPaper.componentMatrix P i) ∨
        (Zpd.MunnPaper.blockRankOne (F := F) (Zpd.MunnPaper.componentMatrix P i) ∧
          Module.finrank F (D i) = 1) := by
  rw [isMunnZPB_iff_isZeroProductBalanced_munnAlg (F := F) P]
  exact paper_thm_semisimple_zpb hn hk P

end SemisimpleZpbMunn

end MunnPaperM
end Zpd