import Research.Zpd.AffineRankN11NoS1
import Research.Zpd.AffineRankN11Assembly

/-!
# Counterexample to `S1RankTwoAvoid` without the fibre-avoidance hypothesis

`S1RankTwoAvoid` as stated in `AffineRankN11NoS1.lean` omits both the
hypothesis `LinearMap.ker q = LinearMap.range (π ∘ borderUtoVNF)` and the
fibre-avoidance hypothesis `FiberAvoids π b`.  Even with the first added, the
statement is false: this module constructs `π`, `b`, `q` and six explicit
rank-two matrices in the slice `{A ∈ K_nf : q (π A) = q b}` whose common
annihilator in `Dual (Fin 6 → F2) × Dual (Fin 6 → F2)` is zero.
-/

open Matrix ZpdAffineRank
open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ZpdAffineRank
namespace N11

noncomputable section

/-! ## The concrete projection `π`, vector `b` and quotient map `q` -/

/-- `π : V_{K_nf} → F₂³` reads the entries `(0,1)`, `(1,0)` of the `6 × 6`
block and the bottom-right corner `(6,6)`. -/
def exPi : VNF F2 →ₗ[F2] (Fin 3 → F2) where
  toFun M := ![M.1 0 1, M.1 1 0, M.1 6 6]
  map_add' M N := by
    funext k
    fin_cases k <;> simp [Matrix.add_apply]
  map_smul' a M := by
    funext k
    fin_cases k <;> simp [Matrix.smul_apply]

/-- `q : F₂³ → F₂²` keeps the first two coordinates. -/
def exQ : (Fin 3 → F2) →ₗ[F2] (Fin 2 → F2) where
  toFun x := ![x 0, x 1]
  map_add' x y := by
    funext k
    fin_cases k <;> simp
  map_smul' a x := by
    funext k
    fin_cases k <;> simp

/-- The vector `b = (1,0,0)`. -/
def exB : Fin 3 → F2 := ![1, 0, 0]

/-- The standard basis vector of `F₂⁶`. -/
def stdVec6C (i : Fin 6) : Fin 6 → F2 := fun j => if j = i then 1 else 0

/-- The `6 × 6` matrix with ones at `(p,q)` and `(r,s)`. -/
def twoOne (p r q s : Fin 6) : Mat6 F2 :=
  fun i j =>
    (if i = p ∧ j = q then 1 else 0) +
    (if i = r ∧ j = s then 1 else 0)

/-! ## Basic properties of `exPi`, `exQ`, `exB` -/

lemma exB_ne_zero : exB ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [exB] at h0

lemma exQ_exB_ne_zero : exQ exB ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [exQ, exB] at h0

lemma exQ_surjective : Function.Surjective exQ := by
  intro y
  refine ⟨![y 0, y 1, 0], ?_⟩
  funext k
  fin_cases k <;> simp [exQ]

/-- The matrix with a single `1` at the bottom-right corner. -/
def exBorderMat : Mat7 F2 := fun i j => if i = 6 ∧ j = 6 then (1 : F2) else 0

lemma exBorderMat_mem_borderU : exBorderMat ∈ borderU F2 := by
  rw [mem_borderU]
  ext i j
  have hi : (Fin.castLE sixLEseven i : Fin 7) ≠ 6 := by
    intro heq
    have hv : (i : ℕ) = 6 := by simpa using congrArg Fin.val heq
    exact Nat.ne_of_lt i.isLt hv
  simp [topLeftLinear, exBorderMat, hi]

/-- The standard basis vector `e₆` of `F₂⁶`, used to build a border matrix. -/
def exBorderD : borderU F2 := ⟨exBorderMat, exBorderMat_mem_borderU⟩

/-- The range of `exPi` restricted to the border space is the line spanned by
`(0,0,1)`. -/
lemma exPi_border_range :
    LinearMap.range (exPi.comp (borderUtoVNF F2)) = F2 ∙ stdVec3 2 := by
  apply le_antisymm
  · rintro _ ⟨B, rfl⟩
    have htop : topLeftLinear F2 B.1 = 0 := (mem_borderU B.1).mp B.2
    have h01 : B.1 0 1 = 0 := by
      have hval := congrFun (congrFun htop 0) 1
      simpa [topLeftLinear, Matrix.submatrix, Fin.castLE] using hval
    have h10 : B.1 1 0 = 0 := by
      have hval := congrFun (congrFun htop 1) 0
      simpa [topLeftLinear, Matrix.submatrix, Fin.castLE] using hval
    refine Submodule.mem_span_singleton.mpr ⟨B.1 6 6, ?_⟩
    funext k
    fin_cases k <;> simp [exPi, stdVec3, borderUtoVNF, h01, h10]
  · rw [Submodule.span_le]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨exBorderD, ?_⟩
    funext k
    fin_cases k <;>
      simp [exPi, exBorderD, exBorderMat, borderUtoVNF, stdVec3]

lemma exPi_surjective : Function.Surjective exPi := by
  intro y
  -- Build a matrix in `K_nf` with `(0,1)` entry `y 0` and `(1,0)` entry `y 1`.
  let A : Mat6 F2 :=
    fun i j =>
      (if i = 0 ∧ j = 1 then y 0 else 0) +
      (if i = 1 ∧ j = 0 then y 1 else 0)
  have hA : A ∈ KNf F2 := by
    rw [mem_KNf]
    simp [A, Fin.sum_univ_six]
  let M : VNF F2 := KNftoVNF F2 ⟨A, hA⟩ + y 2 • borderUtoVNF F2 exBorderD
  refine ⟨M, ?_⟩
  funext k
  fin_cases k <;>
    simp [exPi, M, A, exBorderD, exBorderMat, borderUtoVNF, KNftoVNF, emb6to7]


/-! ## Properties of `q` and the border image dimension -/

lemma borderImageDim_exPi : borderImageDim exPi = 1 := by
  unfold borderImageDim
  rw [exPi_border_range]
  apply finrank_span_singleton
  intro h
  have h2 := congrFun h 2
  simp [stdVec3] at h2

lemma exQ_ker : LinearMap.ker exQ = LinearMap.range (exPi.comp (borderUtoVNF F2)) := by
  rw [exPi_border_range]
  ext x
  constructor
  · intro hx
    have hqx : exQ x = 0 := LinearMap.mem_ker.mp hx
    have h0 : x 0 = 0 := by
      have h := congrFun hqx 0
      simpa [exQ] using h
    have h1 : x 1 = 0 := by
      have h := congrFun hqx 1
      simpa [exQ] using h
    refine Submodule.mem_span_singleton.mpr ⟨x 2, ?_⟩
    funext k
    fin_cases k <;> simp [stdVec3, h0, h1]
  · intro hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    apply LinearMap.mem_ker.mpr
    funext k
    fin_cases k <;> simp [exQ, stdVec3]

/-! ## Matrices with two entries -/

lemma twoOne_col_q {p r q s : Fin 6} (hqs : q ≠ s) :
    (twoOne p r q s).col q = stdVec6C p := by
  funext i
  simp [Matrix.col, twoOne, stdVec6C, hqs]

lemma twoOne_col_s {p r q s : Fin 6} (hqs : q ≠ s) :
    (twoOne p r q s).col s = stdVec6C r := by
  funext i
  simp [Matrix.col, twoOne, stdVec6C, hqs.symm]

lemma twoOne_col_other {p r q s : Fin 6} {j : Fin 6} (hjq : j ≠ q) (hjs : j ≠ s) :
    (twoOne p r q s).col j = 0 := by
  funext i
  simp [Matrix.col, twoOne, hjq, hjs]

lemma twoOne_row_p {p r q s : Fin 6} (hpr : p ≠ r) :
    (twoOne p r q s).row p = stdVec6C q := by
  funext j
  simp [Matrix.row, twoOne, stdVec6C, hpr]

lemma twoOne_row_r {p r q s : Fin 6} (hpr : p ≠ r) :
    (twoOne p r q s).row r = stdVec6C s := by
  funext j
  simp [Matrix.row, twoOne, stdVec6C, hpr.symm]

lemma finrank_span_singleton_le_one_fin6 (x : Fin 6 → F2) :
    Module.finrank F2 (Submodule.span F2 ({x} : Set (Fin 6 → F2))) ≤ 1 := by
  have hrange : LinearMap.range (LinearMap.toSpanSingleton F2 (Fin 6 → F2) x) =
      Submodule.span F2 ({x} : Set (Fin 6 → F2)) := by
    ext y
    simp [LinearMap.mem_range, Submodule.mem_span_singleton]
  rw [← hrange]
  calc Module.finrank F2
        ↥(LinearMap.range (LinearMap.toSpanSingleton F2 (Fin 6 → F2) x))
      ≤ Module.finrank F2 F2 := LinearMap.finrank_range_le _
    _ = 1 := by simp only [Module.finrank_self]

lemma rank_twoOne_le_two (p r q s : Fin 6) :
    (twoOne p r q s).rank ≤ 2 := by
  rw [← Matrix.finrank_span_range_col]
  have hspan : Submodule.span F2 (Set.range (twoOne p r q s).col) ≤
      Submodule.span F2 ({stdVec6C p} : Set (Fin 6 → F2)) ⊔
        Submodule.span F2 ({stdVec6C r} : Set (Fin 6 → F2)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hjq : j = q
    · by_cases hqs : q = s
      · have hcol : (twoOne p r q s).col j = stdVec6C p + stdVec6C r := by
          funext i
          simp [Matrix.col, twoOne, stdVec6C, hjq, hqs]
        rw [hcol]
        exact Submodule.add_mem_sup
          (Submodule.subset_span (by simp))
          (Submodule.subset_span (by simp))
      · have hcol := twoOne_col_q (p := p) (r := r) (q := q) (s := s) hqs
        rw [hjq]
        rw [hcol]
        exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
    · by_cases hjs : j = s
      · by_cases hqs : q = s
        · exact absurd (hjs.trans hqs.symm) hjq
        · have hcol := twoOne_col_s (p := p) (r := r) (q := q) (s := s) hqs
          rw [hjs]
          rw [hcol]
          exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
      · rw [twoOne_col_other hjq hjs]
        exact Submodule.zero_mem _
  have hfin := Submodule.finrank_mono hspan
  have hsup := Submodule.finrank_add_le_finrank_add_finrank
    (Submodule.span F2 ({stdVec6C p} : Set (Fin 6 → F2)))
    (Submodule.span F2 ({stdVec6C r} : Set (Fin 6 → F2)))
  have h1 := finrank_span_singleton_le_one_fin6 (stdVec6C p)
  have h2 := finrank_span_singleton_le_one_fin6 (stdVec6C r)
  linarith

lemma rank_twoOne {p r q s : Fin 6} (hpr : p ≠ r) (hqs : q ≠ s) :
    (twoOne p r q s).rank = 2 := by
  apply le_antisymm (rank_twoOne_le_two p r q s)
  let e : Fin 2 → Fin 6 := ![p, r]
  let f : Fin 2 → Fin 6 := ![q, s]
  have hsub : (twoOne p r q s).submatrix e f = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twoOne, e, f, hpr, hqs, hpr.symm, hqs.symm]
  have h1 : ((twoOne p r q s).submatrix e f).rank = 2 := by
    rw [hsub, Matrix.rank_one]
    exact Fintype.card_fin 2
  have hle := Matrix.rank_submatrix_le_of_finite_width (twoOne p r q s) e f
  linarith

/-! ## Slice membership helpers -/

lemma exSlice_eq (A : KNf F2) (hA : A.1 0 1 = 1) (hA10 : A.1 1 0 = 0) :
    exQ (exPi (KNftoVNF F2 A)) = exQ exB := by
  funext k
  fin_cases k <;>
    simp [exQ, exPi, exB, KNftoVNF, emb6to7, hA, hA10]

lemma annihilate_stdVec6C_of_mem_MSet {lb lc : Module.Dual F2 (Fin 6 → F2)}
    {r s : Fin 6} (h0r : (0 : Fin 6) ≠ r) (h1s : (1 : Fin 6) ≠ s)
    (A : KNf F2) (hAeq : A.1 = twoOne 0 r 1 s) (hmem : A ∈ MSet lb lc) :
    lb (stdVec6C 0) = 0 ∧ lb (stdVec6C r) = 0 ∧
      lc (stdVec6C 1) = 0 ∧ lc (stdVec6C s) = 0 := by
  rcases (mem_MSet.mp hmem) with ⟨hcol, hrow⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hcol 1
    rw [hAeq] at h
    rw [twoOne_col_q (p := 0) (r := r) (q := 1) (s := s) h1s] at h
    exact h
  · have h := hcol s
    rw [hAeq] at h
    rw [twoOne_col_s (p := 0) (r := r) (q := 1) (s := s) h1s] at h
    exact h
  · have h := hrow 0
    rw [hAeq] at h
    rw [twoOne_row_p (p := 0) (r := r) (q := 1) (s := s) h0r] at h
    exact h
  · have h := hrow r
    rw [hAeq] at h
    rw [twoOne_row_r (p := 0) (r := r) (q := 1) (s := s) h0r] at h
    exact h

lemma dual_eq_zero_of_forall_stdVec6C {f : Module.Dual F2 (Fin 6 → F2)}
    (h : ∀ i : Fin 6, f (stdVec6C i) = 0) : f = 0 := by
  refine LinearMap.ext fun x => ?_
  have hx : x = ∑ i : Fin 6, x i • stdVec6C i := by
    funext j
    simp [stdVec6C, Finset.sum_apply, Pi.smul_apply]
  rw [hx, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_smul, h i, smul_zero]

/-! ## The counterexample -/

/-- The six rank-two matrices in the slice with `(0,1)` entry `1` and `(1,0)`
entry `0`: their second entries cover all rows `1..5` and all columns other
than `1`. -/
theorem not_S1RankTwoAvoid : ¬ S1RankTwoAvoid := by
  intro h
  obtain ⟨lb, lc, hne, hmem⟩ :=
    h exPi exB exQ exPi_surjective exB_ne_zero borderImageDim_exPi
      exQ_surjective exQ_exB_ne_zero
  have h01 : (0 : Fin 6) ≠ 1 := by
    intro heq; exact absurd (congrArg Fin.val heq) (by simp)
  have h02 : (0 : Fin 6) ≠ 2 := by
    intro heq; exact absurd (congrArg Fin.val heq) (by simp)
  have h03 : (0 : Fin 6) ≠ 3 := by
    intro heq; exact absurd (congrArg Fin.val heq) (by simp)
  have h04 : (0 : Fin 6) ≠ 4 := by
    intro heq; exact absurd (congrArg Fin.val heq) (by simp)
  have h05 : (0 : Fin 6) ≠ 5 := by
    intro heq; exact absurd (congrArg Fin.val heq) (by simp)
  have h10 : (1 : Fin 6) ≠ 0 := by
    intro heq; exact absurd (congrArg Fin.val heq) (by simp)
  have h12 : (1 : Fin 6) ≠ 2 := by
    intro heq; exact absurd (congrArg Fin.val heq) (by simp)
  have h13 : (1 : Fin 6) ≠ 3 := by
    intro heq; exact absurd (congrArg Fin.val heq) (by simp)
  have h14 : (1 : Fin 6) ≠ 4 := by
    intro heq; exact absurd (congrArg Fin.val heq) (by simp)
  have h15 : (1 : Fin 6) ≠ 5 := by
    intro heq; exact absurd (congrArg Fin.val heq) (by simp)
  let M1 : KNf F2 := ⟨twoOne 0 1 1 2, by rw [mem_KNf]; simp [twoOne, Fin.sum_univ_six]⟩
  let M2 : KNf F2 := ⟨twoOne 0 2 1 0, by rw [mem_KNf]; simp [twoOne, Fin.sum_univ_six]⟩
  let M3 : KNf F2 := ⟨twoOne 0 2 1 5, by rw [mem_KNf]; simp [twoOne, Fin.sum_univ_six]⟩
  let M4 : KNf F2 := ⟨twoOne 0 3 1 0, by rw [mem_KNf]; simp [twoOne, Fin.sum_univ_six]⟩
  let M5 : KNf F2 := ⟨twoOne 0 4 1 3, by rw [mem_KNf]; simp [twoOne, Fin.sum_univ_six]⟩
  let M6 : KNf F2 := ⟨twoOne 0 5 1 4, by rw [mem_KNf]; simp [twoOne, Fin.sum_univ_six]⟩
  have hM1 : M1 ∈ MSet lb lc :=
    hmem M1 (exSlice_eq M1 (by simp [M1, twoOne]) (by simp [M1, twoOne]))
      (rank_twoOne h01 h12)
  have hM2 : M2 ∈ MSet lb lc :=
    hmem M2 (exSlice_eq M2 (by simp [M2, twoOne]) (by simp [M2, twoOne]))
      (rank_twoOne h02 h10)
  have hM3 : M3 ∈ MSet lb lc :=
    hmem M3 (exSlice_eq M3 (by simp [M3, twoOne]) (by simp [M3, twoOne]))
      (rank_twoOne h02 h15)
  have hM4 : M4 ∈ MSet lb lc :=
    hmem M4 (exSlice_eq M4 (by simp [M4, twoOne]) (by simp [M4, twoOne]))
      (rank_twoOne h03 h10)
  have hM5 : M5 ∈ MSet lb lc :=
    hmem M5 (exSlice_eq M5 (by simp [M5, twoOne]) (by simp [M5, twoOne]))
      (rank_twoOne h04 h13)
  have hM6 : M6 ∈ MSet lb lc :=
    hmem M6 (exSlice_eq M6 (by simp [M6, twoOne]) (by simp [M6, twoOne]))
      (rank_twoOne h05 h14)
  obtain ⟨hlb0, hlb1, -, hlc2⟩ :=
    annihilate_stdVec6C_of_mem_MSet h01 h12 M1 rfl hM1
  obtain ⟨-, hlb2, -, hlc0⟩ :=
    annihilate_stdVec6C_of_mem_MSet h02 h10 M2 rfl hM2
  obtain ⟨-, -, hlc1, hlc5⟩ :=
    annihilate_stdVec6C_of_mem_MSet h02 h15 M3 rfl hM3
  obtain ⟨-, hlb3, -, -⟩ :=
    annihilate_stdVec6C_of_mem_MSet h03 h10 M4 rfl hM4
  obtain ⟨-, hlb4, -, hlc3⟩ :=
    annihilate_stdVec6C_of_mem_MSet h04 h13 M5 rfl hM5
  obtain ⟨-, hlb5, -, hlc4⟩ :=
    annihilate_stdVec6C_of_mem_MSet h05 h14 M6 rfl hM6
  have hlb_all : ∀ i : Fin 6, lb (stdVec6C i) = 0 := by
    intro i
    fin_cases i
    · exact hlb0
    · exact hlb1
    · exact hlb2
    · exact hlb3
    · exact hlb4
    · exact hlb5
  have hlc_all : ∀ i : Fin 6, lc (stdVec6C i) = 0 := by
    intro i
    fin_cases i
    · exact hlc0
    · exact hlc1
    · exact hlc2
    · exact hlc3
    · exact hlc4
    · exact hlc5
  have hlb0eq : lb = 0 := dual_eq_zero_of_forall_stdVec6C hlb_all
  have hlc0eq : lc = 0 := dual_eq_zero_of_forall_stdVec6C hlc_all
  rcases hne with hne | hne
  · exact hne hlb0eq
  · exact hne hlc0eq

/-- The counterexample slice also fails `FiberAvoids exPi exB`, showing that
the missing fibre-avoidance hypothesis is what rules it out. -/
theorem not_FiberAvoids_exPi_exB : ¬ FiberAvoids exPi exB := by
  intro hfib
  have h01 : (0 : Fin 6) ≠ 1 := by
    intro heq; exact absurd (congrArg Fin.val heq) (by simp)
  have h12 : (1 : Fin 6) ≠ 2 := by
    intro heq; exact absurd (congrArg Fin.val heq) (by simp)
  let M1 : KNf F2 := ⟨twoOne 0 1 1 2, by rw [mem_KNf]; simp [twoOne, Fin.sum_univ_six]⟩
  have hslice : exPi (KNftoVNF F2 M1) = exB := by
    funext k
    fin_cases k <;> simp [exPi, exB, KNftoVNF, emb6to7, M1, twoOne]
  have hfibM := hfib (KNftoVNF F2 M1) hslice
  have hfibM' : 3 ≤ (emb6to7 M1.1).rank := by
    simpa [KNftoVNF] using hfibM
  have hrank : (emb6to7 M1.1).rank ≤ 2 := by
    have h1 := rank_emb6to7_le M1.1
    have h2 : M1.1.rank = 2 := rank_twoOne h01 h12
    linarith
  linarith

end

end N11
end ZpdAffineRank
