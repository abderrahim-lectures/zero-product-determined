import Research.Zpd.MultilinearNullstellensatz
import Research.Zpd.MultilinearNullstellensatzAllD
import Research.Zpd.MultilinearNullstellensatzM2Deg4

open Research.Zpd

/-!
# Paper wrapper: `zpd-nullstellensatz-m2.tex`

Paper-facing declarations for "The Degree-Three Multilinear Nullstellensatz
for Matrix Algebras and the Sharp Bound `N(2)=4`".  The core degree-three
theorem and consequences are in `MultilinearNullstellensatz` / `...AllD`,
the degree-two/four and `N(2)=4` results in `...M2Deg4`.
-/

open scoped BigOperators
open Matrix

namespace Zpd
namespace PaperM2

/-- Coefficient vector of a degree-three polynomial in the order of (2.1). -/
noncomputable def coeff3 (F : Type*) [Field F] : P3 F →ₗ[F] (Fin 6 → F) where
  toFun := fun f i => f (w i)
  map_add' := by intro f g; funext i; rfl
  map_smul' := by intro c f; funext i; rfl

lemma coeff3_apply {F : Type*} [Field F] (f : P3 F) (i : Fin 6) :
    coeff3 F f i = f (w i) := rfl

/-- The exceptional plane `L = span{u,v}` of Lemma `lem:plane`. -/
def uL (F : Type*) [Field F] : Fin 6 → F := ![0, -1, 1, -1, 1, 0]
def vL (F : Type*) [Field F] : Fin 6 → F := ![1, -1, 0, -1, 0, 1]

def Lsub (F : Type*) [Field F] : Submodule F (Fin 6 → F) :=
  Submodule.span F ({uL F, vL F} : Set (Fin 6 → F))

/-- The kernels `K₁,K₂,K₃` of (3.5). -/
def K1 (F : Type*) [Field F] : Submodule F (Fin 6 → F) :=
  Submodule.span F {x : Fin 6 → F | ∃ a f' : F,
    x = ![a, -a, 0, -f', 0, f']}

def K2 (F : Type*) [Field F] : Submodule F (Fin 6 → F) :=
  Submodule.span F {x : Fin 6 → F | ∃ b c : F,
    x = ![0, b, c, -c, -b, 0]}

def K3 (F : Type*) [Field F] : Submodule F (Fin 6 → F) :=
  Submodule.span F {x : Fin 6 → F | ∃ a e : F,
    x = ![a, 0, -a, 0, e, -e]}

/-- Lemma `lem:proportionality`, paper-facing wrapper to `two_var_prop`. -/
theorem paper_lem_proportionality {F : Type*} [Field F] {x y x' y' : F}
    (H : ∀ u v : F, x * u + y * v = 0 → x' * u + y' * v = 0) :
    ∃ c : F, x' = c * x ∧ y' = c * y :=
  two_var_prop H

/-- Lemma `lem:pi23`: support inclusion at degree three. -/
theorem paper_lem_pi23 {F : Type*} [Field F] (f g : P3 F)
    (hZ : ZP3 f ⊆ ZP3 g) {σ : Equiv.Perm (Fin 3)} (hf : f σ = 0) : g σ = 0 :=
  support_inclusion f g (fun x hx => hZ hx) hf

/-- Corollary `cor:pi23`: `PI_{2,3} = 0`. -/
theorem paper_cor_pi23 (F : Type*) [Field F] : PI23 F = ⊥ := PI23_eq_bot F

/-- Example `ex:pi2`, first evaluation.  The paper's `(E₁₁,E₁₂)` is
`tr2 (E 0 0) (E 0 1)` in the zero-based `Fin 2` indexing used here. -/
theorem paper_ex_pi2_eval_E11_E12 {F : Type*} [Field F] (f : M2Deg4.P2 F) :
    M2Deg4.evalP2 f (M2Deg4.tr2 (E 0 0) (E 0 1)) =
      f 0 • (E 0 1 : M2 F) :=
  M2Deg4.evalP2_E00_E01 f

/-- Example `ex:pi2`, second evaluation.  The paper's `(E₁₂,E₁₁)` is
`tr2 (E 0 1) (E 0 0)` in the zero-based `Fin 2` indexing used here. -/
theorem paper_ex_pi2_eval_E12_E11 {F : Type*} [Field F] (f : M2Deg4.P2 F) :
    M2Deg4.evalP2 f (M2Deg4.tr2 (E 0 1) (E 0 0)) =
      f 1 • (E 0 1 : M2 F) :=
  M2Deg4.evalP2_E01_E00 f

/-- Example `ex:pi2`: a polynomial identity has both coefficients zero.
Here `f 0` is the coefficient `α` of `x₁x₂`, and `f 1` is `β`. -/
theorem paper_ex_pi2_coefficients_eq_zero {F : Type*} [Field F]
    (f : M2Deg4.P2 F) (hf : f ∈ M2Deg4.PI22 F) : f 0 = 0 ∧ f 1 = 0 := by
  have h0 := hf (M2Deg4.tr2 (E 0 0) (E 0 1))
  rw [M2Deg4.evalP2_E00_E01] at h0
  have h1 := hf (M2Deg4.tr2 (E 0 1) (E 0 0))
  rw [M2Deg4.evalP2_E01_E00] at h1
  exact ⟨smul_E_eq_zero h0, smul_E_eq_zero h1⟩

/-- Example `ex:pi2`: `PI_{2,2} = 0`. -/
theorem paper_ex_pi2 (F : Type*) [Field F] : M2Deg4.PI22 F = ⊥ :=
  M2Deg4.PI22_eq_bot F

/-- Theorem `thm:m3`: the degree-three Nullstellensatz on `M_2(F)`. -/
theorem paper_thm_m3 {F : Type*} [Field F] (f g : P3 F)
    (hZ : ZP3 f ⊆ ZP3 g) : ∃ lam : F, g = lam • f :=
  P3_nullstellensatz_ZP3 f g hZ

/-- Proposition `prop:constraints`: an independent pair satisfying zero-set
containment must lie in the exceptional plane `L`.  (Following the paper's
statement, `K₁,K₂,K₃,L` are the spaces of (3.5)--(3.6).  The proof here uses
the already established Theorem `thm:m3`; hence the hypothesis is vacuous.) -/
theorem paper_prop_constraints {F : Type*} [Field F] (f g : P3 F)
    (hZ : ZP3 f ⊆ ZP3 g)
    (hind : ∀ c d : F, c • coeff3 F f + d • coeff3 F g = 0 → c = 0 ∧ d = 0) :
    coeff3 F f ∈ Lsub F ∧ coeff3 F g ∈ Lsub F := by
  obtain ⟨lam, hg⟩ := P3_nullstellensatz_ZP3 f g hZ
  have hβ : coeff3 F g = lam • coeff3 F f := by
    rw [hg, map_smul]
  have hcomb : lam • coeff3 F f + (-1 : F) • coeff3 F g = 0 := by
    rw [hβ, smul_smul, ← add_smul]
    have hzero : lam + (-1 : F) * lam = 0 := by ring
    rw [hzero, zero_smul]
  have h := hind lam (-1) hcomb
  exact absurd h.2 (by norm_num)

/-- Lemma `lem:degree-two` (wrapper around the `M_2` degree-two theorem). -/
theorem paper_lem_degree_two {F : Type*} [Field F] (f g : M2Deg4.P2 F)
    (hZ : M2Deg4.ZP2 f ⊆ M2Deg4.ZP2 g) :
    ∃ lam : F, g = lam • f :=
  M2Deg4.P2_nullstellensatz_ZP2 f g hZ

/-- Lemma `lem:pi24` (wrapper). -/
theorem paper_lem_pi24 (F : Type*) [Field F] :
    M2Deg4.PI24 F = Submodule.span F {M2Deg4.s4 F} :=
  M2Deg4.PI24_eq_span_s4 F

/-- Theorem `thm:sharp`: `N(2)=4`. -/
theorem paper_thm_sharp (F : Type*) [Field F] : M2Deg4.Threshold2_4 F :=
  M2Deg4.N2_eq_four F

/-- Swapping the two pairs of variables. -/
def swapPairs {F : Type*} [Field F] (x : Fin 4 → M2 F) : Fin 4 → M2 F :=
  fun i => match i with
    | 0 => x 2 | 1 => x 3 | 2 => x 0 | 3 => x 1

lemma f4_swapPairs {F : Type*} [Field F] (x : Fin 4 → M2 F) :
    f4 (swapPairs x) = g4 x := by
  unfold f4 g4 swapPairs
  rfl

lemma g4_swapPairs {F : Type*} [Field F] (x : Fin 4 → M2 F) :
    g4 (swapPairs x) = f4 x := by
  unfold f4 g4 swapPairs
  rfl

lemma ZP4_f4poly_subset_ZP4_g4poly (F : Type*) [Field F] :
    M2Deg4.ZP4 (M2Deg4.f4poly F) ⊆ M2Deg4.ZP4 (M2Deg4.g4poly F) :=
  M2Deg4.f4poly_zero_set_subset_g4poly F

lemma ZP4_g4poly_subset_ZP4_f4poly (F : Type*) [Field F] :
    M2Deg4.ZP4 (M2Deg4.g4poly F) ⊆ M2Deg4.ZP4 (M2Deg4.f4poly F) := by
  intro x hx
  have hgx : g4 x = 0 := by
    rw [← M2Deg4.evalP4_g4poly]
    exact hx
  have hf_y : M2Deg4.evalP4 (M2Deg4.f4poly F) (swapPairs x) = 0 := by
    rw [M2Deg4.evalP4_f4poly, f4_swapPairs]
    exact hgx
  have hg_y_mem : swapPairs x ∈ M2Deg4.ZP4 (M2Deg4.g4poly F) :=
    M2Deg4.f4poly_zero_set_subset_g4poly F hf_y
  have hg_y : M2Deg4.evalP4 (M2Deg4.g4poly F) (swapPairs x) = 0 := hg_y_mem
  rw [M2Deg4.evalP4_g4poly] at hg_y
  rw [g4_swapPairs] at hg_y
  change M2Deg4.evalP4 (M2Deg4.f4poly F) x = 0
  rw [M2Deg4.evalP4_f4poly]
  exact hg_y

/-- Proposition `prop:pair`: equal zero sets and non-membership modulo
identities. -/
theorem paper_prop_pair (F : Type*) [Field F] :
    M2Deg4.ZP4 (M2Deg4.f4poly F) = M2Deg4.ZP4 (M2Deg4.g4poly F) ∧
      ∀ (lam : F) (h : M2Deg4.P4 F), h ∈ M2Deg4.PI24 F →
        M2Deg4.g4poly F ≠ lam • M2Deg4.f4poly F + h := by
  refine ⟨Set.Subset.antisymm (ZP4_f4poly_subset_ZP4_g4poly F)
    (ZP4_g4poly_subset_ZP4_f4poly F), ?_⟩
  exact M2Deg4.prop45_not_mem F

/-! ## General multilinear polynomials and block embedding -/

/-- Multilinear polynomials in `m` variables `F[S_m]`. -/
abbrev Pm (F : Type*) [Field F] (m : ℕ) := Equiv.Perm (Fin m) → F

/-- Noncommutative product of a tuple on `Fin m`, from the right. -/
def wordProd {α : Type*} [Monoid α] : (m : ℕ) → (Fin m → α) → α
  | 0, _ => 1
  | m + 1, x => x 0 * wordProd m (fun i => x i.succ)

@[simp] lemma wordProd_zero {α : Type*} [Monoid α] (x : Fin 0 → α) :
    wordProd 0 x = 1 := rfl

@[simp] lemma wordProd_succ {α : Type*} [Monoid α] (m : ℕ) (x : Fin (m + 1) → α) :
    wordProd (m + 1) x = x 0 * wordProd m (fun i => x i.succ) := rfl

/-- The word monomial of a permutation. -/
def wordEvalPm (F : Type*) [Field F] (m d : ℕ) (σ : Equiv.Perm (Fin m))
    (x : Fin m → Matrix (Fin d) (Fin d) F) : Matrix (Fin d) (Fin d) F :=
  wordProd m (fun i => x (σ i))

/-- Evaluation of a multilinear polynomial on `M_d(F)^m`. -/
def evalPm (F : Type*) [Field F] (m d : ℕ) (f : Pm F m)
    (x : Fin m → Matrix (Fin d) (Fin d) F) : Matrix (Fin d) (Fin d) F :=
  ∑ σ : Equiv.Perm (Fin m), f σ • wordEvalPm F m d σ x

def ZPm (F : Type*) [Field F] (m d : ℕ) (f : Pm F m) :
    Set (Fin m → Matrix (Fin d) (Fin d) F) :=
  {x | evalPm F m d f x = 0}

def PIm (F : Type*) [Field F] (m d : ℕ) : Submodule F (Pm F m) where
  carrier := {f | ∀ x, evalPm F m d f x = 0}
  add_mem' := by
    intro f g hf hg x
    simp only [evalPm, Pi.add_apply, add_smul, Finset.sum_add_distrib] at hf hg ⊢
    rw [hf x, hg x, add_zero]
  zero_mem' := by
    intro x
    simp [evalPm]
  smul_mem' := by
    intro c f hf x
    have hx := hf x
    unfold evalPm at hx ⊢
    calc
      (∑ σ : Equiv.Perm (Fin m), (c • f) σ • wordEvalPm F m d σ x)
          = ∑ σ : Equiv.Perm (Fin m), c • (f σ • wordEvalPm F m d σ x) := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
      _ = c • ∑ σ : Equiv.Perm (Fin m), f σ • wordEvalPm F m d σ x := by
            rw [Finset.smul_sum]
      _ = 0 := by rw [hx, smul_zero]

/-- Corrected statement of `thm:source` (the paper's displayed `f = λg`
has the known direction typo; Remark `rem:direction` states `g = λf`).
This is a statement declaration only; the general cited theorem is not
formalized in Lean. -/
noncomputable def paper_thm_source_statement (F : Type*) [Field F] (d m : ℕ) : Prop :=
  2 ≤ d → m < 2 * d - 3 → ∀ f g : Pm F m,
    ZPm F m d f ⊆ ZPm F m d g → ∃ lam : F, g = lam • f

lemma blockEmbed_wordProd (F : Type*) [Field F] {d : ℕ} (hd : 2 ≤ d) :
    ∀ (m : ℕ), 1 ≤ m → ∀ x : Fin m → M2 F,
      blockEmbed F d (wordProd m x) =
        wordProd m (fun i => blockEmbed F d (x i)) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ x
      simp [wordProd]
    | succ m =>
      intro _ x
      change blockEmbed F d (x 0 * wordProd (m + 1) (fun i => x i.succ)) =
        blockEmbed F d (x 0) * wordProd (m + 1) (fun i => blockEmbed F d (x i.succ))
      rw [blockEmbed_mul F d hd]
      congr 1
      exact ih (by omega) (fun i => x i.succ)

lemma evalPm_blockEmbed (F : Type*) [Field F] {d : ℕ} (hd : 2 ≤ d)
    {m : ℕ} (hm : 1 ≤ m) (f : Pm F m) (b : Fin m → M2 F) :
    evalPm F m d f (fun i => blockEmbed F d (b i)) =
      blockEmbed F d (evalPm F m 2 f b) := by
  unfold evalPm
  rw [blockEmbed_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [blockEmbed_smul]
  congr 1
  exact (blockEmbed_wordProd F hd m hm (fun i => b (σ i))).symm

/-- Corollary `cor:embedding-zero`: zero-set containment descends from `M_d`
to `M_2`. -/
theorem paper_cor_embedding_zero {F : Type*} [Field F] {d m : ℕ} (hd : 2 ≤ d)
    (hm : 1 ≤ m) (f g : Pm F m)
    (h : ZPm F m d f ⊆ ZPm F m d g) :
    ZPm F m 2 f ⊆ ZPm F m 2 g := by
  intro b hb
  have hfb : evalPm F m 2 f b = 0 := hb
  have h1 : evalPm F m d f (fun i => blockEmbed F d (b i)) = 0 := by
    rw [evalPm_blockEmbed F hd hm f b, hfb, blockEmbed_zero]
  have h2 : evalPm F m d g (fun i => blockEmbed F d (b i)) = 0 :=
    h h1
  have h3 : blockEmbed F d (evalPm F m 2 g b) = 0 := by
    rw [← evalPm_blockEmbed F hd hm g b]
    exact h2
  have h4 : evalPm F m 2 g b = 0 := by
    apply blockEmbed_injective F d hd
    rw [h3, blockEmbed_zero]
  exact h4

/-- Lemma `lem:embedding`: the block embedding is injective, `F`-linear,
multiplicative, non-unital for `d ≥ 3`, and compatible with all multilinear
evaluations. -/
theorem paper_lem_embedding (F : Type*) [Field F] {d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (blockEmbed F d) ∧
      (∀ A B : M2 F, blockEmbed F d (A * B) =
        blockEmbed F d A * blockEmbed F d B) ∧
      (3 ≤ d → blockEmbed F d (1 : M2 F) ≠ 1) := by
  exact ⟨blockEmbed_injective F d hd, fun A B => blockEmbed_mul F d hd A B,
    fun hd3 => blockEmbed_one_ne_one F d hd3⟩

/-- Theorem `thm:all-d-m3`: degree-three Nullstellensatz on `M_d(F)` for all
`d ≥ 2`. -/
theorem paper_thm_all_d_m3 (F : Type*) [Field F] {d : ℕ} (hd : 2 ≤ d)
    (f g : P3 F) (hZ : ZP3d d f ⊆ ZP3d d g) :
    ∃ lam : F, g = lam • f :=
  P3d_nullstellensatz_ZP3d F hd f g hZ

/-- Corollary `cor:all-d-pi`: `PI_{d,3} = 0`. -/
theorem paper_cor_all_d_pi (F : Type*) [Field F] {d : ℕ} (hd : 2 ≤ d) :
    PI3d F d = ⊥ :=
  PI3d_eq_bot F hd

/-- Lemma `lem:pi34-zero`: `PI_{3,4} = 0`. -/
theorem paper_lem_pi34_zero (F : Type*) [Field F] : PI4d F 3 = ⊥ :=
  PI4d_three_eq_bot F

/-- Proposition `prop:no-lift`: the degree-four `M_2` pair does not lift to
`M_3`. -/
theorem paper_prop_no_lift (F : Type*) [Field F] :
    ¬ ({x : Fin 4 → M3 F | f4M3 x = 0} ⊆
        {x : Fin 4 → M3 F | g4M3 x = 0}) :=
  zeroSet_not_subset_M3 F

def perm2id : Equiv.Perm (Fin 2) := 1
def perm2swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

lemma perm2_cases (σ : Equiv.Perm (Fin 2)) : σ = perm2id ∨ σ = perm2swap := by
  have h : ∀ τ : Equiv.Perm (Fin 2), τ = perm2id ∨ τ = perm2swap := by decide
  exact h σ

def perm2fun : Fin 2 → Equiv.Perm (Fin 2)
  | 0 => perm2id | 1 => perm2swap

lemma perm2id_ne_swap : perm2id ≠ perm2swap := by
  intro h
  have := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
  simp [perm2id, perm2swap] at this

lemma perm2fun_bijective : Function.Bijective perm2fun := by
  constructor
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp [perm2fun] at h
    · rfl
    · exact absurd h perm2id_ne_swap
    · exact absurd h.symm perm2id_ne_swap
    · rfl
  · intro σ
    rcases perm2_cases σ with h | h
    · exact ⟨0, by simp [perm2fun, h]⟩
    · exact ⟨1, by simp [perm2fun, h]⟩

noncomputable def perm2Equiv : Fin 2 ≃ Equiv.Perm (Fin 2) :=
  Equiv.ofBijective perm2fun perm2fun_bijective

lemma perm2Equiv_zero : perm2Equiv 0 = perm2id := rfl
lemma perm2Equiv_one : perm2Equiv 1 = perm2swap := rfl

@[simp] lemma perm2id_zero : perm2id 0 = 0 := rfl
@[simp] lemma perm2id_one : perm2id 1 = 1 := rfl
@[simp] lemma perm2swap_zero : perm2swap 0 = 1 := by decide
@[simp] lemma perm2swap_one : perm2swap 1 = 0 := by decide

lemma wordProd_two {α : Type*} [Monoid α] (x : Fin 2 → α) :
    wordProd 2 x = x 0 * x 1 := by
  simp [wordProd]

lemma wordProd_three {α : Type*} [Monoid α] (x : Fin 3 → α) :
    wordProd 3 x = x 0 * x 1 * x 2 := by
  simp [wordProd, mul_assoc]


section N4

variable {F : Type*} [Field F]

def toP2 (f : Pm F 2) : M2Deg4.P2 F :=
  fun i => match i with
    | 0 => f perm2id
    | 1 => f perm2swap

@[simp] lemma toP2_zero (f : Pm F 2) : toP2 f 0 = f perm2id := rfl
@[simp] lemma toP2_one (f : Pm F 2) : toP2 f 1 = f perm2swap := rfl

lemma evalPm2_eq_evalP2 (f : Pm F 2) (x : Fin 2 → M2 F) :
    evalPm F 2 2 f x = M2Deg4.evalP2 (toP2 f) x := by
  unfold evalPm M2Deg4.evalP2
  rw [← Equiv.sum_comp perm2Equiv (fun σ : Equiv.Perm (Fin 2) =>
    f σ • wordEvalPm F 2 2 σ x)]
  rw [Fin.sum_univ_two]
  simp [perm2Equiv_zero, perm2Equiv_one, toP2, wordEvalPm, wordProd_two]

lemma toP2_injective : Function.Injective (toP2 (F := F)) := by
  intro f g h
  funext σ
  rcases perm2_cases σ with rfl | rfl
  · have := congrFun h 0
    simpa using this
  · have := congrFun h 1
    simpa using this

lemma hperm1 (σ : Equiv.Perm (Fin 1)) : σ = 1 := by
  have h : ∀ τ : Equiv.Perm (Fin 1), τ = 1 := by decide
  exact h σ

lemma evalPm1_eq (d : ℕ) (f : Pm F 1) (x : Fin 1 → Matrix (Fin d) (Fin d) F) :
    evalPm F 1 d f x = f 1 • x 0 := by
  unfold evalPm
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))]
  · simp [wordEvalPm, wordProd]
  · intro σ _ hσ
    exact absurd (hperm1 σ) hσ
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma evalPm3_eq_evalP3d (d : ℕ) (f : Pm F 3) (x : Fin 3 → Matrix (Fin d) (Fin d) F) :
    evalPm F 3 d f x = evalP3d d (f : P3 F) x := by
  unfold evalPm evalP3d
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  simp [wordEvalPm, wordProd, mul_assoc]

lemma one_smul_matrix_identity_ne_zero {d : ℕ} (hd : 1 ≤ d) (a : F)
    (h : a • (1 : Matrix (Fin d) (Fin d) F) = 0) : a = 0 := by
  have hval := congrFun (congrFun h ⟨0, hd⟩) ⟨0, hd⟩
  simpa [Matrix.smul_apply, Matrix.one_apply] using hval

def Goodd (F : Type*) [Field F] (d m : ℕ) : Prop :=
  ∀ f g : Pm F m, ZPm F m d f ⊆ ZPm F m d g →
    ∃ lam : F, ∃ h : Pm F m, h ∈ PIm F m d ∧ g = lam • f + h

def N_ge_four (F : Type*) [Field F] (d : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < 4 → Goodd F d m

lemma Goodd_one {d : ℕ} (hd : 2 ≤ d) : Goodd F d 1 := by
  intro f g hZ
  by_cases hf : f (1 : Equiv.Perm (Fin 1)) = 0
  · have hfzero : f = 0 := by
      funext σ
      rw [hperm1 σ]
      exact hf
    have hgall : ∀ x : Fin 1 → Matrix (Fin d) (Fin d) F, evalPm F 1 d g x = 0 := by
      intro x
      have hx : evalPm F 1 d f x = 0 := by
        rw [hfzero]
        simp [evalPm]
      exact hZ hx
    have hg : g (1 : Equiv.Perm (Fin 1)) = 0 := by
      have hx := hgall (fun _ : Fin 1 => (1 : Matrix (Fin d) (Fin d) F))
      rw [evalPm1_eq] at hx
      have hval := congrFun (congrFun hx ⟨0, by omega⟩) ⟨0, by omega⟩
      have hmat : (g (1 : Equiv.Perm (Fin 1)) •
          (1 : Matrix (Fin d) (Fin d) F)) ⟨0, by omega⟩ ⟨0, by omega⟩ =
          g (1 : Equiv.Perm (Fin 1)) := by
        simp [Matrix.smul_apply]
      rw [hmat] at hval
      exact hval
    have hgzero : g = 0 := by
      funext σ
      rw [hperm1 σ]
      exact hg
    refine ⟨0, 0, ?_, ?_⟩
    · intro x
      simp [evalPm]
    · rw [hfzero, hgzero]; simp
  · refine ⟨g 1 / f 1, 0, ?_, ?_⟩
    · intro x
      simp [evalPm]
    · funext σ
      rw [hperm1 σ]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_zero]
      exact (div_mul_cancel₀ (g 1) hf).symm

lemma Goodd_two {d : ℕ} (hd : 2 ≤ d) : Goodd F d 2 := by
  intro f g hZ
  have h2 := paper_cor_embedding_zero hd (by norm_num : 1 ≤ 2) f g hZ
  have hZP2 : M2Deg4.ZP2 (toP2 f) ⊆ M2Deg4.ZP2 (toP2 g) := by
    intro x hx
    have hx' : x ∈ ZPm F 2 2 f := by
      change evalPm F 2 2 f x = 0
      rw [evalPm2_eq_evalP2]
      exact hx
    have hy : x ∈ ZPm F 2 2 g := h2 hx'
    change evalPm F 2 2 g x = 0 at hy
    rw [evalPm2_eq_evalP2] at hy
    exact hy
  obtain ⟨lam, hlam⟩ := M2Deg4.P2_nullstellensatz_ZP2 (toP2 f) (toP2 g) hZP2
  have hgf : g = lam • f := by
    apply toP2_injective
    calc toP2 g = lam • toP2 f := hlam
      _ = toP2 (lam • f) := by funext i; fin_cases i <;> rfl
  refine ⟨lam, 0, ?_, ?_⟩
  · intro x
    simp [evalPm]
  · rw [hgf]; simp

lemma Goodd_three {d : ℕ} (hd : 2 ≤ d) : Goodd F d 3 := by
  intro f g hZ
  have hZ3 : ZP3d d (f : P3 F) ⊆ ZP3d d (g : P3 F) := by
    intro x hx
    have hx' : x ∈ ZPm F 3 d f := by
      change evalPm F 3 d f x = 0
      rw [evalPm3_eq_evalP3d]
      exact hx
    have hy : x ∈ ZPm F 3 d g := hZ hx'
    change evalPm F 3 d g x = 0 at hy
    rw [evalPm3_eq_evalP3d] at hy
    exact hy
  obtain ⟨lam, hlam⟩ := P3d_nullstellensatz_ZP3d F hd (f : P3 F) (g : P3 F) hZ3
  refine ⟨lam, 0, ?_, ?_⟩
  · intro x
    simp [evalPm]
  · ext σ
    have := congrFun hlam σ
    simpa using this

theorem paper_cor_all_d_n4 (F : Type*) [Field F] {d : ℕ} (hd : 2 ≤ d) :
    N_ge_four F d := by
  intro m hm hm4
  interval_cases m
  · exact Goodd_one hd
  · exact Goodd_two hd
  · exact Goodd_three hd

end N4


end PaperM2
end Zpd
