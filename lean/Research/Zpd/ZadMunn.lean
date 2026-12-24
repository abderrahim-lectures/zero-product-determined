import Research.Zpd.ZadGen
import Research.Zpd.ZadBase

open Research.Zpd

/-!
# The Munn example `M₂(F[ε]/ε²)` with product `X * Y = X E₁₁ Y`

This module formalizes `cor:munn-example` of `papers/zpd-zad-modules.tex`
over an arbitrary field `K`:

* `B = K[ε]/(ε²)`, `A = M₂(B)` with the nonunital Munn product
  `X * Y = X E₁₁ Y` (where `E₁₁` is the matrix unit at row/column `0` in
  zero-based indexing).
* `Mreg` is the regular module of `A`, written in the basis of matrix units
  `E_{0,l} ε^f`, `E_{1,l} ε^f` of the underlying vector space.
* `Mquot` is the two-dimensional module `B`, inflated along the algebra
  homomorphism `X ↦ x₀₀`.

Main results (`Zpd.ZadMunn`):
* `munn_regular_finrank_K`: `dim K(A,A) = 56`;
* `munn_regular_finrank_Z`: `dim Z(A,A) = 52`;
* `munn_regular_defect`: `δ(A,A) = 4`;
* `munn_regular_not_zad`: the regular module is not zero action determined;
* `munn_quotient_finrank_K`, `munn_quotient_finrank_Z`,
  `munn_quotient_defect`, `munn_quotient_not_zad`: the two-dimensional
  module has `(dim K, dim Z, δ) = (14, 13, 1)` and is not zero action
  determined;
* `munn_failing_module_dim_two` and `munn_example`: the corollary statement.

All dimension computations are proved over an arbitrary field using the
coordinate framework `ZadConcrete.Gen.ModTable` and explicit finite sums over
`Bool`; no field-size or characteristic hypothesis is used.
-/

open scoped TensorProduct
open LinearMap
open Zpd.ZadConcrete.Gen
open Zpd.ZadConcrete.Gen.ModTable
open Zpd.Zad

namespace Zpd
namespace ZadMunn

/-- Row index together with the ε-exponent of a matrix unit in M₂(B). -/
abbrev D := Bool × Bool

/-- Basis index of the Munn algebra M₂(B): `inl (i,e)` is E_{i,0} ε^e
(the active first column, zero-based column 0), `inr (i,e)` is E_{i,1} ε^e
(the second column). -/
abbrev Idx := D ⊕ D

/-- Output index determined by row, column and ε-exponent. -/
def outIdx (r c g : Bool) : Idx :=
  match c with
  | false => Sum.inl (r, g)
  | true => Sum.inr (r, g)

/-- Action table of the regular module of the Munn algebra `M₂(F[ε]/ε²)`
with product `X * Y = X E₁₁ Y`.

In the algebra variable `p`, `inl (i,e)` denotes `E_{i,0} ε^e` (first column)
and `inr (i,e)` denotes `E_{i,1} ε^e`.  In the module variable `q`,
`inl (l,f)` denotes the first-row matrix unit `E_{0,l} ε^f` and `inr (l,f)`
denotes the second-row unit `E_{1,l} ε^f`; this is a basis of the regular
module reindexed by the textbook matrix units.  On basis elements,
`(E_{i,0} ε^e) * (E_{0,l} ε^f) = E_{i,l} ε^{e+f}` when `e+f ≤ 1`, and all
other products are zero. -/
def actReg (K : Type*) [Field K] (p q m : Idx) : K :=
  match p, q with
  | Sum.inl (i, e), Sum.inl (l, f) =>
      if e = true ∧ f = true then 0
      else
        let out : Idx := outIdx i l (e || f)
        if m = out then 1 else 0
  | _, _ => 0

/-- The regular module table. -/
def Mreg (K : Type*) [Field K] : ModTable K Idx Idx := ⟨fun p q m => actReg K p q m⟩

/-- Coordinate formula for the regular-module action. -/
lemma actVec_reg_out {K : Type*} [Field K] (a v : Idx → K) (r c g : Bool) :
    (Mreg K).actVec a v (outIdx r c g) =
      (match g with
       | false => a (Sum.inl (r, false)) * v (Sum.inl (c, false))
       | true => a (Sum.inl (r, false)) * v (Sum.inl (c, true))
                 + a (Sum.inl (r, true)) * v (Sum.inl (c, false))) := by
  cases r <;> cases c <;> cases g <;>
    simp only [ModTable.actVec_apply, Mreg, actReg, outIdx, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_bool] <;> simp <;> ring

/-- A single active basis vector multiplied by an active module basis vector
with constant ε-part gives a single output basis vector. -/
lemma actVec_reg_single {K : Type*} [Field K] (i l f : Bool) :
    (Mreg K).actVec (Pi.single (Sum.inl (i, false)) (1 : K))
      (Pi.single (Sum.inl (l, f)) (1 : K)) = Pi.single (outIdx i l f) (1 : K) := by
  funext m
  rcases m with ⟨r, g⟩ | ⟨r, g⟩
  · change (Mreg K).actVec _ _ (outIdx r false g) = _
    rw [actVec_reg_out]
    simp only [Pi.single_apply]
    cases g <;> cases l <;> cases f <;> simp [outIdx]
  · change (Mreg K).actVec _ _ (outIdx r true g) = _
    rw [actVec_reg_out]
    simp only [Pi.single_apply]
    cases g <;> cases l <;> cases f <;> simp [outIdx]

/-- Every basis vector of the module coordinate space is in the range of the
multiplication map `μ` of the regular module. -/
lemma single_mem_range_muCoord_reg {K : Type*} [Field K] (m : Idx) :
    (Pi.single m (1 : K) : Idx → K) ∈ LinearMap.range (Mreg K).muCoord := by
  rcases m with ⟨r, g⟩ | ⟨r, g⟩
  · refine LinearMap.mem_range.mpr
      ⟨pureTensor (Pi.single (Sum.inl (r, false)) (1 : K))
        (Pi.single (Sum.inl (false, g)) (1 : K)), ?_⟩
    rw [ModTable.muCoord_pureTensor]
    simpa [outIdx] using actVec_reg_single (K := K) r false g
  · refine LinearMap.mem_range.mpr
      ⟨pureTensor (Pi.single (Sum.inl (r, false)) (1 : K))
        (Pi.single (Sum.inl (true, g)) (1 : K)), ?_⟩
    rw [ModTable.muCoord_pureTensor]
    simpa [outIdx] using actVec_reg_single (K := K) r true g

/-- The underlying vector space of the Munn algebra has dimension `8`. -/
lemma finrank_munn_algebra {K : Type*} [Field K] :
    Module.finrank K (Idx → K) = 8 := by
  rw [Module.finrank_pi]
  simp only [Idx, D, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]

/-- The multiplication map of the regular module is surjective. -/
lemma range_muCoord_reg {K : Type*} [Field K] :
    LinearMap.range (Mreg K).muCoord = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro w
  have hw : w = ∑ m : Idx, w m • (Pi.single m (1 : K) : Idx → K) := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single q]
    · simp only [↓reduceIte, mul_one]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      simp at h
  rw [hw]
  exact Submodule.sum_mem _ (fun m _ => Submodule.smul_mem _ _ (single_mem_range_muCoord_reg m))

/-- `dim K(A,A) = 56` for the regular module of the Munn algebra. -/
lemma finrank_Ksub_reg {K : Type*} [Field K] :
    Module.finrank K (Mreg K).KsubCoord = 56 := by
  have hcard : Fintype.card Idx = 8 := by
    simp [Idx, D, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  have hrange : Module.finrank K (LinearMap.range (Mreg K).muCoord) = 8 := by
    rw [range_muCoord_reg, finrank_top K (Idx → K), Module.finrank_pi]
    exact hcard
  have h := (Mreg K).finrank_KsubCoord_of_finrank_range 8 hrange
  simpa [hcard] using h

/-- Active basis indices with ε-exponent `0` (all rows `i`). -/
def A0 : Finset Idx := {Sum.inl (false, false), Sum.inl (true, false)}

/-- Active basis indices with ε-exponent `1` (all rows `i`). -/
def A1 : Finset Idx := {Sum.inl (false, true), Sum.inl (true, true)}

/-- Module basis indices with ε-exponent `0` (all columns `l`). -/
def B0 : Finset Idx := {Sum.inl (false, false), Sum.inl (true, false)}

/-- Module basis indices with ε-exponent `1` (all columns `l`). -/
def B1 : Finset Idx := {Sum.inl (false, true), Sum.inl (true, true)}

/-- The twelve pairs of regular-module basis elements with nonzero product. -/
def Treg : Finset (Idx × Idx) := (A0 ×ˢ B0) ∪ (A0 ×ˢ B1) ∪ (A1 ×ˢ B0)

/-- The complementary set of `52` pairs with zero product. -/
def Sreg : Finset (Idx × Idx) := Finset.univ \ Treg

/-- `Treg` has cardinality `12` (three compatible exponent pairs times four
row/column choices). -/
lemma card_Treg : Treg.card = 12 := by
  have hdisj1 : Disjoint (A0 ×ˢ B0) (A0 ×ˢ B1) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_product] at hx1 hx2
    rcases hx1 with ⟨_, h1⟩
    rcases hx2 with ⟨_, h2⟩
    simp only [B0, B1, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      (rw [h1] at h2; simp at h2)
  have hdisj2 : Disjoint ((A0 ×ˢ B0) ∪ (A0 ×ˢ B1)) (A1 ×ˢ B0) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_product] at hx2
    rcases hx2 with ⟨h2a, _⟩
    rcases Finset.mem_union.mp hx1 with h | h
    · rw [Finset.mem_product] at h
      rcases h with ⟨h1a, _⟩
      simp only [A0, A1, Finset.mem_insert, Finset.mem_singleton] at h1a h2a
      rcases h1a with h1a | h1a <;> rcases h2a with h2a | h2a <;>
        (rw [h1a] at h2a; simp at h2a)
    · rw [Finset.mem_product] at h
      rcases h with ⟨h1a, _⟩
      simp only [A0, A1, Finset.mem_insert, Finset.mem_singleton] at h1a h2a
      rcases h1a with h1a | h1a <;> rcases h2a with h2a | h2a <;>
        (rw [h1a] at h2a; simp at h2a)
  rw [Treg, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    Finset.card_product, Finset.card_product, Finset.card_product]
  simp [A0, A1, B0, B1]

/-- The zero-product set `Sreg` has cardinality `64 - 12 = 52`. -/
lemma card_Sreg : Sreg.card = 52 := by
  have heq : Sreg = Tregᶜ := by
    ext p
    simp [Sreg]
  rw [heq, Finset.card_compl, card_Treg, Fintype.card_prod]
  simp [Idx, D, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]

/-- Membership in `Treg` for an active/active basis pair. -/
lemma mem_Treg_inl (i e l f : Bool) :
    ((Sum.inl (i, e), Sum.inl (l, f)) : Idx × Idx) ∈ Treg ↔
      ¬ (e = true ∧ f = true) := by
  cases i <;> cases l <;> cases e <;> cases f <;> simp [Treg, A0, A1, B0, B1]

/-- No pair with an inactive first factor lies in `Treg`. -/
lemma not_mem_Treg_inr_left (i e : Bool) (q : Idx) :
    (Sum.inr (i, e), q) ∉ Treg := by
  rcases q with ⟨l, f⟩ | ⟨l, f⟩ <;> simp [Treg, A0, A1, B0, B1]

/-- No pair with an inactive second factor lies in `Treg`. -/
lemma not_mem_Treg_inr_right (p : Idx) (l f : Bool) :
    (p, Sum.inr (l, f)) ∉ Treg := by
  rcases p with ⟨i, e⟩ | ⟨i, e⟩ <;> simp [Treg, A0, A1, B0, B1]

variable {K : Type*} [Field K]

/-- Every pair in `Sreg` has zero product vector. -/
lemma actReg_zero_of_mem_Sreg {p : Idx × Idx} (hp : p ∈ Sreg) :
    (Mreg K).act p.1 p.2 = 0 := by
  obtain ⟨p1, p2⟩ := p
  have hpT : (p1, p2) ∉ Treg := (Finset.mem_sdiff.mp hp).2
  rcases p1 with ⟨i, e⟩ | ⟨i, e⟩ <;> rcases p2 with ⟨l, f⟩ | ⟨l, f⟩
  · obtain ⟨rfl, rfl⟩ : e = true ∧ f = true := by
      by_contra h
      exact hpT ((mem_Treg_inl i e l f).mpr h)
    funext m
    simp [Mreg, actReg]
  · funext m
    simp [Mreg, actReg]
  · funext m
    simp [Mreg, actReg]
  · funext m
    simp [Mreg, actReg]

/-- Field lemma for dual numbers: from `a0 v0 = 0` and
`a0 v1 + a1 v0 = 0` both cross terms vanish. -/
lemma dual_mul_zero {a0 a1 v0 v1 : K} (h0 : a0 * v0 = 0)
    (h1 : a0 * v1 + a1 * v0 = 0) : a0 * v1 = 0 ∧ a1 * v0 = 0 := by
  constructor
  · by_cases ha : a0 = 0
    · simp [ha]
    · have hv0 : v0 = 0 := (mul_eq_zero.mp h0).resolve_left ha
      simpa [hv0] using h1
  · by_cases ha : a0 = 0
    · simpa [ha] using h1
    · have hv0 : v0 = 0 := (mul_eq_zero.mp h0).resolve_left ha
      simp [hv0]

/-- Support lemma: if `a · v = 0` for the regular module, then every coordinate
pair outside `Sreg` has `a_p v_q = 0`. -/
lemma actReg_hspan {a v : Idx → K} (h : (Mreg K).actVec a v = 0) :
    ∀ p : Idx × Idx, p ∉ Sreg → a p.1 * v p.2 = 0 := by
  intro p hp
  have hpT : p ∈ Treg := by
    by_contra hT
    exact hp (by simp [Sreg, hT])
  obtain ⟨p1, p2⟩ := p
  rcases p1 with ⟨i, e⟩ | ⟨i, e⟩ <;> rcases p2 with ⟨l, f⟩ | ⟨l, f⟩
  · have hnot : ¬ (e = true ∧ f = true) := (mem_Treg_inl i e l f).mp hpT
    have hfalse : (Mreg K).actVec a v (outIdx i l false) = 0 := by rw [h]; rfl
    have htrue : (Mreg K).actVec a v (outIdx i l true) = 0 := by rw [h]; rfl
    rw [actVec_reg_out] at hfalse htrue
    have h00 : a (Sum.inl (i, false)) * v (Sum.inl (l, false)) = 0 := hfalse
    have h11 : a (Sum.inl (i, false)) * v (Sum.inl (l, true)) +
        a (Sum.inl (i, true)) * v (Sum.inl (l, false)) = 0 := htrue
    have hcross := dual_mul_zero h00 h11
    rcases hcross with ⟨h01, h10⟩
    cases e <;> cases f
    · exact h00
    · exact h01
    · exact h10
    · exact absurd ⟨rfl, rfl⟩ hnot
  · exact absurd hpT (not_mem_Treg_inr_right (Sum.inl (i, e)) l f)
  · exact absurd hpT (not_mem_Treg_inr_left i e (Sum.inl (l, f)))
  · exact absurd hpT (not_mem_Treg_inr_right (Sum.inr (i, e)) l f)

/-- `dim Z(A,A) = 52` for the regular module of the Munn algebra. -/
lemma finrank_Zsub_reg : Module.finrank K (Mreg K).Zsub = 52 := by
  have h := (Mreg K).finrank_Zsub_of_coordZero Sreg
    (fun p hp => actReg_zero_of_mem_Sreg (K := K) hp)
    (fun a v h p hp => actReg_hspan (K := K) h p hp)
  rw [card_Sreg] at h
  exact h


/-! ## The two-dimensional quotient module `B` -/

/-- Action table of the two-dimensional module `B = F[ε]/ε²`, inflated along
the algebra homomorphism `X ↦ x₀₀` (only the `(0,0)` entry of `X` acts, by
multiplication in `B`).  Module basis: `false = 1`, `true = ε`. -/
def actQuot (K : Type*) [Field K] (p : Idx) (f g : Bool) : K :=
  match p with
  | Sum.inl (false, false) => if g = f then 1 else 0
  | Sum.inl (false, true) => if f = false ∧ g = true then 1 else 0
  | _ => 0

/-- The two-dimensional quotient module table. -/
def Mquot (K : Type*) [Field K] : ModTable K Idx Bool :=
  ⟨fun p f g => actQuot K p f g⟩

/-- Constant-coordinate formula for the action on the two-dimensional module. -/
lemma actVec_quot_false {K : Type*} [Field K] (a : Idx → K) (v : Bool → K) :
    (Mquot K).actVec a v false = a (Sum.inl (false, false)) * v false := by
  simp only [ModTable.actVec_apply, Mquot, actQuot, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [mul_zero, add_zero, Bool.true_eq_false, Bool.false_eq_true, and_self, ↓reduceIte, and_false, mul_one, zero_add]

/-- ε-coordinate formula for the action on the two-dimensional module. -/
lemma actVec_quot_true {K : Type*} [Field K] (a : Idx → K) (v : Bool → K) :
    (Mquot K).actVec a v true =
      a (Sum.inl (false, false)) * v true + a (Sum.inl (false, true)) * v false := by
  simp only [ModTable.actVec_apply, Mquot, actQuot, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [mul_zero, add_zero, Bool.true_eq_false, and_true, ↓reduceIte, and_self, mul_one, zero_add]
  ring

/-- The three pairs of basis elements with nonzero action on the
two-dimensional module. -/
def Tquot : Finset (Idx × Bool) :=
  {(Sum.inl (false, false), false), (Sum.inl (false, false), true),
    (Sum.inl (false, true), false)}

/-- The complementary set of `13` pairs with zero action. -/
def Squot : Finset (Idx × Bool) := Finset.univ \ Tquot

/-- `Tquot` has cardinality `3`. -/
lemma card_Tquot : Tquot.card = 3 := by
  simp [Tquot]

/-- `Squot` has cardinality `16 - 3 = 13`. -/
lemma card_Squot : Squot.card = 13 := by
  have heq : Squot = Tquotᶜ := by
    ext p
    simp [Squot]
  rw [heq, Finset.card_compl, card_Tquot, Fintype.card_prod]
  simp [Idx, D, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]

variable {K : Type*} [Field K]

/-- Every pair in `Squot` has zero action vector. -/
lemma actQuot_zero_of_mem_Squot {p : Idx × Bool} (hp : p ∈ Squot) :
    (Mquot K).act p.1 p.2 = 0 := by
  obtain ⟨p1, g⟩ := p
  have hpT : (p1, g) ∉ Tquot := (Finset.mem_sdiff.mp hp).2
  rcases p1 with ⟨i, e⟩ | ⟨i, e⟩
  · cases i <;> cases e <;> cases g <;>
      simp [Mquot, actQuot, Tquot] at hpT ⊢
    all_goals rfl
  · funext g
    simp [Mquot, actQuot]

/-- Support lemma for the two-dimensional module. -/
lemma actQuot_hspan {a : Idx → K} {v : Bool → K}
    (h : (Mquot K).actVec a v = 0) :
    ∀ p : Idx × Bool, p ∉ Squot → a p.1 * v p.2 = 0 := by
  intro p hp
  have hpT : p ∈ Tquot := by
    by_contra hT
    exact hp (by simp [Squot, hT])
  have hfalse : (Mquot K).actVec a v false = 0 := by rw [h]; rfl
  have htrue : (Mquot K).actVec a v true = 0 := by rw [h]; rfl
  rw [actVec_quot_false] at hfalse
  rw [actVec_quot_true] at htrue
  have hcross := dual_mul_zero hfalse htrue
  rcases hcross with ⟨h01, h10⟩
  simp only [Tquot, Finset.mem_insert, Finset.mem_singleton] at hpT
  rcases hpT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hfalse
  · exact h01
  · exact h10

/-- `dim Z(A,B) = 13` for the two-dimensional module. -/
lemma finrank_Zsub_quot : Module.finrank K (Mquot K).Zsub = 13 := by
  have h := (Mquot K).finrank_Zsub_of_coordZero Squot
    (fun p hp => actQuot_zero_of_mem_Squot (K := K) hp)
    (fun a v h p hp => actQuot_hspan (K := K) h p hp)
  rw [card_Squot] at h
  exact h

/-- The `(0,0)` matrix-unit basis vector acts as the identity on the
two-dimensional module. -/
lemma actVec_quot_single_identity (w : Bool → K) :
    (Mquot K).actVec (Pi.single (Sum.inl (false, false)) (1 : K)) w = w := by
  funext g
  cases g
  · rw [actVec_quot_false]
    simp only [Pi.single_eq_same, one_mul]
  · rw [actVec_quot_true]
    simp only [Pi.single_eq_same, one_mul, ne_eq, Sum.inl.injEq, Prod.mk.injEq, Bool.true_eq_false, and_false, not_false_eq_true, Pi.single_eq_of_ne, zero_mul, add_zero]

/-- The multiplication map of the two-dimensional module is surjective. -/
lemma range_muCoord_quot : LinearMap.range (Mquot K).muCoord = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro w
  refine ⟨pureTensor (Pi.single (Sum.inl (false, false)) (1 : K)) w, ?_⟩
  rw [muCoord_pureTensor]
  exact actVec_quot_single_identity w

/-- `dim K(A,B) = 14` for the two-dimensional module. -/
lemma finrank_Ksub_quot : Module.finrank K (Mquot K).KsubCoord = 14 := by
  have hcard : Fintype.card Idx = 8 := by
    simp [Idx, D, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  have hrange : Module.finrank K (LinearMap.range (Mquot K).muCoord) = 2 := by
    rw [range_muCoord_quot, finrank_top K (Bool → K), Module.finrank_pi]
    simp only [Fintype.card_bool]
  have h := (Mquot K).finrank_KsubCoord_of_finrank_range 2 hrange
  simp only [hcard, Fintype.card_bool] at h
  norm_num at h
  exact h


/-! ## Bridge to the shared `Zad` definitions and final corollary -/

/-- `zadK` of the regular action is the coordinate kernel `Ksub`. -/
lemma zadK_reg {K : Type*} [Field K] :
    zadK (Mreg K).actBilin = (Mreg K).Ksub := rfl

/-- `zadZ` of the regular action is the coordinate zero-action span `Zsub`. -/
lemma zadZ_reg {K : Type*} [Field K] :
    zadZ (Mreg K).actBilin = (Mreg K).Zsub := rfl

/-- `zadK` of the two-dimensional action is `Ksub`. -/
lemma zadK_quot {K : Type*} [Field K] :
    zadK (Mquot K).actBilin = (Mquot K).Ksub := rfl

/-- `zadZ` of the two-dimensional action is `Zsub`. -/
lemma zadZ_quot {K : Type*} [Field K] :
    zadZ (Mquot K).actBilin = (Mquot K).Zsub := rfl

/-- The regular module of the Munn algebra has `dim K = 56`. -/
theorem munn_regular_finrank_K {K : Type*} [Field K] :
    Module.finrank K (zadK (Mreg K).actBilin) = 56 := by
  rw [zadK_reg]
  rw [ModTable.finrank_Ksub_eq]
  exact finrank_Ksub_reg

/-- The regular module of the Munn algebra has `dim Z = 52`. -/
theorem munn_regular_finrank_Z {K : Type*} [Field K] :
    Module.finrank K (zadZ (Mreg K).actBilin) = 52 := by
  rw [zadZ_reg]
  exact finrank_Zsub_reg

/-- The regular module of the Munn algebra has defect four. -/
theorem munn_regular_defect {K : Type*} [Field K] :
    zadDefect (Mreg K).actBilin = 4 := by
  unfold zadDefect
  rw [zadK_reg, zadZ_reg, ModTable.finrank_Ksub_eq, finrank_Zsub_reg, finrank_Ksub_reg]
  norm_num

/-- The regular module of the Munn algebra is not zero action determined. -/
theorem munn_regular_not_zad {K : Type*} [Field K] :
    ¬ IsZAD (Mreg K).actBilin := by
  intro h
  have h0 := (zadDefect_eq_zero_iff (Mreg K).actBilin).mpr h
  rw [munn_regular_defect] at h0
  norm_num at h0

/-- The two-dimensional module has `dim K = 14`. -/
theorem munn_quotient_finrank_K {K : Type*} [Field K] :
    Module.finrank K (zadK (Mquot K).actBilin) = 14 := by
  rw [zadK_quot, ModTable.finrank_Ksub_eq]
  exact finrank_Ksub_quot

/-- The two-dimensional module has `dim Z = 13`. -/
theorem munn_quotient_finrank_Z {K : Type*} [Field K] :
    Module.finrank K (zadZ (Mquot K).actBilin) = 13 := by
  rw [zadZ_quot]
  exact finrank_Zsub_quot

/-- The two-dimensional module has defect one. -/
theorem munn_quotient_defect {K : Type*} [Field K] :
    zadDefect (Mquot K).actBilin = 1 := by
  unfold zadDefect
  rw [zadK_quot, zadZ_quot, ModTable.finrank_Ksub_eq, finrank_Zsub_quot, finrank_Ksub_quot]
  norm_num

/-- The two-dimensional module is not zero action determined. -/
theorem munn_quotient_not_zad {K : Type*} [Field K] :
    ¬ IsZAD (Mquot K).actBilin := by
  intro h
  have h0 := (zadDefect_eq_zero_iff (Mquot K).actBilin).mpr h
  rw [munn_quotient_defect] at h0
  norm_num at h0

/-- There is a failing module of dimension two for the Munn algebra. -/
theorem munn_failing_module_dim_two {K : Type*} [Field K] :
    Module.finrank K (Bool → K) = 2 ∧ ¬ IsZAD (Mquot K).actBilin := by
  refine ⟨?_, munn_quotient_not_zad⟩
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_bool]

/-- `cor:munn-example`: the Munn algebra `M₂(F[ε]/ε²)` with product
`X * Y = X E₁₁ Y` has a failing module of dimension two, and its regular
module has `dim K = 56`, `dim Z = 52` and defect `4` over every field. -/
theorem munn_example {K : Type*} [Field K] :
    Module.finrank K (Bool → K) = 2 ∧
    ¬ IsZAD (Mquot K).actBilin ∧
    Module.finrank K (zadK (Mreg K).actBilin) = 56 ∧
    Module.finrank K (zadZ (Mreg K).actBilin) = 52 ∧
    zadDefect (Mreg K).actBilin = 4 := by
  refine ⟨(munn_failing_module_dim_two).1, (munn_failing_module_dim_two).2,
    munn_regular_finrank_K, munn_regular_finrank_Z, munn_regular_defect⟩

end ZadMunn
end Zpd
