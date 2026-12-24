import Research.Zpd.MinimalNonunitalF
import Research.Zpd.MinimalNonunitalAffineRank

/-!
# Nilpotent corners of dimension at most four: the `r = 4` single-product theorem

This module proves item (iii) of `lem:nilpotent-corners` of
`papers/zpd-minimal-nonunital.tex` for a four-dimensional nilpotent
nonunital associative algebra `C` over an arbitrary field `K` with `C² ≠ 0`:
every element of `Ann(C) ∩ C²` is a single product.

The proof splits according to `dim_K C² ∈ {1, 2, 3}`:

* `dim C² = 1`: immediate from the spanning description of `C²`;
* `dim C² = 2, C³ = 0`: the multiplication tensor `W ⊗ W → C²` with
  `W = C / C²` is identified with `2 × 2` matrices and Rubei's affine rank
  theorem (`ZpdMinimalRubei.rubei_affine_rank_upper`) yields a rank-one
  element in every nonempty fibre;
* `dim C² = 2, C³ ≠ 0`: `dim C³ = 1`, `C⁴ = 0`, `Ann(C) ∩ C² ⊆ C³`, and
  `C³` is spanned by a single product;
* `dim C² = 3`: powers of a generator `a ∉ C²` give a basis
  `a, a², a³, a⁴` with `a⁵ = 0`, and `Ann(C) ∩ C² ⊆ K a⁴`.

All arguments are elementary linear algebra over an arbitrary field, with the
only imported theorem being the already formalised affine rank bound.
-/

open scoped TensorProduct
open Research.Zpd ZpdPapers
open Zpd.MinimalF

set_option linter.unusedSectionVars false

namespace Zpd.MinimalF.Corners

section Basic

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The two-sided annihilator of a nonunital `K`-algebra. -/
noncomputable def ann : Submodule K A where
  carrier := {x : A | (∀ y : A, x * y = 0) ∧ (∀ y : A, y * x = 0)}
  add_mem' := by
    intro x y hx hy
    constructor
    · intro z
      rw [add_mul, hx.1 z, hy.1 z, add_zero]
    · intro z
      rw [mul_add, hx.2 z, hy.2 z, add_zero]
  zero_mem' := by
    constructor <;> intro z <;> simp only [zero_mul, mul_zero]
  smul_mem' := by
    intro c x hx
    constructor
    · intro z
      rw [smul_mul_assoc, hx.1 z, smul_zero]
    · intro z
      rw [mul_smul_comm, hx.2 z, smul_zero]

@[simp] lemma mem_ann {x : A} :
    x ∈ ann (K := K) (A := A) ↔
      (∀ y : A, x * y = 0) ∧ (∀ y : A, y * x = 0) :=
  Iff.rfl

/-- An element is a single product if it is `x * y` for some `x, y`. -/
def IsSingleProduct (x : A) : Prop :=
  ∃ a b : A, a * b = x

lemma isSingleProduct_zero : IsSingleProduct (A := A) 0 :=
  ⟨0, 0, zero_mul 0⟩

/-- The square `A²` as a power and as the span of binary products agree. -/
lemma powSubmodule_two_eq_sqSubmodule :
    powSubmodule (K := K) (A := A) 2 =
      ZpdPapers.TwoStep.sqSubmodule (K := K) (A := A) := by
  rw [powSubmodule_two_eq_span_mul, ZpdPapers.TwoStep.sqSubmodule]
  congr 1
  ext x
  constructor
  · rintro ⟨y, z, rfl⟩
    exact ⟨(y, z), rfl⟩
  · rintro ⟨⟨y, z⟩, rfl⟩
    exact ⟨y, z, rfl⟩

/-- If a positive power of a nilpotent algebra equals its successor, then it
is zero (equality propagates to arbitrary higher powers). -/
lemma powSubmodule_eq_bot_of_eq_succ [FiniteDimensional K A]
    (hnil : IsNilpotentAlg (K := K) (A := A)) {k : ℕ} (hk : 1 ≤ k)
    (heq : powSubmodule (K := K) (A := A) k =
      powSubmodule (K := K) (A := A) (k + 1)) :
    powSubmodule (K := K) (A := A) k = ⊥ := by
  classical
  have hprop : ∀ j : ℕ,
      powSubmodule (K := K) (A := A) (k + j) =
        powSubmodule (K := K) (A := A) k := by
    intro j
    induction j with
    | zero => rw [Nat.add_zero]
    | succ j ih =>
        have hj1 : 1 ≤ k + j := le_trans hk (Nat.le_add_right k j)
        calc
          powSubmodule (K := K) (A := A) (k + (j + 1))
              = powSubmodule (K := K) (A := A) ((k + j) + 1) := by
                  rw [Nat.add_assoc]
          _ = Submodule.span K {z : A |
                ∃ x ∈ powSubmodule (K := K) (A := A) (k + j),
                ∃ y ∈ powSubmodule (K := K) (A := A) 1, x * y = z} :=
                powSubmodule_succ_eq_span_mul (K := K) (A := A) hj1
          _ = Submodule.span K {z : A |
                ∃ x ∈ powSubmodule (K := K) (A := A) k,
                ∃ y ∈ powSubmodule (K := K) (A := A) 1, x * y = z} := by
                rw [ih]
          _ = powSubmodule (K := K) (A := A) (k + 1) :=
                (powSubmodule_succ_eq_span_mul (K := K) (A := A) hk).symm
          _ = powSubmodule (K := K) (A := A) k := heq.symm
  obtain ⟨m, _hm1, hmzero⟩ := hnil
  rcases le_total m k with hmk | hkm
  · have hle : powSubmodule (K := K) (A := A) k ≤
        powSubmodule (K := K) (A := A) m :=
      powSubmodule_antitone hmk
    rw [hmzero] at hle
    exact le_antisymm hle bot_le
  · have hkm' : k + (m - k) = m := Nat.add_sub_cancel' hkm
    have heq' := hprop (m - k)
    rw [hkm', hmzero] at heq'
    exact heq'.symm

/-- A nilpotent algebra of positive dimension cannot have `A² = A`. -/
lemma powSubmodule_two_ne_top_of_finrank_pos [FiniteDimensional K A]
    (hnil : IsNilpotentAlg (K := K) (A := A))
    (hdimpos : 0 < Module.finrank K A) :
    powSubmodule (K := K) (A := A) 2 ≠ ⊤ := by
  intro htop
  have htwo_span : powSubmodule (K := K) (A := A) 2 =
      Submodule.span K {z : A |
        ∃ x ∈ (⊤ : Submodule K A),
        ∃ y ∈ (⊤ : Submodule K A), x * y = z} := by
    have h := powSubmodule_succ_eq_span_mul (K := K) (A := A)
      (k := 1) (Nat.le_refl 1)
    rw [powSubmodule_one] at h
    rw [one_add_one_eq_two] at h
    exact h
  have hall : ∀ k : ℕ, 2 ≤ k →
      powSubmodule (K := K) (A := A) k = ⊤ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact htop
    | succ k hk ih =>
        have hk1 : 1 ≤ k := le_trans (Nat.le_succ 1) hk
        calc
          powSubmodule (K := K) (A := A) (k + 1)
              = Submodule.span K {z : A |
                    ∃ x ∈ powSubmodule (K := K) (A := A) k,
                    ∃ y ∈ powSubmodule (K := K) (A := A) 1, x * y = z} :=
                  powSubmodule_succ_eq_span_mul (K := K) (A := A) hk1
          _ = Submodule.span K {z : A |
                    ∃ x ∈ (⊤ : Submodule K A),
                    ∃ y ∈ (⊤ : Submodule K A), x * y = z} := by
                  rw [ih, powSubmodule_one]
          _ = powSubmodule (K := K) (A := A) 2 := htwo_span.symm
          _ = ⊤ := htop
  have hsub : Subsingleton A := by
    obtain ⟨m, hm1, hmzero⟩ := hnil
    have htopbot : (⊤ : Submodule K A) = ⊥ := by
      rcases Nat.lt_or_ge m 2 with hlt | hge
      · have hm : m = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hm1
        rw [← powSubmodule_one (K := K) (A := A), ← hm, hmzero]
      · rw [← hall m hge, hmzero]
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ (⊥ : Submodule K A) := by
      rw [← htopbot]
      exact Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule K A) := by
      rw [← htopbot]
      exact Submodule.mem_top
    rw [(Submodule.mem_bot K).mp hx, (Submodule.mem_bot K).mp hy]
  have hz : Module.finrank K A = 0 :=
    Module.finrank_zero_of_subsingleton (R := K) (M := A)
  exact (Nat.ne_of_gt hdimpos) hz

/-- Strict decrease of finite dimensions along the power filtration of a
nilpotent algebra, as long as the power is nonzero. -/
lemma finrank_powSubmodule_succ_lt [FiniteDimensional K A]
    (hnil : IsNilpotentAlg (K := K) (A := A)) {k : ℕ} (hk : 1 ≤ k)
    (hne : powSubmodule (K := K) (A := A) k ≠ ⊥) :
    Module.finrank K (powSubmodule (K := K) (A := A) (k + 1)) <
      Module.finrank K (powSubmodule (K := K) (A := A) k) := by
  have hle := powSubmodule_succ_le (K := K) (A := A) k
  have hne' : powSubmodule (K := K) (A := A) (k + 1) ≠
      powSubmodule (K := K) (A := A) k := by
    intro heq
    exact hne (powSubmodule_eq_bot_of_eq_succ (K := K) (A := A) hnil hk heq.symm)
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne')

/-- If `dim C² = 1`, then `C²` is spanned by a single nonzero product. -/
lemma exists_singleProduct_span_of_finrank_two_eq_one [FiniteDimensional K A]
    (h2 : Module.finrank K (powSubmodule (K := K) (A := A) 2) = 1) :
    ∃ p q : A, p * q ≠ 0 ∧
      powSubmodule (K := K) (A := A) 2 = Submodule.span K {p * q} := by
  classical
  have hex : ∃ p q : A, p * q ≠ 0 := by
    by_contra hno
    push Not at hno
    have hbot : powSubmodule (K := K) (A := A) 2 = ⊥ := by
      rw [powSubmodule_two_eq_span_mul, Submodule.span_eq_bot]
      rintro x ⟨p, q, rfl⟩
      exact hno p q
    have hzero : Module.finrank K (powSubmodule (K := K) (A := A) 2) = 0 := by
      rw [hbot]
      exact (Submodule.finrank_eq_zero
        (S := (⊥ : Submodule K A))).mpr rfl
    rw [hzero] at h2
    exact (Nat.succ_ne_zero 0) h2.symm
  obtain ⟨p, q, hpq⟩ := hex
  have hgmem : p * q ∈ powSubmodule (K := K) (A := A) 2 := by
    rw [powSubmodule_two_eq_span_mul]
    exact Submodule.subset_span ⟨p, q, rfl⟩
  have hspan_le : Submodule.span K {p * q} ≤
      powSubmodule (K := K) (A := A) 2 :=
    (Submodule.span_singleton_le_iff_mem (p * q)
      (powSubmodule (K := K) (A := A) 2)).mpr hgmem
  have hfinspan : Module.finrank K (Submodule.span K {p * q}) = 1 :=
    finrank_span_singleton hpq
  have heq : Submodule.span K {p * q} =
      powSubmodule (K := K) (A := A) 2 :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hfinspan, h2])
  exact ⟨p, q, hpq, heq.symm⟩

/-- If `dim C² = 1`, every element of `C²` is a single product. -/
lemma singleProduct_of_mem_pow_two_of_finrank_eq_one [FiniteDimensional K A]
    (h2 : Module.finrank K (powSubmodule (K := K) (A := A) 2) = 1)
    {t : A} (ht : t ∈ powSubmodule (K := K) (A := A) 2) :
    IsSingleProduct (A := A) t := by
  obtain ⟨p, q, _hpq, heq⟩ :=
    exists_singleProduct_span_of_finrank_two_eq_one (K := K) (A := A) h2
  rw [heq] at ht
  rw [Submodule.mem_span_singleton] at ht
  obtain ⟨c, rfl⟩ := ht
  exact ⟨c • p, q, by rw [smul_mul_assoc]⟩

end Basic

section DimTwoNonzeroCube

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A four-dimensional nilpotent algebra with `dim C² = 2` and `C³ ≠ 0`
satisfies: `Ann(C) ∩ C²` consists of single products.  Here `C³` is
one-dimensional, `C⁴ = 0`, and `C³` is spanned by a single product. -/
lemma singleProduct_of_mem_ann_of_finrank_two_eq_two_three_ne_bot
    [FiniteDimensional K A] (hnil : IsNilpotentAlg (K := K) (A := A))
    (h2 : Module.finrank K (powSubmodule (K := K) (A := A) 2) = 2)
    (h3ne : powSubmodule (K := K) (A := A) 3 ≠ ⊥)
    {t : A} (htann : t ∈ ann (K := K) (A := A))
    (ht2 : t ∈ powSubmodule (K := K) (A := A) 2) :
    IsSingleProduct (A := A) t := by
  classical
  let P : ℕ → Submodule K A := fun k => powSubmodule (K := K) (A := A) k
  have hP1 : P 1 = ⊤ := powSubmodule_one (K := K) (A := A)
  have hP_succ : P 3 = Submodule.span K {z : A |
      ∃ x ∈ P 2, ∃ y ∈ P 1, x * y = z} := by
    dsimp only [P]
    exact powSubmodule_succ_eq_span_mul (K := K) (A := A) (k := 2)
      (Nat.le_succ 1)
  -- Dimensions of `C³` and `C⁴`.
  have hP3le : P 3 ≤ P 2 := powSubmodule_succ_le 2
  have hP3ne2 : P 3 ≠ P 2 := by
    intro heq
    have hbot : P 2 = ⊥ :=
      powSubmodule_eq_bot_of_eq_succ (K := K) (A := A) hnil
        (Nat.le_succ 1) heq.symm
    have hzero : Module.finrank K (P 2) = 0 := by
      rw [hbot]
      exact (Submodule.finrank_eq_zero (S := (⊥ : Submodule K A))).mpr rfl
    rw [hzero] at h2
    exact (Nat.succ_ne_zero 1) h2.symm
  have hP3lt : Module.finrank K (P 3) < Module.finrank K (P 2) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hP3le hP3ne2)
  have hP3fin_ne0 : Module.finrank K (P 3) ≠ 0 := by
    intro h0
    exact h3ne ((Submodule.finrank_eq_zero (S := P 3)).mp h0)
  have hP3lt_nat : Module.finrank K (P 3) < 2 := by
    have h := hP3lt
    dsimp only [P] at h
    rw [h2] at h
    exact h
  have hP3dim : Module.finrank K (P 3) = 1 :=
    le_antisymm (Nat.le_of_lt_succ hP3lt_nat)
      (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hP3fin_ne0))
  have hP4le : P 4 ≤ P 3 := powSubmodule_succ_le 3
  have h13 : 1 ≤ 3 := le_trans (Nat.le_succ 1) (Nat.le_succ 2)
  have hP4ne : P 4 ≠ P 3 := by
    intro heq
    exact h3ne (powSubmodule_eq_bot_of_eq_succ (K := K) (A := A) hnil
      h13 heq.symm)
  have hP4lt : Module.finrank K (P 4) < Module.finrank K (P 3) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hP4le hP4ne)
  have hP4lt_nat : Module.finrank K (P 4) < 1 := by
    have h := hP4lt
    rw [hP3dim] at h
    exact h
  have hP4zero : Module.finrank K (P 4) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hP4lt_nat)
  have hP4bot : P 4 = ⊥ :=
    (Submodule.finrank_eq_zero (S := P 4)).mp hP4zero
  -- A nonzero product generating `C³`.
  have hex : ∃ x ∈ P 2, ∃ y ∈ P 1, x * y ≠ 0 := by
    by_contra hno
    push Not at hno
    apply h3ne
    change P 3 = ⊥
    rw [hP_succ, Submodule.span_eq_bot]
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact hno x hx y hy
  obtain ⟨p, hp2, q, hq1, hpqne⟩ := hex
  have hpqmem : p * q ∈ P 3 := by
    rw [hP_succ]
    exact Submodule.subset_span ⟨p, hp2, q, hq1, rfl⟩
  have hspan_le : Submodule.span K {p * q} ≤ P 3 :=
    (Submodule.span_singleton_le_iff_mem (p * q) (P 3)).mpr hpqmem
  have hfinspan : Module.finrank K (Submodule.span K {p * q}) = 1 :=
    finrank_span_singleton hpqne
  have hspan_eq : Submodule.span K {p * q} = P 3 :=
    Submodule.eq_of_le_of_finrank_eq hspan_le
      (by rw [hfinspan, hP3dim])
  -- `Ann(C) ∩ C² ⊆ C³`.
  have ht3 : t ∈ P 3 := by
    by_contra htnot
    have htne : t ≠ 0 := by
      intro ht0
      apply htnot
      rw [ht0]
      exact Submodule.zero_mem _
    have hspant_fin : Module.finrank K (Submodule.span K {t}) = 1 :=
      finrank_span_singleton htne
    have hsup_le : Submodule.span K {t} ⊔ P 3 ≤ P 2 := by
      apply sup_le
      · exact (Submodule.span_singleton_le_iff_mem t (P 2)).mpr ht2
      · exact hP3le
    have hinf_bot : Submodule.span K {t} ⊓ P 3 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      rcases Submodule.mem_inf.mp hz with ⟨hzt, hz3⟩
      rw [Submodule.mem_span_singleton] at hzt
      obtain ⟨c, rfl⟩ := hzt
      by_cases hc : c = 0
      · rw [hc, zero_smul]
      · exfalso
        apply htnot
        have ht_eq : t = c⁻¹ • (c • t) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [ht_eq]
        exact Submodule.smul_mem _ c⁻¹ hz3
    have hsup_dim : Module.finrank K ↥(Submodule.span K {t} ⊔ P 3) = 2 := by
      have hfr := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span K {t}) (P 3)
      rw [hinf_bot, hspant_fin, hP3dim] at hfr
      have hbotfin : Module.finrank K (⊥ : Submodule K A) = 0 :=
        (Submodule.finrank_eq_zero (S := (⊥ : Submodule K A))).mpr rfl
      rw [hbotfin, add_zero] at hfr
      exact hfr
    have hP2eq : P 2 = Submodule.span K {t} ⊔ P 3 := by
      symm
      apply Submodule.eq_of_le_of_finrank_eq hsup_le
      rw [hsup_dim, h2]
    have hP3leP4 : P 3 ≤ P 4 := by
      rw [hP_succ]
      apply Submodule.span_le.mpr
      rintro z ⟨x, hx2, y, hy1, rfl⟩
      have hx' : x ∈ Submodule.span K {t} ⊔ P 3 := by
        rw [← hP2eq]
        exact hx2
      rcases Submodule.mem_sup.mp hx' with ⟨u, hu, v, hv3, hx_eq⟩
      rw [Submodule.mem_span_singleton] at hu
      obtain ⟨c, hu_eq⟩ := hu
      rw [← hx_eq, ← hu_eq, add_mul, smul_mul_assoc]
      have hty : t * y = 0 := htann.1 y
      have hvy : v * y ∈ P 4 := by
        have hmem := mul_mem_powSubmodule (K := K) (A := A)
          (i := 3) (j := 1) (by norm_num) (Nat.le_refl 1) hv3 hy1
        simpa only [show (3 : ℕ) + 1 = 4 from rfl] using hmem
      rw [hty, smul_zero, zero_add]
      exact hvy
    have hP3bot : P 3 = ⊥ := by
      have hle := hP3leP4
      rw [hP4bot] at hle
      exact le_antisymm hle bot_le
    exact h3ne hP3bot
  -- Every element of `C³` is a single product because `C³ = K (p q)`.
  have ht_span : t ∈ Submodule.span K {p * q} := by
    rw [hspan_eq]
    exact ht3
  rw [Submodule.mem_span_singleton] at ht_span
  obtain ⟨c, rfl⟩ := ht_span
  exact ⟨c • p, q, by rw [smul_mul_assoc]⟩

end DimTwoNonzeroCube


section DimTwoZeroCube

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A four-dimensional nilpotent algebra with `dim C² = 2` and `C³ = 0`
has every element of `C²` a single product.  The proof identifies the
multiplication tensor on a complement `W` of `C²` with `2 × 2` matrices and
uses Rubei's affine rank theorem to find a rank-one element in each nonzero
fibre. -/
lemma singleProduct_of_mem_pow_two_of_finrank_two_eq_two_three_eq_bot
    [FiniteDimensional K A]
    (hdim : Module.finrank K A = 4)
    (h2 : Module.finrank K (powSubmodule (K := K) (A := A) 2) = 2)
    (h3 : powSubmodule (K := K) (A := A) 3 = ⊥)
    {t : A} (ht : t ∈ powSubmodule (K := K) (A := A) 2) :
    IsSingleProduct (A := A) t := by
  classical
  -- `A³ = 0` as an identity of triple products.
  have hA3 : ∀ x y z : A, x * y * z = 0 := by
    intro x y z
    have hlist : listProd [x, y, z] = x * (y * z) := rfl
    have hmem : listProd [x, y, z] ∈ powSubmodule (K := K) (A := A) 3 :=
      mem_powSubmodule_of_list (K := K) (A := A) (l := [x, y, z])
        (Nat.le_refl 3)
    have hzero_list : listProd [x, y, z] = 0 := by
      rw [h3] at hmem
      exact (Submodule.mem_bot K).mp hmem
    have hzero : x * (y * z) = 0 := by
      rw [← hlist]
      exact hzero_list
    simpa only [mul_assoc] using hzero
  -- Choose a complement `W` of `C²` and identify `dim W = 2`.
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl
    (ZpdPapers.TwoStep.sqSubmodule (K := K) (A := A))
  have hWsym : IsCompl W (ZpdPapers.TwoStep.sqSubmodule (K := K) (A := A)) :=
    hW.symm
  have hSqfin : Module.finrank K ↥(ZpdPapers.TwoStep.sqSubmodule (K := K) (A := A)) = 2 := by
    rw [← powSubmodule_two_eq_sqSubmodule (K := K) (A := A)]
    exact h2
  have hWdimA : Module.finrank K A =
      Module.finrank K ↥W +
        Module.finrank K ↥(ZpdPapers.TwoStep.sqSubmodule (K := K) (A := A)) :=
    ZpdPapers.TwoStep.finrank_eq_finrank_add_of_isCompl (K := K) (A := A)
      W (ZpdPapers.TwoStep.sqSubmodule (K := K) (A := A)) hWsym
  rw [hdim, hSqfin] at hWdimA
  have hWfin2 : Module.finrank K ↥W = 2 := by
    have h' : Module.finrank K ↥W + 2 = 4 := hWdimA.symm
    have h'' : Module.finrank K ↥W + 2 = 2 + 2 := by
      rw [h']
    exact Nat.add_right_cancel h''
  let bW : Module.Basis (Fin 2) K ↥W :=
    Module.finBasisOfFinrankEq K ↥W hWfin2
  -- The induced multiplication map `β : W ⊗ W → C²`.
  let β := ZpdPapers.TwoStep.beta (K := K) (A := A) W hWsym
  have hβsurj : Function.Surjective β :=
    ZpdPapers.TwoStep.beta_surjective (K := K) (A := A) W hWsym hA3
  have hkerdim : Module.finrank K ↥(LinearMap.ker β) = 2 := by
    have hrn := ZpdPapers.TwoStep.finrank_beta_add_finrank_ker
      (K := K) (A := A) W hWsym hA3
    have h22 : Module.finrank K ↥W * Module.finrank K ↥W = 4 := by
      rw [hWfin2]
    rw [hSqfin, h22] at hrn
    have h' : 2 + Module.finrank K ↥(LinearMap.ker β) = 2 + 2 := by
      rw [hrn]
    exact Nat.add_left_cancel h'
  by_cases ht0 : t = 0
  · subst t
    exact isSingleProduct_zero
  · have htsq : t ∈ ZpdPapers.TwoStep.sqSubmodule (K := K) (A := A) := by
      rw [← powSubmodule_two_eq_sqSubmodule (K := K) (A := A)]
      exact ht
    obtain ⟨z0, hz0⟩ := hβsurj ⟨t, htsq⟩
    let E := ZpdPapers.TwoStep.tensorToMatrix (K := K) (W := ↥W) bW
    let ksub : Submodule K (↥W ⊗[K] ↥W) := LinearMap.ker β
    let U : Submodule K (Matrix (Fin 2) (Fin 2) K) :=
      Submodule.map E.toLinearMap ksub
    let M0 : Matrix (Fin 2) (Fin 2) K := E z0
    let S : AffineSubspace K (Matrix (Fin 2) (Fin 2) K) :=
      AffineSubspace.mk' M0 U
    have hSne : (S : Set (Matrix (Fin 2) (Fin 2) K)).Nonempty := by
      refine ⟨M0, ?_⟩
      change M0 ∈ AffineSubspace.mk' M0 U
      rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_self]
      exact U.zero_mem
    have hrank_exists : ∃ M ∈ S, M.rank ≤ 1 := by
      by_contra hnone
      push Not at hnone
      have hSrank : ∀ M ∈ S, 2 ≤ M.rank := by
        intro M hM
        exact Nat.succ_le_of_lt (hnone M hM)
      have hRubei := ZpdMinimalRubei.rubei_affine_rank_upper (K := K)
        (m := 2) (n := 2) (s := 2)
        (le_min (Nat.le_refl 2) (Nat.le_refl 2)) S hSne hSrank
      have hdir : S.direction = U := AffineSubspace.direction_mk' M0 U
      have hUfin : Module.finrank K ↥U =
          Module.finrank K ↥(LinearMap.ker β) :=
        LinearEquiv.finrank_map_eq E (LinearMap.ker β)
      rw [hdir, hUfin, hkerdim] at hRubei
      exact absurd hRubei (by norm_num : ¬ (2 : ℕ) ≤ 2 * 2 - Nat.choose 3 2)
    obtain ⟨M, hMS, hMrank⟩ := hrank_exists
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hMS
    rw [Submodule.mem_map] at hMS
    obtain ⟨k, hkker, hkE⟩ := hMS
    change E k = M - M0 at hkE
    let z : ↥W ⊗[K] ↥W := z0 + k
    have hzE : E z = M := by
      dsimp only [z]
      rw [map_add]
      change E z0 + E k = M
      rw [hkE]
      abel
    have hk0 : β k = 0 := LinearMap.mem_ker.mp hkker
    have hβz : β z = ⟨t, htsq⟩ := by
      dsimp only [z]
      rw [map_add, hz0, hk0, add_zero]
    have hzrank : (E z).rank ≤ 1 := by
      rw [hzE]
      exact hMrank
    obtain ⟨m, hm, a, c, hzsum⟩ :=
      ZpdPapers.TwoStep.tensor_eq_sum_simple_of_rank_le (K := K) (W := ↥W)
        bW hzrank
    cases m with
    | zero =>
        have hz0' : z = 0 := by
          rw [hzsum]
          simp only [Finset.univ_eq_empty, Finset.sum_empty]
        have hβ0 : β z = 0 := by
          rw [hz0']
          exact map_zero β
        have hsubeq : (⟨t, htsq⟩ :
            ZpdPapers.TwoStep.sqSubmodule (K := K) (A := A)) = 0 := by
          rw [← hβz]
          exact hβ0
        have ht0' : t = 0 := by
          have := congrArg Subtype.val hsubeq
          simpa only [Submodule.coe_zero] using this
        exact absurd ht0' ht0
    | succ m' =>
        have hm' : m' = 0 := by
          have hle : m' + 1 ≤ 1 := by simpa using hm
          have hle0 : m' + 1 ≤ 0 + 1 := by
            simpa only [Nat.zero_add] using hle
          exact Nat.le_zero.mp (Nat.succ_le_succ_iff.mp hle0)
        subst m'
        have hz_single : z = (a 0) ⊗ₜ[K] (c 0) := by
          rw [hzsum]
          exact Fin.sum_univ_one (fun i : Fin 1 => (a i) ⊗ₜ[K] (c i))
        have hval : ((β z : ZpdPapers.TwoStep.sqSubmodule (K := K) (A := A)) : A) = t := by
          have h := congrArg Subtype.val hβz
          exact h
        rw [hz_single, ZpdPapers.TwoStep.beta_tmul (K := K) (A := A) W hWsym
          (a 0) (c 0)] at hval
        exact ⟨(a 0 : A), (c 0 : A), hval⟩

end DimTwoZeroCube


section DimTwoThree

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A four-dimensional nilpotent algebra with `dim C² = 3` satisfies
`Ann(C) ∩ C² ⊆ K a⁴` for a generator `a ∉ C²` with `a⁵ = 0`, hence every
element of `Ann(C) ∩ C²` is a single product. -/
lemma singleProduct_of_mem_ann_of_finrank_two_eq_three
    [FiniteDimensional K A] (hnil : IsNilpotentAlg (K := K) (A := A))
    (hdim : Module.finrank K A = 4)
    (h2 : Module.finrank K (powSubmodule (K := K) (A := A) 2) = 3)
    {t : A} (htann : t ∈ ann (K := K) (A := A))
    (ht2 : t ∈ powSubmodule (K := K) (A := A) 2) :
    IsSingleProduct (A := A) t := by
  classical
  let P : ℕ → Submodule K A := fun k => powSubmodule (K := K) (A := A) k
  have hP2dim : Module.finrank K ↥(P 2) = 3 := h2
  have hcodim : Module.finrank K A =
      Module.finrank K (powSubmodule (K := K) (A := A) 2) + 1 := by
    rw [hdim, h2]
  have hP2ne_top : powSubmodule (K := K) (A := A) 2 ≠ ⊤ :=
    powSubmodule_two_ne_top_of_finrank_pos (K := K) (A := A) hnil
      (by rw [hdim]; norm_num)
  have hexa : ∃ a : A, a ∉ P 2 := by
    by_contra hno
    apply hP2ne_top
    apply Submodule.eq_top_iff'.mpr
    intro x
    by_contra hx
    exact hno ⟨x, hx⟩
  obtain ⟨a, ha⟩ := hexa
  have hrel : ∀ k : ℕ, 1 ≤ k →
      P k = Submodule.span K {aPow a k} ⊔ P (k + 1) := by
    intro k hk
    exact powSubmodule_eq_span_aPow_sup (K := K) (A := A) hcodim ha k hk
  -- Dimensions of the powers.
  have hP1dim : Module.finrank K ↥(P 1) = 4 := by
    have htop : P 1 = (⊤ : Submodule K A) := powSubmodule_one
    rw [htop]
    rw [(Submodule.topEquiv (R := K) (M := A)).finrank_eq]
    exact hdim
  have hP3lt3 : Module.finrank K ↥(P 3) < 3 := by
    have hne : P 3 ≠ P 2 := by
      intro heq
      have hbot : P 2 = ⊥ :=
        powSubmodule_eq_bot_of_eq_succ (K := K) (A := A) hnil
          (Nat.le_succ 1) heq.symm
      have hzero : Module.finrank K (P 2) = 0 := by
        rw [hbot]
        exact (Submodule.finrank_eq_zero (S := (⊥ : Submodule K A))).mpr rfl
      rw [hzero] at hP2dim
      exact (Nat.succ_ne_zero 2) hP2dim.symm
    have hlt : P 3 < P 2 := lt_of_le_of_ne (powSubmodule_succ_le 2) hne
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    have h' := hfin
    dsimp only [P] at h'
    rw [h2] at h'
    exact h'
  have hP3ge2 : 2 ≤ Module.finrank K ↥(P 3) := by
    have hrel2 := hrel 2 (Nat.le_succ 1)
    have hfr := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K {aPow a 2}) (P 3)
    have hspanle1 : Module.finrank K ↥(Submodule.span K {aPow a 2}) ≤ 1 := by
      by_cases hzero : aPow a 2 = 0
      · have hbot : Submodule.span K {aPow a 2} = ⊥ := by
          rw [hzero, Submodule.span_singleton_eq_bot]
        rw [hbot]
        have hz : Module.finrank K ↥(⊥ : Submodule K A) = 0 :=
          (Submodule.finrank_eq_zero (S := (⊥ : Submodule K A))).mpr rfl
        rw [hz]
        exact Nat.zero_le 1
      · rw [finrank_span_singleton hzero]
    have hsup_le : Module.finrank K ↥(Submodule.span K {aPow a 2} ⊔ P 3) ≤
        Module.finrank K ↥(Submodule.span K {aPow a 2}) +
          Module.finrank K ↥(P 3) := by
      rw [← hfr]
      exact Nat.le_add_right _ _
    have hdim_le : Module.finrank K ↥(P 2) ≤ 1 + Module.finrank K ↥(P 3) := by
      rw [hrel2]
      exact le_trans hsup_le (Nat.add_le_add_right hspanle1 _)
    rw [hP2dim] at hdim_le
    have hdim_le' : 3 ≤ Module.finrank K ↥(P 3) + 1 := by
      rwa [Nat.add_comm] at hdim_le
    exact Nat.succ_le_succ_iff.mp hdim_le'
  have hP3dim : Module.finrank K ↥(P 3) = 2 :=
    le_antisymm (Nat.le_of_lt_succ hP3lt3) hP3ge2
  have hP4lt2 : Module.finrank K ↥(P 4) < 2 := by
    have hne : P 4 ≠ P 3 := by
      intro heq
      have hbot : P 3 = ⊥ :=
        powSubmodule_eq_bot_of_eq_succ (K := K) (A := A) hnil
          (by norm_num : 1 ≤ 3) heq.symm
      have hzero : Module.finrank K (P 3) = 0 := by
        rw [hbot]
        exact (Submodule.finrank_eq_zero (S := (⊥ : Submodule K A))).mpr rfl
      rw [hzero] at hP3dim
      exact (Nat.succ_ne_zero 1) hP3dim.symm
    have hlt : P 4 < P 3 := lt_of_le_of_ne (powSubmodule_succ_le 3) hne
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hP3dim] at hfin
    exact hfin
  have hP4ge1 : 1 ≤ Module.finrank K ↥(P 4) := by
    have hrel3 := hrel 3 (by norm_num : 1 ≤ 3)
    have hfr := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K {aPow a 3}) (P 4)
    have hspanle1 : Module.finrank K ↥(Submodule.span K {aPow a 3}) ≤ 1 := by
      by_cases hzero : aPow a 3 = 0
      · have hbot : Submodule.span K {aPow a 3} = ⊥ := by
          rw [hzero, Submodule.span_singleton_eq_bot]
        rw [hbot]
        have hz : Module.finrank K ↥(⊥ : Submodule K A) = 0 :=
          (Submodule.finrank_eq_zero (S := (⊥ : Submodule K A))).mpr rfl
        rw [hz]
        exact Nat.zero_le 1
      · rw [finrank_span_singleton hzero]
    have hsup_le : Module.finrank K ↥(Submodule.span K {aPow a 3} ⊔ P 4) ≤
        Module.finrank K ↥(Submodule.span K {aPow a 3}) +
          Module.finrank K ↥(P 4) := by
      rw [← hfr]
      exact Nat.le_add_right _ _
    have hdim_le : Module.finrank K ↥(P 3) ≤ 1 + Module.finrank K ↥(P 4) := by
      rw [hrel3]
      exact le_trans hsup_le (Nat.add_le_add_right hspanle1 _)
    rw [hP3dim] at hdim_le
    have hdim_le' : 2 ≤ Module.finrank K ↥(P 4) + 1 := by
      rwa [Nat.add_comm] at hdim_le
    exact Nat.succ_le_succ_iff.mp hdim_le'
  have hP4dim : Module.finrank K ↥(P 4) = 1 :=
    le_antisymm (Nat.le_of_lt_succ hP4lt2) hP4ge1
  have hP5lt1 : Module.finrank K ↥(P 5) < 1 := by
    have hne : P 5 ≠ P 4 := by
      intro heq
      have hbot : P 4 = ⊥ :=
        powSubmodule_eq_bot_of_eq_succ (K := K) (A := A) hnil
          (by norm_num : 1 ≤ 4) heq.symm
      have hzero : Module.finrank K (P 4) = 0 := by
        rw [hbot]
        exact (Submodule.finrank_eq_zero (S := (⊥ : Submodule K A))).mpr rfl
      rw [hzero] at hP4dim
      exact (Nat.succ_ne_zero 0) hP4dim.symm
    have hlt : P 5 < P 4 := lt_of_le_of_ne (powSubmodule_succ_le 4) hne
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hP4dim] at hfin
    exact hfin
  have hP5zero : Module.finrank K ↥(P 5) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hP5lt1)
  have hP5bot : P 5 = ⊥ :=
    (Submodule.finrank_eq_zero (S := P 5)).mp hP5zero
  -- Nonvanishing of powers `1` through `4`.
  have hPne : ∀ l : ℕ, 1 ≤ l → l ≤ 4 → P l ≠ ⊥ := by
    intro l hl1 hl4 hbot
    have hzero : Module.finrank K ↥(P l) = 0 := by
      rw [hbot]
      exact (Submodule.finrank_eq_zero (S := (⊥ : Submodule K A))).mpr rfl
    interval_cases l
    · rw [hP1dim] at hzero
      exact (Nat.succ_ne_zero 3) hzero
    · rw [hP2dim] at hzero
      exact (Nat.succ_ne_zero 2) hzero
    · rw [hP3dim] at hzero
      exact (Nat.succ_ne_zero 1) hzero
    · rw [hP4dim] at hzero
      exact (Nat.succ_ne_zero 0) hzero
  have hmzero5 : P (4 + 1) = ⊥ := by
    have h45 : (4 : ℕ) + 1 = 5 := rfl
    rw [h45]
    exact hP5bot
  have hLI : LinearIndependent K (fun i : Fin 4 => aPow a (i.val + 1)) :=
    aPow_linearIndependent (K := K) (A := A) hcodim ha 4 (by norm_num)
      hmzero5 hPne
  -- Decompose `t ∈ C² = K a² ⊕ C³ = K a² + K a³ + K a⁴`.
  have ht2' : t ∈ P 2 := ht2
  rw [hrel 2 (Nat.le_succ 1)] at ht2'
  rcases Submodule.mem_sup.mp ht2' with ⟨u2, hu2, p3, hp3, ht_eq⟩
  rw [Submodule.mem_span_singleton] at hu2
  obtain ⟨c0, hu2_eq⟩ := hu2
  have hp3' : p3 ∈ P 3 := hp3
  rw [hrel 3 (by norm_num : 1 ≤ 3)] at hp3'
  rcases Submodule.mem_sup.mp hp3' with ⟨u3, hu3, p4, hp4, hp3_eq⟩
  rw [Submodule.mem_span_singleton] at hu3
  obtain ⟨c1, hu3_eq⟩ := hu3
  have hp4' : p4 ∈ P 4 := hp4
  rw [hrel 4 (by norm_num : 1 ≤ 4)] at hp4'
  rw [hP5bot] at hp4'
  rcases Submodule.mem_sup.mp hp4' with ⟨u4, hu4, z0, hz0, hp4_eq⟩
  have hz0zero : z0 = 0 := (Submodule.mem_bot K).mp hz0
  rw [hz0zero, add_zero] at hp4_eq
  rw [Submodule.mem_span_singleton] at hu4
  obtain ⟨c2, hu4_eq⟩ := hu4
  have hp4_final : p4 = c2 • aPow a 4 := hp4_eq.symm.trans hu4_eq.symm
  have hp3_final : p3 = c1 • aPow a 3 + c2 • aPow a 4 := by
    rw [← hp3_eq, ← hu3_eq, hp4_final]
  have ht_decomp : t = c0 • aPow a 2 + (c1 • aPow a 3 + c2 • aPow a 4) := by
    rw [← ht_eq, ← hu2_eq, ← hp3_final]
  -- Evaluate at `a`.
  have ha2a : aPow a 2 * a = aPow a 3 :=
    (aPow_succ_eq_mul_right a (k := 2) (by norm_num : 1 ≤ 2)).symm
  have ha3a : aPow a 3 * a = aPow a 4 :=
    (aPow_succ_eq_mul_right a (k := 3) (by norm_num : 1 ≤ 3)).symm
  have ha5zero : aPow a 5 = 0 :=
    aPow_eq_zero_of_pow_eq_bot (K := K) (A := A) hP5bot
      (by norm_num : 5 ≤ 5)
  have ha4a : aPow a 4 * a = 0 := by
    have h := (aPow_succ_eq_mul_right a (k := 4)
      (by norm_num : 1 ≤ 4)).symm
    rw [h, ha5zero]
  have hta : t * a = c0 • aPow a 3 + c1 • aPow a 4 := by
    rw [ht_decomp, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, ha2a, ha3a, ha4a, smul_zero, add_zero]
  have hta0 : c0 • aPow a 3 + c1 • aPow a 4 = 0 := by
    rw [← hta]
    exact htann.1 a
  -- Extract `c0 = c1 = 0` from linear independence.
  let g : Fin 4 → K := ![0, 0, c0, c1]
  have hsum_g : ∑ i : Fin 4, g i • aPow a (i.val + 1) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_smul, zero_add,
      Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, one_add_one_eq_two]
    exact hta0
  have hc0 : c0 = 0 := by
    have h := (Fintype.linearIndependent_iff.mp hLI) g hsum_g 2
    simpa only [g, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h
  have hc1 : c1 = 0 := by
    have h := (Fintype.linearIndependent_iff.mp hLI) g hsum_g 3
    simpa only [g, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] using h
  have ht4 : t = c2 • aPow a 4 := by
    simpa only [hc0, hc1, zero_smul, zero_add] using ht_decomp
  refine ⟨c2 • a, aPow a 3, ?_⟩
  rw [smul_mul_assoc, ← aPow_succ_eq_mul_left a (k := 3) (by norm_num : 1 ≤ 3)]
  exact ht4.symm

end DimTwoThree


section MainR4

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- **Item (iii) of `lem:nilpotent-corners` for `r = 4`.**  If `C` is a
four-dimensional nilpotent nonunital associative `K`-algebra with `C² ≠ 0`,
then every element of `Ann(C) ∩ C²` is a single product `x * y`. -/
theorem nilpotent_corners_r4 [FiniteDimensional K A]
    (hnil : IsNilpotentAlg (K := K) (A := A))
    (hdim : Module.finrank K A = 4)
    (hsq : powSubmodule (K := K) (A := A) 2 ≠ ⊥)
    {t : A} (htann : t ∈ ann (K := K) (A := A))
    (ht2 : t ∈ powSubmodule (K := K) (A := A) 2) :
    IsSingleProduct (A := A) t := by
  classical
  let f : ℕ := Module.finrank K ↥(powSubmodule (K := K) (A := A) 2)
  have hpos : 0 < f := by
    apply Nat.pos_of_ne_zero
    intro h0
    apply hsq
    exact (Submodule.finrank_eq_zero
      (S := powSubmodule (K := K) (A := A) 2)).mp h0
  have htop_fin : Module.finrank K ↥(⊤ : Submodule K A) = 4 := by
    rw [(Submodule.topEquiv (R := K) (M := A)).finrank_eq]
    exact hdim
  have hle3 : f ≤ 3 := by
    have hne_top : powSubmodule (K := K) (A := A) 2 ≠ ⊤ :=
      powSubmodule_two_ne_top_of_finrank_pos (K := K) (A := A) hnil
        (by rw [hdim]; norm_num)
    have hlt : Module.finrank K ↥(powSubmodule (K := K) (A := A) 2) <
        Module.finrank K ↥(⊤ : Submodule K A) :=
      Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
    rw [htop_fin] at hlt
    exact Nat.le_of_lt_succ hlt
  rcases Nat.lt_or_ge f 2 with hlt2 | hge2
  · have hf1 : Module.finrank K (powSubmodule (K := K) (A := A) 2) = 1 :=
      le_antisymm (Nat.le_of_lt_succ hlt2) (Nat.succ_le_of_lt hpos)
    exact singleProduct_of_mem_pow_two_of_finrank_eq_one (K := K) (A := A)
      hf1 ht2
  · rcases Nat.lt_or_ge f 3 with hlt3 | hge3
    · have hf2 : Module.finrank K (powSubmodule (K := K) (A := A) 2) = 2 :=
        le_antisymm (Nat.le_of_lt_succ hlt3) hge2
      by_cases h3 : powSubmodule (K := K) (A := A) 3 = ⊥
      · exact singleProduct_of_mem_pow_two_of_finrank_two_eq_two_three_eq_bot
          (K := K) (A := A) hdim hf2 h3 ht2
      · exact singleProduct_of_mem_ann_of_finrank_two_eq_two_three_ne_bot
          (K := K) (A := A) hnil hf2 h3 htann ht2
    · have hf3 : Module.finrank K (powSubmodule (K := K) (A := A) 2) = 3 :=
        le_antisymm hle3 hge3
      exact singleProduct_of_mem_ann_of_finrank_two_eq_three (K := K) (A := A)
        hnil hdim hf3 htann ht2

/-- Submodule-intersection form of `nilpotent_corners_r4`. -/
theorem nilpotent_corners_r4_mem [FiniteDimensional K A]
    (hnil : IsNilpotentAlg (K := K) (A := A))
    (hdim : Module.finrank K A = 4)
    (hsq : powSubmodule (K := K) (A := A) 2 ≠ ⊥)
    {t : A} (ht : t ∈ ann (K := K) (A := A) ⊓
      powSubmodule (K := K) (A := A) 2) :
    IsSingleProduct (A := A) t := by
  rcases Submodule.mem_inf.mp ht with ⟨htann, ht2⟩
  exact nilpotent_corners_r4 (K := K) (A := A) hnil hdim hsq htann ht2

end MainR4


section SubalgebraWrapper

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- A nonunital subalgebra of a finite-dimensional algebra is finite-dimensional. -/
lemma finiteDimensional_nonUnitalSubalgebra [FiniteDimensional K A]
    (C : NonUnitalSubalgebra K A) : FiniteDimensional K C :=
  FiniteDimensional.finiteDimensional_submodule C.toSubmodule

/-- `nilpotent_corners_r4` for a `NonUnitalSubalgebra`, supplying the
finite-dimensionality instance of the subtype automatically. -/
theorem nilpotent_corners_r4_subalgebra [FiniteDimensional K A]
    (C : NonUnitalSubalgebra K A)
    (hnil : IsNilpotentAlg (K := K) (A := C))
    (hdim : Module.finrank K C = 4)
    (hsq : powSubmodule (K := K) (A := C) 2 ≠ ⊥)
    {t : C} (htann : t ∈ ann (K := K) (A := C))
    (ht2 : t ∈ powSubmodule (K := K) (A := C) 2) :
    IsSingleProduct (A := C) t := by
  letI : FiniteDimensional K C :=
    FiniteDimensional.finiteDimensional_submodule C.toSubmodule
  exact nilpotent_corners_r4 (K := K) (A := C) hnil hdim hsq htann ht2

/-- A single product in a nonunital subalgebra is a single product in the
ambient algebra. -/
lemma IsSingleProduct.subalgebra_val {C : NonUnitalSubalgebra K A} {t : C}
    (h : IsSingleProduct (A := C) t) :
    ∃ x y : A, x * y = (t : A) := by
  rcases h with ⟨x, y, hxy⟩
  refine ⟨(x : A), (y : A), ?_⟩
  rw [← congrArg Subtype.val hxy]
  rfl

/-- The image of the square of a nonunital subalgebra under the subtype map
is the span of products of ambient elements from the subalgebra. -/
lemma map_powSubmodule_two_subtype (C : NonUnitalSubalgebra K A) :
    Submodule.map C.toSubmodule.subtype
        (powSubmodule (K := K) (A := C) 2) =
      Submodule.span K {t : A | ∃ c d : C, (c : A) * (d : A) = t} := by
  rw [powSubmodule_two_eq_span_mul, Submodule.map_span]
  congr 1
  ext t
  constructor
  · rintro ⟨x, ⟨y, z, rfl⟩, rfl⟩
    exact ⟨y, z, rfl⟩
  · rintro ⟨y, z, rfl⟩
    exact ⟨y * z, ⟨y, z, rfl⟩, rfl⟩

/-- Membership-set form of `map_powSubmodule_two_subtype`. -/
lemma map_powSubmodule_two_subtype_eq_span_mem (C : NonUnitalSubalgebra K A) :
    Submodule.map C.toSubmodule.subtype
        (powSubmodule (K := K) (A := C) 2) =
      Submodule.span K {t : A | ∃ c ∈ C, ∃ d ∈ C, c * d = t} := by
  rw [map_powSubmodule_two_subtype]
  congr 1
  ext t
  constructor
  · rintro ⟨c, d, rfl⟩
    exact ⟨(c : A), c.2, (d : A), d.2, rfl⟩
  · rintro ⟨c, hc, d, hd, rfl⟩
    exact ⟨⟨c, hc⟩, ⟨d, hd⟩, rfl⟩

/-- Membership in the annihilator of a nonunital subalgebra, in ambient
coordinates. -/
lemma mem_ann_subalgebra_iff {C : NonUnitalSubalgebra K A} (t : C) :
    t ∈ ann (K := K) (A := C) ↔
      (∀ y : C, (t : A) * (y : A) = 0) ∧
      (∀ y : C, (y : A) * (t : A) = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro y
      exact congrArg Subtype.val (h1 y)
    · intro y
      exact congrArg Subtype.val (h2 y)
  · rintro ⟨h1, h2⟩
    constructor
    · intro y
      apply Subtype.ext
      exact h1 y
    · intro y
      apply Subtype.ext
      exact h2 y

/-- Ambient version of `nilpotent_corners_r4_subalgebra`: if `t` lies in the
image of `C²` under the subtype map and annihilates `C` from both sides
ambiently, then `t` is a product of two ambient elements. -/
theorem singleProduct_ambient_of_mem_ann_of_mem_map_pow_two_subalgebra
    [FiniteDimensional K A] (C : NonUnitalSubalgebra K A)
    (hnil : IsNilpotentAlg (K := K) (A := C))
    (hdim : Module.finrank K C = 4)
    (hsq : powSubmodule (K := K) (A := C) 2 ≠ ⊥)
    {t : A} (htann : ∀ y : C, t * (y : A) = 0 ∧ (y : A) * t = 0)
    (ht2 : t ∈ Submodule.map C.toSubmodule.subtype
      (powSubmodule (K := K) (A := C) 2)) :
    ∃ x y : A, x * y = t := by
  rcases Submodule.mem_map.mp ht2 with ⟨u, hu2, hu_eq⟩
  change (u : A) = t at hu_eq
  have hann_u : u ∈ ann (K := K) (A := C) := by
    rw [mem_ann_subalgebra_iff]
    constructor
    · intro y
      have hval : (u : A) = t := hu_eq
      rw [hval]
      exact (htann y).1
    · intro y
      have hval : (u : A) = t := hu_eq
      rw [hval]
      exact (htann y).2
  have hprod := nilpotent_corners_r4_subalgebra (K := K) (A := A)
    C hnil hdim hsq hann_u hu2
  obtain ⟨x, y, hxy⟩ := hprod.subalgebra_val
  refine ⟨x, y, ?_⟩
  rw [hxy, hu_eq]

end SubalgebraWrapper

end Zpd.MinimalF.Corners
