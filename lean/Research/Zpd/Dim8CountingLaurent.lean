import Research.Zpd.Dim8Counting

/-!
# Laurent series over `F₂` and the counts `N_{F₂((u))}` and `N_{F₂((u,v))}`

We work with Mathlib's `LaurentSeries R = R⟦ℤ⟧` (Hahn series with integer
exponents).  In characteristic two, squaring a Hahn series doubles the
support and squares the coefficients: cross terms cancel in pairs.  This
gives the basis `{1, u}` of `F₂((u))` over its square subfield, and the basis
`{1, u, v, uv}` of `F₂((u,v))` over its square subfield.
-/

open scoped LinearAlgebra.Projectivization
open Module HahnSeries

set_option linter.unusedVariables false
set_option linter.style.haveILetI false

universe u v

namespace ZpdPaper
namespace Counting

noncomputable section

/-! ## Squaring in Hahn series of characteristic two -/

/-- A characteristic-two ring has the same characteristic as its Hahn series
ring (via the injective constant-series map). -/
instance hahnSeriesCharP {Γ R : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [CommSemiring R] {p : ℕ} [CharP R p] :
    CharP (HahnSeries Γ R) p :=
  charP_of_injective_ringHom (f := (HahnSeries.C : R →+* HahnSeries Γ R))
    (HahnSeries.single_injective (0 : Γ)) p

/-- Preimages of partially well-ordered subsets of `ℤ` under a strictly
monotone map are partially well-ordered. -/
lemma set_isPWO_preimage_of_strictMono {S : Set ℤ} (hS : S.IsPWO)
    {φ : ℤ → ℤ} (hφ : StrictMono φ) :
    {n : ℤ | φ n ∈ S}.IsPWO := by
  rw [Set.isPWO_iff_exists_monotone_subseq] at hS ⊢
  intro f hf
  obtain ⟨g, hg⟩ := hS (fun k => φ (f k)) (fun k => hf k)
  refine ⟨g, fun i j hij => ?_⟩
  have hle : φ (f (g i)) ≤ φ (f (g j)) := hg hij
  by_contra hnot
  have hlt : f (g j) < f (g i) := lt_of_not_ge hnot
  exact absurd (hφ hlt) (not_lt_of_ge hle)

/-- The half-series of a Hahn series with integer exponents: its coefficient
at `n` is the coefficient of the original series at `n + n + shift`. -/
def halfSeries {R : Type*} [Zero R] (x : HahnSeries ℤ R) (shift : ℤ) :
    HahnSeries ℤ R where
  coeff n := x.coeff (n + n + shift)
  isPWO_support' := by
    have hφ : StrictMono (fun n : ℤ => n + n + shift) := by
      intro a b hab
      linarith
    have h := set_isPWO_preimage_of_strictMono x.isPWO_support hφ
    simpa [Function.support, HahnSeries.support, Set.preimage] using h

@[simp] lemma halfSeries_coeff {R : Type*} [Zero R] (x : HahnSeries ℤ R)
    (shift : ℤ) (n : ℤ) :
    (halfSeries x shift).coeff n = x.coeff (n + n + shift) := rfl

/-- Sum over a swap-invariant antidiagonal equals the sum over its diagonal
fixed points, in `ZMod 2`. -/
lemma sum_antidiagonal_eq_diag {R : Type*} [CommRing R] [CharP R 2]
    (S : Set ℤ) (hS : S.IsPWO) (a : ℤ)
    (f : ℤ × ℤ → R)
    (hswap : ∀ p ∈ Finset.antidiagonal hS hS a, f p.swap = f p) :
    ∑ p ∈ Finset.antidiagonal hS hS a, f p =
      ∑ p ∈ (Finset.antidiagonal hS hS a).filter (fun p => p.1 = p.2), f p := by
  classical
  set T := Finset.antidiagonal hS hS a with hT
  have hsplit := Finset.sum_filter_add_sum_filter_not T (fun p => p.1 = p.2) f
  have hoff : ∑ p ∈ T.filter (fun p => ¬ p.1 = p.2), f p = 0 := by
    refine Finset.sum_involution (f := f)
      (s := T.filter (fun p => ¬ p.1 = p.2))
      (g := fun p _ => Prod.swap p) ?_ ?_ ?_ ?_
    · intro p hp
      have hpT : p ∈ T := (Finset.mem_filter.mp hp).1
      have hsw := hswap p hpT
      rw [hsw]
      exact CharTwo.add_self_eq_zero (f p)
    · intro p hp hfne
      have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      intro hswap_eq
      have h21 : p.2 = p.1 := by
        simpa [Prod.swap] using congrArg Prod.fst hswap_eq
      exact hpne h21.symm
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpT, hpne⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.swap_mem_antidiagonal.mpr hpT
      · intro h
        exact hpne h.symm
    · intro p hp
      rfl
  rw [← hsplit, hoff, add_zero]

/-- In a Hahn series over `ℤ` of characteristic two, the coefficient of
`x * x` at `n + n` is `(x.coeff n) ^ 2`. -/
theorem coeff_mul_self_add_self {R : Type*} [CommRing R] [CharP R 2]
    (x : HahnSeries ℤ R) (n : ℤ) :
    (x * x).coeff (n + n) = (x.coeff n) ^ 2 := by
  classical
  rw [HahnSeries.coeff_mul]
  have hswap : ∀ p ∈ Finset.antidiagonal x.isPWO_support x.isPWO_support (n + n),
      (fun p : ℤ × ℤ => x.coeff p.1 * x.coeff p.2) p.swap =
        (fun p : ℤ × ℤ => x.coeff p.1 * x.coeff p.2) p := by
    intro p hp
    simp only [Prod.swap, mul_comm]
  rw [sum_antidiagonal_eq_diag x.support x.isPWO_support (n + n)
    (fun p : ℤ × ℤ => x.coeff p.1 * x.coeff p.2) hswap]
  set D := (Finset.antidiagonal x.isPWO_support x.isPWO_support (n + n)).filter
    (fun p => p.1 = p.2) with hD
  have hsubset : D ⊆ {(n, n)} := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpT, hdiag⟩
    rcases Finset.mem_antidiagonal.mp hpT with ⟨-, -, hsum⟩
    have h1 : p.1 = n := by linarith
    have h2 : p.2 = n := by linarith
    exact Finset.mem_singleton.mpr (Prod.ext h1 h2)
  have hsingle : ∑ p ∈ D, x.coeff p.1 * x.coeff p.2 =
      x.coeff n * x.coeff n := by
    have h := Finset.sum_eq_single (s := D)
      (f := fun p : ℤ × ℤ => x.coeff p.1 * x.coeff p.2) (n, n) ?_ ?_
    · exact h
    · intro p hp hne
      exact absurd (hsubset hp) (by
        intro hmem
        exact hne (Finset.mem_singleton.mp hmem))
    · intro hnot
      have hnS : n ∉ x.support := by
        intro hmem
        apply hnot
        refine Finset.mem_filter.mpr ⟨?_, rfl⟩
        exact Finset.mem_antidiagonal.mpr ⟨hmem, hmem, rfl⟩
      have hzero : x.coeff n = 0 := by
        by_contra hc
        exact hnS ((HahnSeries.mem_support x n).mpr hc)
      change x.coeff n * x.coeff n = 0
      rw [hzero, zero_mul]
  rw [hsingle, sq]

/-- In a Hahn series over `ℤ` of characteristic two, the coefficient of
`x * x` at an odd exponent `n + n + 1` vanishes. -/
theorem coeff_mul_self_add_self_add_one {R : Type*} [CommRing R] [CharP R 2]
    (x : HahnSeries ℤ R) (n : ℤ) :
    (x * x).coeff (n + n + 1) = 0 := by
  classical
  rw [HahnSeries.coeff_mul]
  have hswap : ∀ p ∈ Finset.antidiagonal x.isPWO_support x.isPWO_support (n + n + 1),
      (fun p : ℤ × ℤ => x.coeff p.1 * x.coeff p.2) p.swap =
        (fun p : ℤ × ℤ => x.coeff p.1 * x.coeff p.2) p := by
    intro p hp
    simp only [Prod.swap, mul_comm]
  rw [sum_antidiagonal_eq_diag x.support x.isPWO_support (n + n + 1)
    (fun p : ℤ × ℤ => x.coeff p.1 * x.coeff p.2) hswap]
  have hempty : (Finset.antidiagonal x.isPWO_support x.isPWO_support
      (n + n + 1)).filter (fun p => p.1 = p.2) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpT, hdiag⟩
    rcases Finset.mem_antidiagonal.mp hpT with ⟨-, -, hsum⟩
    have hpar : (p.1 - n) + (p.1 - n) = 1 := by linarith
    have hcast : (((p.1 - n) + (p.1 - n) : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
      rw [hpar]
    have hzero : (((p.1 - n) : ℤ) : ZMod 2) + (((p.1 - n) : ℤ) : ZMod 2) = 0 :=
      CharTwo.add_self_eq_zero _
    have hcast' : (((p.1 - n) : ℤ) : ZMod 2) + (((p.1 - n) : ℤ) : ZMod 2) = 1 := by
      simpa [Int.cast_add] using hcast
    rw [hzero] at hcast'
    norm_num at hcast'
  rw [hempty, Finset.sum_empty]


/-! ## The field `F₂((u)) = LaurentSeries (ZMod 2)` -/

/-- Every integer is even or odd in the form `n + n` or `n + n + 1`. -/
lemma int_even_or_odd_form (m : ℤ) :
    (∃ n : ℤ, m = n + n) ∨ (∃ n : ℤ, m = n + n + 1) := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
  · left
    refine ⟨k, ?_⟩
    rw [hk, two_mul]
  · right
    refine ⟨k, ?_⟩
    rw [hk, two_mul]

/-- The element `u = T` of `F₂((u))`. -/
def laurentU : LaurentSeries (ZMod 2) := HahnSeries.single (1 : ℤ) (1 : ZMod 2)

/-- Multiplication by `u = single 1 1` shifts coefficients by one. -/
lemma laurentU_mul_coeff (z : LaurentSeries (ZMod 2)) (m : ℤ) :
    (laurentU * z).coeff m = z.coeff (m - 1) := by
  change (HahnSeries.single (1 : ℤ) (1 : ZMod 2) * z).coeff m = z.coeff (m - 1)
  have h := HahnSeries.coeff_single_mul_add (r := (1 : ZMod 2)) (x := z)
    (a := m - 1) (b := (1 : ℤ))
  have h' : (m - 1) + (1 : ℤ) = m := by ring
  rw [← h', h, one_mul]
  have hm : m - 1 + (1 : ℤ) - 1 = m - 1 := by ring
  rw [hm]

/-- Multiplication on the right by `u = single 1 1` shifts coefficients by one. -/
lemma mul_laurentU_coeff (x : LaurentSeries (ZMod 2)) (m : ℤ) :
    (x * laurentU).coeff m = x.coeff (m - 1) := by
  change (x * HahnSeries.single (1 : ℤ) (1 : ZMod 2)).coeff m = x.coeff (m - 1)
  have h := HahnSeries.coeff_mul_single_add (r := (1 : ZMod 2)) (x := x)
    (a := m - 1) (b := (1 : ℤ))
  have h' : (m - 1) + (1 : ℤ) = m := by ring
  rw [← h', h, mul_one]
  have hm : m - 1 + (1 : ℤ) - 1 = m - 1 := by ring
  rw [hm]

/-- Odd coefficients of a square in `F₂((u))` vanish. -/
lemma laurent_mem_sqSubfield_odd_coeff_eq_zero
    {x : LaurentSeries (ZMod 2)} (hx : x ∈ sqSubfield (LaurentSeries (ZMod 2)))
    (n : ℤ) : x.coeff (n + n + 1) = 0 := by
  rw [mem_sqSubfield, isSquare_iff_exists_sq] at hx
  obtain ⟨z, hz⟩ := hx
  rw [hz, sq]
  exact coeff_mul_self_add_self_add_one z n

/-- Every element of `F₂((u))` is the sum of a square and `u` times a square. -/
lemma laurent_decomp (x : LaurentSeries (ZMod 2)) :
    x = halfSeries x 0 * halfSeries x 0 +
      laurentU * (halfSeries x 1 * halfSeries x 1) := by
  ext m
  rcases int_even_or_odd_form m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [HahnSeries.coeff_add, coeff_mul_self_add_self, laurentU_mul_coeff]
    have hodd : (n + n) - 1 = (n - 1) + (n - 1) + 1 := by ring
    rw [hodd, coeff_mul_self_add_self_add_one]
    simp only [halfSeries_coeff, add_zero, zmod2_sq, add_zero]
  · rw [HahnSeries.coeff_add, coeff_mul_self_add_self_add_one, laurentU_mul_coeff]
    have heven : (n + n + 1) - 1 = n + n := by ring
    rw [heven, coeff_mul_self_add_self]
    simp only [halfSeries_coeff, zmod2_sq, zero_add]

/-- `1` and `u` are linearly independent over the square subfield of
`F₂((u))`. -/
lemma laurent_sq_basis_independent
    (a b : sqSubfield (LaurentSeries (ZMod 2)))
    (h : a.1 + b.1 * laurentU = 0) : a = 0 ∧ b = 0 := by
  classical
  have ha_odd : ∀ n : ℤ, a.1.coeff (n + n + 1) = 0 :=
    fun n => laurent_mem_sqSubfield_odd_coeff_eq_zero a.2 n
  have hb_odd : ∀ n : ℤ, b.1.coeff (n + n + 1) = 0 :=
    fun n => laurent_mem_sqSubfield_odd_coeff_eq_zero b.2 n
  have ha_even : ∀ n : ℤ, a.1.coeff (n + n) = 0 := by
    intro n
    have hcoeff := congrArg (fun z : LaurentSeries (ZMod 2) => z.coeff (n + n)) h
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at hcoeff
    have hbpart : (b.1 * laurentU).coeff (n + n) = 0 := by
      rw [mul_laurentU_coeff]
      have hodd : (n + n) - 1 = (n - 1) + (n - 1) + 1 := by ring
      rw [hodd, hb_odd (n - 1)]
    rw [hbpart, add_zero] at hcoeff
    exact hcoeff
  have hb_even : ∀ n : ℤ, b.1.coeff (n + n) = 0 := by
    intro n
    have hcoeff := congrArg (fun z : LaurentSeries (ZMod 2) => z.coeff (n + n + 1)) h
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at hcoeff
    have hapart : a.1.coeff (n + n + 1) = 0 := ha_odd n
    have hbpart : (b.1 * laurentU).coeff (n + n + 1) = b.1.coeff (n + n) := by
      rw [mul_laurentU_coeff]
      have heven : (n + n + 1) - 1 = n + n := by ring
      rw [heven]
    rw [hapart, hbpart, zero_add] at hcoeff
    exact hcoeff
  have hzero : ∀ x : LaurentSeries (ZMod 2), (∀ n : ℤ, x.coeff (n + n) = 0) →
      (∀ n : ℤ, x.coeff (n + n + 1) = 0) → x = 0 := by
    intro x hx_even hx_odd
    ext m
    rcases int_even_or_odd_form m with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [hx_even n, HahnSeries.coeff_zero]
    · rw [hx_odd n, HahnSeries.coeff_zero]
  have ha0 : a.1 = 0 := hzero a.1 ha_even ha_odd
  have hb0 : b.1 = 0 := hzero b.1 hb_even hb_odd
  exact ⟨Subtype.ext ha0, Subtype.ext hb0⟩

/-- `F₂((u))` has `F²`-dimension two. -/
theorem finrank_sqSubfield_laurentSeries_zmod2 :
    Module.finrank (sqSubfield (LaurentSeries (ZMod 2)))
      (LaurentSeries (ZMod 2)) = 2 := by
  classical
  let F := LaurentSeries (ZMod 2)
  let K := sqSubfield F
  let u : F := laurentU
  let lin : (Fin 2 → K) →ₗ[K] F :=
  { toFun := fun c => (c 0).1 + (c 1).1 * u
    map_add' := by
      intro c d
      change ((c 0).1 + (d 0).1) + ((c 1).1 + (d 1).1) * u =
        ((c 0).1 + (c 1).1 * u) + ((d 0).1 + (d 1).1 * u)
      ring
    map_smul' := by
      intro t c
      change (t * c 0).1 + (t * c 1).1 * u =
        t.1 * ((c 0).1 + (c 1).1 * u)
      simp only [Subfield.coe_mul]
      ring }
  have hlinj : Function.Injective lin := by
    intro c d hcd
    have hdiff : lin (c - d) = 0 := by
      rw [map_sub, hcd, sub_self]
    have hval : ((c - d) 0).1 + ((c - d) 1).1 * u = 0 := hdiff
    obtain ⟨h0, h1⟩ := laurent_sq_basis_independent ((c - d) 0) ((c - d) 1) hval
    funext i
    fin_cases i
    · have h0' : c 0 - d 0 = 0 := by
        simpa only [Pi.sub_apply] using h0
      exact sub_eq_zero.mp h0'
    · have h1' : c 1 - d 1 = 0 := by
        simpa only [Pi.sub_apply] using h1
      exact sub_eq_zero.mp h1'
  have hsurj : Function.Surjective lin := by
    intro x
    let e : F := halfSeries x 0
    let o : F := halfSeries x 1
    have he_mem : e * e ∈ K := by
      rw [mem_sqSubfield, isSquare_iff_exists_sq]
      exact ⟨e, by rw [sq]⟩
    have ho_mem : o * o ∈ K := by
      rw [mem_sqSubfield, isSquare_iff_exists_sq]
      exact ⟨o, by rw [sq]⟩
    refine ⟨![⟨e * e, he_mem⟩, ⟨o * o, ho_mem⟩], ?_⟩
    change (e * e) + (o * o) * u = x
    rw [mul_comm (o * o) u]
    exact (laurent_decomp x).symm
  let e : (Fin 2 → K) ≃ₗ[K] F := LinearEquiv.ofBijective lin ⟨hlinj, hsurj⟩
  have hrank := e.finrank_eq
  have hKrank : Module.finrank K (Fin 2 → K) = 2 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hKrank] at hrank
  exact hrank.symm

/-- `N_{F₂((u))} = 1`. -/
theorem NFAll_laurentSeries_zmod2 : NFAll (LaurentSeries (ZMod 2)) = 1 := by
  rw [NFAll_eq_NF, NF_eq_one_of_finrank_eq_two]
  exact finrank_sqSubfield_laurentSeries_zmod2


/-! ## Helper construction: extending coefficients from even exponents -/

/-- Given a Hahn series `y` and coefficients `f n`, build the Hahn series whose
coefficient at `n + n` is `f n` and whose coefficient at odd exponents is zero.
The support hypothesis `hf` ensures the support is contained in the image of
`y.support` under `n ↦ n + n`, hence partially well-ordered. -/
noncomputable def evenExtend {R : Type*} [Zero R] (y : HahnSeries ℤ R) (f : ℤ → R)
    (hf : ∀ n : ℤ, f n ≠ 0 → y.coeff n ≠ 0) : HahnSeries ℤ R := by
  classical
  refine ⟨fun m => if h : ∃ n : ℤ, m = n + n then f h.choose else 0, ?_⟩
  have hsub : Function.support (fun m : ℤ =>
      if h : ∃ n : ℤ, m = n + n then f h.choose else 0) ⊆
      (fun n : ℤ => n + n) '' y.support := by
    intro m hm
    have hm' : (if h : ∃ n : ℤ, m = n + n then f h.choose else 0) ≠ 0 := hm
    by_cases h : ∃ n : ℤ, m = n + n
    · rw [dif_pos h] at hm'
      exact ⟨h.choose, (HahnSeries.mem_support y h.choose).mpr (hf h.choose hm'),
        h.choose_spec.symm⟩
    · rw [dif_neg h] at hm'
      exact absurd rfl hm'
  have hPWO := y.isPWO_support.image_of_monotone
    (f := fun n : ℤ => n + n) (by intro a b hab; linarith)
  exact hPWO.mono (by simpa [HahnSeries.support] using hsub)

lemma evenExtend_coeff_add_self {R : Type*} [Zero R] (y : HahnSeries ℤ R)
    (f : ℤ → R) (hf : ∀ n : ℤ, f n ≠ 0 → y.coeff n ≠ 0) (n : ℤ) :
    (evenExtend y f hf).coeff (n + n) = f n := by
  classical
  have h : ∃ k : ℤ, n + n = k + k := ⟨n, rfl⟩
  have hc : h.choose = n := by
    have hs := h.choose_spec
    linarith
  change (if h' : ∃ k : ℤ, n + n = k + k then f h'.choose else 0) = f n
  rw [dif_pos h, hc]

/-- No integer is simultaneously of the form `n + n + 1` and `k + k`. -/
lemma int_not_add_self_add_one_eq_add_self (n k : ℤ) :
    n + n + 1 ≠ k + k := by
  intro h
  have hsub : (n - k) + (n - k) + 1 = 0 := by linarith
  have hcast : ((((n - k) : ℤ) : ZMod 2) + (((n - k) : ℤ) : ZMod 2) + 1) = 0 := by
    have hc := congrArg (fun z : ℤ => (z : ZMod 2)) hsub
    simpa only [Int.cast_add, Int.cast_one, Int.cast_zero] using hc
  have hzero : (((n - k : ℤ) : ZMod 2) + ((n - k : ℤ) : ZMod 2)) = 0 :=
    CharTwo.add_self_eq_zero _
  rw [hzero, zero_add] at hcast
  norm_num at hcast

lemma evenExtend_coeff_add_self_add_one {R : Type*} [Zero R] (y : HahnSeries ℤ R)
    (f : ℤ → R) (hf : ∀ n : ℤ, f n ≠ 0 → y.coeff n ≠ 0) (n : ℤ) :
    (evenExtend y f hf).coeff (n + n + 1) = 0 := by
  classical
  have hno : ¬ ∃ k : ℤ, n + n + 1 = k + k := by
    rintro ⟨k, hk⟩
    exact int_not_add_self_add_one_eq_add_self n k hk
  change (if h' : ∃ k : ℤ, n + n + 1 = k + k then f h'.choose else 0) = 0
  rw [dif_neg hno]

/-! ## Squares in the two-variable Laurent series field -/

/-- Characterization of the square subfield of `F₂((u,v)) = K((v))`, where
`K = F₂((u))`: an element is a square iff all odd `v`-coefficients vanish and
all even `v`-coefficients are squares in `K`. -/
theorem mem_sqSubfield_laurent2_iff
    (x : LaurentSeries (LaurentSeries (ZMod 2))) :
    x ∈ sqSubfield (LaurentSeries (LaurentSeries (ZMod 2))) ↔
      (∀ n : ℤ, x.coeff (n + n + 1) = 0) ∧
      (∀ n : ℤ, x.coeff (n + n) ∈ sqSubfield (LaurentSeries (ZMod 2))) := by
  classical
  let K := LaurentSeries (ZMod 2)
  constructor
  · intro hx
    rw [mem_sqSubfield, isSquare_iff_exists_sq] at hx
    obtain ⟨z, hz⟩ := hx
    constructor
    · intro n
      rw [hz, sq]
      exact coeff_mul_self_add_self_add_one z n
    · intro n
      rw [hz, sq, coeff_mul_self_add_self]
      rw [mem_sqSubfield, isSquare_iff_exists_sq]
      exact ⟨z.coeff n, rfl⟩
  · rintro ⟨hodd, heven⟩
    have hroot : ∀ n : ℤ, ∃ s : K, s ^ 2 = x.coeff (n + n) := by
      intro n
      have hmem := heven n
      rw [mem_sqSubfield, isSquare_iff_exists_sq] at hmem
      obtain ⟨s, hs⟩ := hmem
      exact ⟨s, hs.symm⟩
    let f : ℤ → K := fun n => Classical.choose (hroot n)
    have hf_spec : ∀ n : ℤ, f n ^ 2 = x.coeff (n + n) :=
      fun n => Classical.choose_spec (hroot n)
    let y : HahnSeries ℤ K :=
      { coeff := fun n => f n
        isPWO_support' := by
          have hsub : Function.support f ⊆ {n : ℤ | n + n ∈ x.support} := by
            intro n hn
            have hfn : f n ≠ 0 := hn
            have hx : x.coeff (n + n) ≠ 0 := by
              intro h0
              have hsqzero : f n ^ 2 = 0 := by rw [hf_spec n, h0]
              have hz : f n * f n = 0 := by simpa [sq] using hsqzero
              rcases mul_eq_zero.mp hz with h | h
              · exact hfn h
              · exact hfn h
            exact (HahnSeries.mem_support x (n + n)).mpr hx
          have hpre := set_isPWO_preimage_of_strictMono x.isPWO_support
            (φ := fun n : ℤ => n + n) (by intro a b hab; linarith)
          exact hpre.mono (by simpa [Function.support, HahnSeries.support] using hsub) }
    have hy : y * y = x := by
      apply HahnSeries.ext
      funext m
      rcases int_even_or_odd_form m with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · rw [coeff_mul_self_add_self]
        exact hf_spec n
      · rw [coeff_mul_self_add_self_add_one, hodd n]
    rw [mem_sqSubfield, isSquare_iff_exists_sq]
    exact ⟨y, by rw [sq]; exact hy.symm⟩


/-! ## The two-variable Laurent series field `F₂((u,v)) = K((v))` -/


/-- Every element of `K = F₂((u))` is the sum of an element of the square
subfield and an element of the square subfield times `u`. -/
lemma exists_laurentU_sq_decomp (c : LaurentSeries (ZMod 2)) :
    ∃ a b : sqSubfield (LaurentSeries (ZMod 2)),
      c = a.1 + b.1 * laurentU := by
  let K := LaurentSeries (ZMod 2)
  let e := halfSeries c 0
  let o := halfSeries c 1
  have he : e * e ∈ sqSubfield K := by
    rw [mem_sqSubfield, isSquare_iff_exists_sq]
    exact ⟨e, by rw [sq]⟩
  have ho : o * o ∈ sqSubfield K := by
    rw [mem_sqSubfield, isSquare_iff_exists_sq]
    exact ⟨o, by rw [sq]⟩
  refine ⟨⟨e * e, he⟩, ⟨o * o, ho⟩, ?_⟩
  rw [laurent_decomp c, mul_comm (laurentU : K) (o * o)]

/-- Inner and outer indeterminates of `F₂((u,v)) = K((v))`. -/
def laurentInnerU : LaurentSeries (LaurentSeries (ZMod 2)) :=
  HahnSeries.C (laurentU : LaurentSeries (ZMod 2))

/-- The outer indeterminate `v = single 1 1` of `F₂((u,v)) = K((v))`. -/
def laurentOuterU : LaurentSeries (LaurentSeries (ZMod 2)) :=
  HahnSeries.single (1 : ℤ) (1 : LaurentSeries (ZMod 2))

lemma laurentInnerU_mul_coeff (z : LaurentSeries (LaurentSeries (ZMod 2)))
    (m : ℤ) :
    (laurentInnerU * z).coeff m =
      (laurentU : LaurentSeries (ZMod 2)) * z.coeff m := by
  change (HahnSeries.single (0 : ℤ) (laurentU : LaurentSeries (ZMod 2)) * z).coeff m =
    (laurentU : LaurentSeries (ZMod 2)) * z.coeff m
  have h := HahnSeries.coeff_single_mul_add (r := (laurentU : LaurentSeries (ZMod 2)))
    (x := z) (a := m) (b := (0 : ℤ))
  have hm : m + (0 : ℤ) = m := by ring
  rw [← hm, h, hm]

lemma laurentOuterU_mul_coeff (z : LaurentSeries (LaurentSeries (ZMod 2)))
    (m : ℤ) :
    (laurentOuterU * z).coeff m = z.coeff (m - 1) := by
  change (HahnSeries.single (1 : ℤ) (1 : LaurentSeries (ZMod 2)) * z).coeff m =
    z.coeff (m - 1)
  have h := HahnSeries.coeff_single_mul_add
    (r := (1 : LaurentSeries (ZMod 2))) (x := z) (a := m - 1) (b := (1 : ℤ))
  have h' : (m - 1) + (1 : ℤ) = m := by ring
  rw [← h', h, one_mul]
  have hm : m - 1 + (1 : ℤ) - 1 = m - 1 := by ring
  rw [hm]

lemma mul_laurentOuterU_coeff (z : LaurentSeries (LaurentSeries (ZMod 2)))
    (m : ℤ) :
    (z * laurentOuterU).coeff m = z.coeff (m - 1) := by
  rw [mul_comm z laurentOuterU, laurentOuterU_mul_coeff]

lemma mul_laurentInnerU_coeff (z : LaurentSeries (LaurentSeries (ZMod 2)))
    (m : ℤ) :
    (z * laurentInnerU).coeff m =
      (laurentU : LaurentSeries (ZMod 2)) * z.coeff m := by
  rw [mul_comm z laurentInnerU, laurentInnerU_mul_coeff]

lemma mul_innerU_outerU_coeff (z : LaurentSeries (LaurentSeries (ZMod 2)))
    (m : ℤ) :
    (z * (laurentInnerU * laurentOuterU)).coeff m =
      (laurentU : LaurentSeries (ZMod 2)) * z.coeff (m - 1) := by
  have h1 : z * (laurentInnerU * laurentOuterU) =
      laurentInnerU * (laurentOuterU * z) := by ring
  rw [h1, laurentInnerU_mul_coeff, laurentOuterU_mul_coeff]

/-- Every element of `F₂((u,v)) = K((v))` is a combination of `1`, `u`, `v`
and `uv` with coefficients in the square subfield. -/
theorem exists_laurent2_sq_decomp
    (x : LaurentSeries (LaurentSeries (ZMod 2))) :
    ∃ A B C D : sqSubfield (LaurentSeries (LaurentSeries (ZMod 2))),
      x = A.1 + B.1 * laurentInnerU + C.1 * laurentOuterU +
            D.1 * (laurentInnerU * laurentOuterU) := by
  classical
  let K := LaurentSeries (ZMod 2)
  let L := LaurentSeries K
  let decFst : K → K := fun c =>
    if hc : c = 0 then 0
    else (Classical.choose (exists_laurentU_sq_decomp c)).1
  let decSnd : K → K := fun c =>
    if hc : c = 0 then 0
    else (Classical.choose (Classical.choose_spec (exists_laurentU_sq_decomp c))).1
  have decFst_mem : ∀ c : K, decFst c ∈ sqSubfield K := by
    intro c
    by_cases hc : c = 0
    · unfold decFst
      rw [dif_pos hc]
      exact (sqSubfield K).zero_mem
    · unfold decFst
      rw [dif_neg hc]
      exact (Classical.choose (exists_laurentU_sq_decomp c)).2
  have decSnd_mem : ∀ c : K, decSnd c ∈ sqSubfield K := by
    intro c
    by_cases hc : c = 0
    · unfold decSnd
      rw [dif_pos hc]
      exact (sqSubfield K).zero_mem
    · unfold decSnd
      rw [dif_neg hc]
      exact (Classical.choose
        (Classical.choose_spec (exists_laurentU_sq_decomp c))).2
  have dec_spec : ∀ c : K, c = decFst c + decSnd c * laurentU := by
    intro c
    by_cases hc : c = 0
    · unfold decFst decSnd
      rw [dif_pos hc, dif_pos hc, hc]
      simp only [ZeroMemClass.coe_zero, zero_mul, add_zero]
    · have hspec := Classical.choose_spec
        (Classical.choose_spec (exists_laurentU_sq_decomp c))
      unfold decFst decSnd
      rw [dif_neg hc, dif_neg hc]
      exact hspec
  let fA : ℤ → K := fun n => decFst (x.coeff (n + n))
  let fB : ℤ → K := fun n => decSnd (x.coeff (n + n))
  let fC : ℤ → K := fun n => decFst (x.coeff (n + n + 1))
  let fD : ℤ → K := fun n => decSnd (x.coeff (n + n + 1))
  let yE : HahnSeries ℤ K := halfSeries x 0
  let yO : HahnSeries ℤ K := halfSeries x 1
  have hfA : ∀ n : ℤ, fA n ≠ 0 → yE.coeff n ≠ 0 := by
    intro n hn hzero
    have hz : x.coeff (n + n) = 0 := by
      have h := hzero
      simp only [yE, halfSeries_coeff, add_zero] at h
      exact h
    have hdec : decFst (x.coeff (n + n)) = 0 := by
      unfold decFst
      rw [dif_pos hz]
    exact hn hdec
  have hfB : ∀ n : ℤ, fB n ≠ 0 → yE.coeff n ≠ 0 := by
    intro n hn hzero
    have hz : x.coeff (n + n) = 0 := by
      have h := hzero
      simp only [yE, halfSeries_coeff, add_zero] at h
      exact h
    have hdec : decSnd (x.coeff (n + n)) = 0 := by
      unfold decSnd
      rw [dif_pos hz]
    exact hn hdec
  have hfC : ∀ n : ℤ, fC n ≠ 0 → yO.coeff n ≠ 0 := by
    intro n hn hzero
    have hz : x.coeff (n + n + 1) = 0 := by
      have h := hzero
      simp only [yO, halfSeries_coeff] at h
      exact h
    have hdec : decFst (x.coeff (n + n + 1)) = 0 := by
      unfold decFst
      rw [dif_pos hz]
    exact hn hdec
  have hfD : ∀ n : ℤ, fD n ≠ 0 → yO.coeff n ≠ 0 := by
    intro n hn hzero
    have hz : x.coeff (n + n + 1) = 0 := by
      have h := hzero
      simp only [yO, halfSeries_coeff] at h
      exact h
    have hdec : decSnd (x.coeff (n + n + 1)) = 0 := by
      unfold decSnd
      rw [dif_pos hz]
    exact hn hdec
  let A : L := evenExtend yE fA hfA
  let B : L := evenExtend yE fB hfB
  let C : L := evenExtend yO fC hfC
  let D : L := evenExtend yO fD hfD
  have hA_odd : ∀ n : ℤ, A.coeff (n + n + 1) = 0 :=
    fun n => evenExtend_coeff_add_self_add_one yE fA hfA n
  have hB_odd : ∀ n : ℤ, B.coeff (n + n + 1) = 0 :=
    fun n => evenExtend_coeff_add_self_add_one yE fB hfB n
  have hC_odd : ∀ n : ℤ, C.coeff (n + n + 1) = 0 :=
    fun n => evenExtend_coeff_add_self_add_one yO fC hfC n
  have hD_odd : ∀ n : ℤ, D.coeff (n + n + 1) = 0 :=
    fun n => evenExtend_coeff_add_self_add_one yO fD hfD n
  have hA_even : ∀ n : ℤ, A.coeff (n + n) ∈ sqSubfield K := by
    intro n
    dsimp only [A]; rw [evenExtend_coeff_add_self yE fA hfA n]
    exact decFst_mem _
  have hB_even : ∀ n : ℤ, B.coeff (n + n) ∈ sqSubfield K := by
    intro n
    dsimp only [B]; rw [evenExtend_coeff_add_self yE fB hfB n]
    exact decSnd_mem _
  have hC_even : ∀ n : ℤ, C.coeff (n + n) ∈ sqSubfield K := by
    intro n
    dsimp only [C]; rw [evenExtend_coeff_add_self yO fC hfC n]
    exact decFst_mem _
  have hD_even : ∀ n : ℤ, D.coeff (n + n) ∈ sqSubfield K := by
    intro n
    dsimp only [D]; rw [evenExtend_coeff_add_self yO fD hfD n]
    exact decSnd_mem _
  have hA_mem : A ∈ sqSubfield L :=
    (mem_sqSubfield_laurent2_iff A).mpr ⟨hA_odd, hA_even⟩
  have hB_mem : B ∈ sqSubfield L :=
    (mem_sqSubfield_laurent2_iff B).mpr ⟨hB_odd, hB_even⟩
  have hC_mem : C ∈ sqSubfield L :=
    (mem_sqSubfield_laurent2_iff C).mpr ⟨hC_odd, hC_even⟩
  have hD_mem : D ∈ sqSubfield L :=
    (mem_sqSubfield_laurent2_iff D).mpr ⟨hD_odd, hD_even⟩
  refine ⟨⟨A, hA_mem⟩, ⟨B, hB_mem⟩, ⟨C, hC_mem⟩, ⟨D, hD_mem⟩, ?_⟩
  apply HahnSeries.ext
  funext m
  rcases int_even_or_odd_form m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have hAm : A.coeff (n + n) = fA n := by
      dsimp only [A]; rw [evenExtend_coeff_add_self yE fA hfA n]
    have hBm : B.coeff (n + n) = fB n := by
      dsimp only [B]; rw [evenExtend_coeff_add_self yE fB hfB n]
    have hCodd : C.coeff ((n + n) - 1) = 0 := by
      have hodd : (n + n) - 1 = (n - 1) + (n - 1) + 1 := by ring
      rw [hodd]
      exact hC_odd (n - 1)
    have hDodd : D.coeff ((n + n) - 1) = 0 := by
      have hodd : (n + n) - 1 = (n - 1) + (n - 1) + 1 := by ring
      rw [hodd]
      exact hD_odd (n - 1)
    simp only [HahnSeries.coeff_add, hAm, mul_laurentInnerU_coeff,
      hBm, mul_laurentOuterU_coeff, hCodd, mul_innerU_outerU_coeff,
      hDodd, mul_zero, add_zero]
    rw [dec_spec (x.coeff (n + n))]
    dsimp only [fA, fB]
    rw [mul_comm (laurentU : K) (decSnd (x.coeff (n + n)))]
  · have hAodd : A.coeff (n + n + 1) = 0 := hA_odd n
    have hBodd : B.coeff (n + n + 1) = 0 := hB_odd n
    have hCm : C.coeff (n + n) = fC n := by
      dsimp only [C]; rw [evenExtend_coeff_add_self yO fC hfC n]
    have hDm : D.coeff (n + n) = fD n := by
      dsimp only [D]; rw [evenExtend_coeff_add_self yO fD hfD n]
    have hm1 : (n + n + 1) - 1 = n + n := by ring
    simp only [HahnSeries.coeff_add, hAodd, mul_laurentInnerU_coeff,
      hBodd, mul_zero, zero_mul, mul_laurentOuterU_coeff,
      mul_innerU_outerU_coeff, hm1, hCm, hDm]
    rw [dec_spec (x.coeff (n + n + 1))]
    dsimp only [fC, fD]
    simp only [zero_add]
    rw [mul_comm (laurentU : K) (decSnd (x.coeff (n + n + 1)))]


/-- `1, u, v, uv` are linearly independent over the square subfield of
`F₂((u,v)) = K((v))`. -/
lemma laurent2_sq_basis_independent
    (A B C D : sqSubfield (LaurentSeries (LaurentSeries (ZMod 2))))
    (h : A.1 + B.1 * laurentInnerU + C.1 * laurentOuterU +
          D.1 * (laurentInnerU * laurentOuterU) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  classical
  let K := LaurentSeries (ZMod 2)
  let L := LaurentSeries K
  have hA := (mem_sqSubfield_laurent2_iff A.1).mp A.2
  have hB := (mem_sqSubfield_laurent2_iff B.1).mp B.2
  have hC := (mem_sqSubfield_laurent2_iff C.1).mp C.2
  have hD := (mem_sqSubfield_laurent2_iff D.1).mp D.2
  have hA_odd : ∀ n : ℤ, A.1.coeff (n + n + 1) = 0 := hA.1
  have hB_odd : ∀ n : ℤ, B.1.coeff (n + n + 1) = 0 := hB.1
  have hC_odd : ∀ n : ℤ, C.1.coeff (n + n + 1) = 0 := hC.1
  have hD_odd : ∀ n : ℤ, D.1.coeff (n + n + 1) = 0 := hD.1
  have hA_even : ∀ n : ℤ, A.1.coeff (n + n) ∈ sqSubfield K := hA.2
  have hB_even : ∀ n : ℤ, B.1.coeff (n + n) ∈ sqSubfield K := hB.2
  have hC_even : ∀ n : ℤ, C.1.coeff (n + n) ∈ sqSubfield K := hC.2
  have hD_even : ∀ n : ℤ, D.1.coeff (n + n) ∈ sqSubfield K := hD.2
  have hAB : ∀ n : ℤ,
      A.1.coeff (n + n) = 0 ∧ B.1.coeff (n + n) = 0 := by
    intro n
    have hc := congrArg (fun z : L => z.coeff (n + n)) h
    have hC0 : (C.1 * laurentOuterU).coeff (n + n) = 0 := by
      rw [mul_laurentOuterU_coeff]
      have hodd : (n + n) - 1 = (n - 1) + (n - 1) + 1 := by ring
      rw [hodd, hC_odd (n - 1)]
    have hD0 : (D.1 * (laurentInnerU * laurentOuterU)).coeff (n + n) = 0 := by
      rw [mul_innerU_outerU_coeff]
      have hodd : (n + n) - 1 = (n - 1) + (n - 1) + 1 := by ring
      rw [hodd, hD_odd (n - 1), mul_zero]
    simp only [HahnSeries.coeff_add, hC0, hD0, mul_laurentInnerU_coeff,
      add_zero] at hc
    rw [mul_comm (laurentU : K) (B.1.coeff (n + n))] at hc
    let a : sqSubfield K := ⟨A.1.coeff (n + n), hA_even n⟩
    let b : sqSubfield K := ⟨B.1.coeff (n + n), hB_even n⟩
    have hab : a.1 + b.1 * laurentU = 0 := hc
    have hzero := laurent_sq_basis_independent a b hab
    exact ⟨congrArg Subtype.val hzero.1, congrArg Subtype.val hzero.2⟩
  have hCD : ∀ n : ℤ,
      C.1.coeff (n + n) = 0 ∧ D.1.coeff (n + n) = 0 := by
    intro n
    have hc := congrArg (fun z : L => z.coeff (n + n + 1)) h
    have hm1 : (n + n + 1) - 1 = n + n := by ring
    have hA0 : (A.1 : L).coeff (n + n + 1) = 0 := hA_odd n
    have hB0 : (B.1 * laurentInnerU).coeff (n + n + 1) = 0 := by
      rw [mul_laurentInnerU_coeff, hB_odd n, mul_zero]
    simp only [HahnSeries.coeff_add, hA0, hB0, mul_laurentOuterU_coeff,
      mul_innerU_outerU_coeff, hm1, zero_add] at hc
    rw [mul_comm (laurentU : K) (D.1.coeff (n + n))] at hc
    let c : sqSubfield K := ⟨C.1.coeff (n + n), hC_even n⟩
    let d : sqSubfield K := ⟨D.1.coeff (n + n), hD_even n⟩
    have hcd : c.1 + d.1 * laurentU = 0 := hc
    have hzero := laurent_sq_basis_independent c d hcd
    exact ⟨congrArg Subtype.val hzero.1, congrArg Subtype.val hzero.2⟩
  have hzero_series : ∀ x : L,
      (∀ n : ℤ, x.coeff (n + n) = 0) →
      (∀ n : ℤ, x.coeff (n + n + 1) = 0) → x = 0 := by
    intro x hxe hxo
    apply HahnSeries.ext
    funext m
    rcases int_even_or_odd_form m with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [hxe n, HahnSeries.coeff_zero]
    · rw [hxo n, HahnSeries.coeff_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    apply hzero_series A.1
    · intro n
      exact (hAB n).1
    · exact hA_odd
  · apply Subtype.ext
    apply hzero_series B.1
    · intro n
      exact (hAB n).2
    · exact hB_odd
  · apply Subtype.ext
    apply hzero_series C.1
    · intro n
      exact (hCD n).1
    · exact hC_odd
  · apply Subtype.ext
    apply hzero_series D.1
    · intro n
      exact (hCD n).2
    · exact hD_odd

/-- `F₂((u,v)) = K((v))` has `F²`-dimension four. -/
theorem finrank_sqSubfield_laurent2 :
    Module.finrank
      (sqSubfield (LaurentSeries (LaurentSeries (ZMod 2))))
      (LaurentSeries (LaurentSeries (ZMod 2))) = 4 := by
  classical
  let K := sqSubfield (LaurentSeries (LaurentSeries (ZMod 2)))
  let L := LaurentSeries (LaurentSeries (ZMod 2))
  let lin : (Fin 4 → K) →ₗ[K] L :=
  { toFun := fun c => (c 0).1 + (c 1).1 * laurentInnerU +
        (c 2).1 * laurentOuterU + (c 3).1 * (laurentInnerU * laurentOuterU)
    map_add' := by
      intro c d
      change ((c 0).1 + (d 0).1) + ((c 1).1 + (d 1).1) * laurentInnerU +
          ((c 2).1 + (d 2).1) * laurentOuterU +
          ((c 3).1 + (d 3).1) * (laurentInnerU * laurentOuterU) =
        ((c 0).1 + (c 1).1 * laurentInnerU + (c 2).1 * laurentOuterU +
          (c 3).1 * (laurentInnerU * laurentOuterU)) +
        ((d 0).1 + (d 1).1 * laurentInnerU + (d 2).1 * laurentOuterU +
          (d 3).1 * (laurentInnerU * laurentOuterU))
      ring
    map_smul' := by
      intro t c
      change (t * c 0).1 + (t * c 1).1 * laurentInnerU +
          (t * c 2).1 * laurentOuterU +
          (t * c 3).1 * (laurentInnerU * laurentOuterU) =
        t.1 * ((c 0).1 + (c 1).1 * laurentInnerU +
          (c 2).1 * laurentOuterU +
          (c 3).1 * (laurentInnerU * laurentOuterU))
      simp only [Subfield.coe_mul]
      ring }
  have hlinj : Function.Injective lin := by
    intro c d hcd
    have hdiff : lin (c - d) = 0 := by
      rw [map_sub, hcd, sub_self]
    have hval : ((c - d) 0).1 + ((c - d) 1).1 * laurentInnerU +
        ((c - d) 2).1 * laurentOuterU +
        ((c - d) 3).1 * (laurentInnerU * laurentOuterU) = 0 := hdiff
    obtain ⟨h0, h1, h2, h3⟩ := laurent2_sq_basis_independent _ _ _ _ hval
    funext i
    fin_cases i
    · have h0' : c 0 - d 0 = 0 := by
        simpa only [Pi.sub_apply] using h0
      exact sub_eq_zero.mp h0'
    · have h1' : c 1 - d 1 = 0 := by
        simpa only [Pi.sub_apply] using h1
      exact sub_eq_zero.mp h1'
    · have h2' : c 2 - d 2 = 0 := by
        simpa only [Pi.sub_apply] using h2
      exact sub_eq_zero.mp h2'
    · have h3' : c 3 - d 3 = 0 := by
        simpa only [Pi.sub_apply] using h3
      exact sub_eq_zero.mp h3'
  have hsurj : Function.Surjective lin := by
    intro x
    obtain ⟨A, B, C, D, hx⟩ := exists_laurent2_sq_decomp x
    refine ⟨![A, B, C, D], ?_⟩
    change A.1 + B.1 * laurentInnerU + C.1 * laurentOuterU +
      D.1 * (laurentInnerU * laurentOuterU) = x
    exact hx.symm
  let e : (Fin 4 → K) ≃ₗ[K] L := LinearEquiv.ofBijective lin ⟨hlinj, hsurj⟩
  have hrank := e.finrank_eq
  have hKrank : Module.finrank K (Fin 4 → K) = 4 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hKrank] at hrank
  exact hrank.symm


/-! ## Cardinality of `F₂((u))` and `F₂((u,v))` -/

/-- The coefficient map injects Hahn series into functions on `ℤ`, giving an
upper bound on cardinality. -/
lemma card_laurentSeries_le_of_le_continuum (R : Type*) [Zero R]
    (hR : Cardinal.mk R ≤ Cardinal.continuum) :
    Cardinal.mk (LaurentSeries R) ≤ Cardinal.continuum := by
  have hcoeff : Function.Injective
      (fun x : LaurentSeries R => x.coeff) :=
    HahnSeries.coeff_injective
  have h1 : Cardinal.mk (LaurentSeries R) ≤ Cardinal.mk (ℤ → R) :=
    Cardinal.mk_le_of_injective hcoeff
  have h2 : Cardinal.mk (ℤ → R) ≤ Cardinal.continuum := by
    rw [Cardinal.mk_pi]
    calc Cardinal.prod (fun _ : ℤ => Cardinal.mk R)
        ≤ Cardinal.prod (fun _ : ℤ => Cardinal.continuum) :=
          Cardinal.prod_le_prod _ _ (fun _ => hR)
      _ = Cardinal.continuum ^ Cardinal.aleph0 := by
          rw [Cardinal.prod_const]
          rw [Cardinal.lift_continuum, Cardinal.mk_int, Cardinal.lift_aleph0]
      _ = Cardinal.continuum := by
          rw [Cardinal.continuum_power_aleph0]
  exact h1.trans h2

/-- Embed `ℕ`-indexed sequences over `ZMod 2` into `F₂((u))` by nonnegative
support. -/
noncomputable def natFunToLaurent (f : ℕ → ZMod 2) :
    LaurentSeries (ZMod 2) := by
  classical
  refine ⟨fun m : ℤ => if h : 0 ≤ m then f (Int.toNat m) else 0, ?_⟩
  have hN : (Set.univ : Set ℕ).IsPWO := Set.IsPWO.of_linearOrder _
  have hcast : Monotone (fun n : ℕ => (n : ℤ)) := by
    intro a b hab
    exact Nat.cast_le.mpr hab
  have hImg : ((fun n : ℕ => (n : ℤ)) '' Set.univ).IsPWO :=
    hN.image_of_monotone hcast
  refine hImg.mono ?_
  intro m hm
  have hm' : (if h : 0 ≤ m then f (Int.toNat m) else 0) ≠ 0 := hm
  have hnonneg : 0 ≤ m := by
    by_contra hneg
    exact hm' (dif_neg hneg)
  exact ⟨m.toNat, trivial, Int.toNat_of_nonneg hnonneg⟩

lemma natFunToLaurent_injective : Function.Injective natFunToLaurent := by
  intro f g hfg
  funext n
  have hc := congrArg (fun z : LaurentSeries (ZMod 2) => z.coeff (n : ℤ)) hfg
  have hnonneg : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
  have htn : Int.toNat (n : ℤ) = n := by
    rw [← Int.toNat_of_nonneg hnonneg]
    exact_mod_cast rfl
  change (if h : 0 ≤ (n : ℤ) then f (Int.toNat (n : ℤ)) else 0) =
    (if h : 0 ≤ (n : ℤ) then g (Int.toNat (n : ℤ)) else 0) at hc
  rw [dif_pos hnonneg, dif_pos hnonneg, htn] at hc
  exact hc

lemma card_laurentSeries_zmod2_ge_continuum :
    Cardinal.continuum ≤ Cardinal.mk (LaurentSeries (ZMod 2)) := by
  have h := Cardinal.mk_le_of_injective natFunToLaurent_injective
  have hmk2 : Cardinal.mk (ZMod 2) = ((2 : ℕ) : Cardinal) := by
    rw [Cardinal.mk_eq_nat_iff_fintype]
    exact ⟨inferInstance, ZMod.card 2⟩
  have hcard : Cardinal.mk (ℕ → ZMod 2) = Cardinal.continuum := by
    rw [Cardinal.mk_pi]
    have hfun : (fun _ : ℕ => Cardinal.mk (ZMod 2)) = fun _ : ℕ => (2 : Cardinal) := by
      funext _
      exact hmk2
    rw [hfun, Cardinal.prod_const' ℕ (2 : Cardinal), Cardinal.mk_nat,
      Cardinal.two_power_aleph0]
  rw [← hcard]
  exact h

lemma card_laurentSeries_zmod2_eq_continuum :
    Cardinal.mk (LaurentSeries (ZMod 2)) = Cardinal.continuum := by
  refine le_antisymm ?_ card_laurentSeries_zmod2_ge_continuum
  apply card_laurentSeries_le_of_le_continuum
  exact (Cardinal.mk_lt_aleph0 (ZMod 2)).le.trans Cardinal.aleph0_le_continuum

lemma card_laurent2_eq_continuum :
    Cardinal.mk (LaurentSeries (LaurentSeries (ZMod 2))) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · apply card_laurentSeries_le_of_le_continuum
    rw [card_laurentSeries_zmod2_eq_continuum]
  · let φ : LaurentSeries (ZMod 2) → LaurentSeries (LaurentSeries (ZMod 2)) :=
      fun x => HahnSeries.single (0 : ℤ) x
    have hconst : Function.Injective φ := HahnSeries.single_injective (0 : ℤ)
    have hle : Cardinal.mk (LaurentSeries (ZMod 2)) ≤
        Cardinal.mk (LaurentSeries (LaurentSeries (ZMod 2))) :=
      Cardinal.mk_le_of_injective hconst
    rw [card_laurentSeries_zmod2_eq_continuum] at hle
    exact hle

/-- The square subfield has the same cardinality as the field. -/
lemma mk_sqSubfield_eq (F : Type u) [Field F] [CharP F 2] :
    Cardinal.mk (sqSubfield F) = Cardinal.mk F := by
  let e : F ≃+* sqSubfield F :=
    (frobenius F 2).rangeRestrictFieldEquiv
  exact (Cardinal.mk_congr e.toEquiv).symm

lemma card_sqSubfield_laurent2 :
    Cardinal.mk (sqSubfield (LaurentSeries (LaurentSeries (ZMod 2)))) =
      Cardinal.continuum := by
  rw [mk_sqSubfield_eq, card_laurent2_eq_continuum]

/-- `N_{F₂((u,v))}` has continuum cardinality. -/
theorem NFAll_laurent2 :
    NFAll (LaurentSeries (LaurentSeries (ZMod 2))) = Cardinal.continuum := by
  haveI : Infinite (sqSubfield (LaurentSeries (LaurentSeries (ZMod 2)))) := by
    by_contra h
    haveI : Finite (sqSubfield (LaurentSeries (LaurentSeries (ZMod 2)))) :=
      not_infinite_iff_finite.mp h
    have hlt := Cardinal.mk_lt_aleph0 (sqSubfield (LaurentSeries (LaurentSeries (ZMod 2))))
    rw [card_sqSubfield_laurent2] at hlt
    exact (not_lt_of_ge Cardinal.aleph0_le_continuum) hlt
  rw [NFAll_eq_NF, NF_eq_continuum_of_finrank_eq_four]
  · exact finrank_sqSubfield_laurent2
  · exact card_sqSubfield_laurent2

end

end Counting
end ZpdPaper


/-!
# The square-subfield rank of `F₂(u,v) = RatFunc (RatFunc (ZMod 2))`

This file proves `Module.finrank (sqSubfield (RatFunc (RatFunc (ZMod 2))))
(RatFunc (RatFunc (ZMod 2))) = 4` and the resulting value
`NFAll (RatFunc (RatFunc (ZMod 2))) = Cardinal.aleph0`, completing the
countably infinite example of Corollary `cor:examples`.
-/

open scoped RatFunc

set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace ZpdPaper
namespace Counting

noncomputable section

/-- The upper rational-function variable `u = X` inside `F₂(u)`. -/
abbrev ratX : RatFunc (ZMod 2) := RatFunc.X

/-- The two-variable rational-function field `F₂(u,v) = F₂(u)(v)`. -/
abbrev rat2 : Type := RatFunc (RatFunc (ZMod 2))

/-- The image of `u = X` in `F₂(u,v)`. -/
def rat2U : rat2 := algebraMap (RatFunc (ZMod 2)) rat2 ratX

/-- The outer variable `v = X` in `F₂(u,v) = RatFunc (F₂(u))`. -/
abbrev rat2V : rat2 := RatFunc.X

/-- The image in `sqSubfield L` of a square in `sqSubfield K` under an
injective algebra map of fields.  Here we only need the map
`K = F₂(u) → L = F₂(u,v)`. -/
lemma algMap_mem_sqSubfield_rat2 {x : RatFunc (ZMod 2)}
    (hx : x ∈ sqSubfield (RatFunc (ZMod 2))) :
    algebraMap (RatFunc (ZMod 2)) rat2 x ∈ sqSubfield rat2 := by
  rw [mem_sqSubfield, isSquare_iff_exists_sq] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  exact ⟨algebraMap (RatFunc (ZMod 2)) rat2 y, by rw [← map_pow, hy]⟩

/-- Every element of `F₂(u,v) = RatFunc (RatFunc (ZMod 2))` is a combination
of `1`, `u`, `v`, and `u v` with coefficients in the square subfield `F₂(u,v)²`. -/
lemma ratFunc_ratFunc_decomp (z : rat2) :
    ∃ A B C D : sqSubfield rat2,
      z = A.1 + B.1 * rat2U + C.1 * rat2V + D.1 * (rat2U * rat2V) := by
  classical
  let K := RatFunc (ZMod 2)
  let L := RatFunc K
  let u : L := rat2U
  let v : L := rat2V
  let α : Polynomial K →+* L := algebraMap (Polynomial K) L
  let InSpan : L → Prop := fun w =>
    ∃ A B C D : sqSubfield L, w = A.1 + B.1 * u + C.1 * v + D.1 * (u * v)
  have hIn_add : ∀ w₁ w₂ : L, InSpan w₁ → InSpan w₂ → InSpan (w₁ + w₂) := by
    rintro w₁ w₂ ⟨A₁, B₁, C₁, D₁, rfl⟩ ⟨A₂, B₂, C₂, D₂, rfl⟩
    refine ⟨A₁ + A₂, B₁ + B₂, C₁ + C₂, D₁ + D₂, ?_⟩
    simp only [Subfield.coe_add]
    ring
  have hIn_mul_v : ∀ w : L, InSpan w → InSpan (w * v) := by
    rintro w ⟨A, B, C, D, rfl⟩
    let sv : sqSubfield L := ⟨v ^ 2, mem_sqSubfield.mpr ⟨v, by rw [sq]⟩⟩
    refine ⟨C * sv, D * sv, A, B, ?_⟩
    have hsv : sv.1 = v ^ 2 := rfl
    simp only [Subfield.coe_mul]
    rw [hsv]
    ring
  have hIn_const : ∀ c : K, InSpan (algebraMap K L c) := by
    intro c
    obtain ⟨a, b, hab⟩ := ratFunc_eq_sq_add_X_mul_sq c
    have ha : algebraMap K L a.1 ∈ sqSubfield L := by
      have ha' : a.1 ∈ sqSubfield K := a.2
      rw [mem_sqSubfield, isSquare_iff_exists_sq] at ha' ⊢
      obtain ⟨s, hs⟩ := ha'
      exact ⟨algebraMap K L s, by rw [← map_pow, hs]⟩
    have hb : algebraMap K L b.1 ∈ sqSubfield L := by
      have hb' : b.1 ∈ sqSubfield K := b.2
      rw [mem_sqSubfield, isSquare_iff_exists_sq] at hb' ⊢
      obtain ⟨s, hs⟩ := hb'
      exact ⟨algebraMap K L s, by rw [← map_pow, hs]⟩
    refine ⟨⟨algebraMap K L a.1, ha⟩, ⟨algebraMap K L b.1, hb⟩, 0, 0, ?_⟩
    simp only [ZeroMemClass.coe_zero, zero_mul, add_zero]
    rw [hab, map_add, map_mul]
    rfl
  have hpoly : ∀ P : Polynomial K, InSpan (α P) := by
    intro P
    induction P using Polynomial.induction_on with
    | C a =>
        have hCa : α (Polynomial.C a) = algebraMap K L a := by
          change algebraMap (Polynomial K) L (Polynomial.C a) = algebraMap K L a
          rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply K (Polynomial K) L a]
        rw [hCa]
        exact hIn_const a
    | add p q hp hq =>
        have h := hIn_add (α p) (α q) hp hq
        simpa only [map_add] using h
    | monomial n a ih =>
        have hpow : α (Polynomial.C a * Polynomial.X ^ (n + 1)) =
            α (Polynomial.C a * Polynomial.X ^ n) * v := by
          rw [pow_succ, ← mul_assoc, map_mul, map_mul, RatFunc.algebraMap_X]
        rw [hpow]
        exact hIn_mul_v _ ih
  let P := z.num
  let Q := z.denom
  have hQ : Q ≠ 0 := RatFunc.denom_ne_zero z
  have hαQ : α Q ≠ 0 := by
    intro h0
    exact hQ (RatFunc.algebraMap_injective K (by simpa [α] using h0))
  have hz : z = α (P * Q) / (α Q) ^ 2 := by
    have hnum : α P / α Q = z := RatFunc.num_div_denom z
    rw [← hnum, map_mul]
    field_simp [hαQ]
  obtain ⟨A, B, C, D, hABCD⟩ := hpoly (P * Q)
  let sQ : sqSubfield L := ⟨(α Q) ^ 2, mem_sqSubfield.mpr ⟨α Q, by rw [sq]⟩⟩
  have hsQval : sQ.1 = (α Q) ^ 2 := rfl
  have hsQne : sQ ≠ 0 := by
    intro h0
    have hval : (α Q) ^ 2 = 0 := by
      rw [← hsQval, h0]
      rfl
    exact pow_ne_zero 2 hαQ hval
  refine ⟨A * sQ⁻¹, B * sQ⁻¹, C * sQ⁻¹, D * sQ⁻¹, ?_⟩
  rw [hz, hABCD]
  simp only [Subfield.coe_mul, Subfield.coe_inv, hsQval]
  field_simp [pow_ne_zero 2 hαQ]
  ring

end

end Counting
end ZpdPaper

namespace ZpdPaper
namespace Counting

noncomputable section

/-- The one-variable Laurent series field `F₂(u)((v))` over `F₂(u) = RatFunc (ZMod 2)`. -/
abbrev laurentRat : Type := LaurentSeries (RatFunc (ZMod 2))

/-- The inner variable `u = X` as a constant Laurent series over `F₂(u)`. -/
def laurentRatInnerU : laurentRat :=
  HahnSeries.C (RatFunc.X : RatFunc (ZMod 2))

/-- The outer Laurent variable `v = single 1 1`. -/
def laurentRatOuterU : laurentRat :=
  HahnSeries.single (1 : ℤ) (1 : RatFunc (ZMod 2))

lemma laurentRatInnerU_mul_coeff (z : laurentRat) (m : ℤ) :
    (laurentRatInnerU * z).coeff m =
      (RatFunc.X : RatFunc (ZMod 2)) * z.coeff m := by
  change (HahnSeries.single (0 : ℤ) (RatFunc.X : RatFunc (ZMod 2)) * z).coeff m =
    (RatFunc.X : RatFunc (ZMod 2)) * z.coeff m
  have h := HahnSeries.coeff_single_mul_add
    (r := (RatFunc.X : RatFunc (ZMod 2))) (x := z) (a := m) (b := (0 : ℤ))
  have hm : m + (0 : ℤ) = m := by ring
  rw [← hm, h, hm]

lemma laurentRatOuterU_mul_coeff (z : laurentRat) (m : ℤ) :
    (laurentRatOuterU * z).coeff m = z.coeff (m - 1) := by
  change (HahnSeries.single (1 : ℤ) (1 : RatFunc (ZMod 2)) * z).coeff m =
    z.coeff (m - 1)
  have h := HahnSeries.coeff_single_mul_add
    (r := (1 : RatFunc (ZMod 2))) (x := z) (a := m - 1) (b := (1 : ℤ))
  have h' : (m - 1) + (1 : ℤ) = m := by ring
  rw [← h', h, one_mul]
  have hm : m - 1 + (1 : ℤ) - 1 = m - 1 := by ring
  rw [hm]

lemma mul_laurentRatInnerU_coeff (z : laurentRat) (m : ℤ) :
    (z * laurentRatInnerU).coeff m =
      (RatFunc.X : RatFunc (ZMod 2)) * z.coeff m := by
  rw [mul_comm z laurentRatInnerU, laurentRatInnerU_mul_coeff]

lemma mul_laurentRatOuterU_coeff (z : laurentRat) (m : ℤ) :
    (z * laurentRatOuterU).coeff m = z.coeff (m - 1) := by
  rw [mul_comm z laurentRatOuterU, laurentRatOuterU_mul_coeff]

lemma mul_laurentRatInnerU_outerU_coeff (z : laurentRat) (m : ℤ) :
    (z * (laurentRatInnerU * laurentRatOuterU)).coeff m =
      (RatFunc.X : RatFunc (ZMod 2)) * z.coeff (m - 1) := by
  have h1 : z * (laurentRatInnerU * laurentRatOuterU) =
      laurentRatInnerU * (laurentRatOuterU * z) := by ring
  rw [h1, laurentRatInnerU_mul_coeff, laurentRatOuterU_mul_coeff]

lemma laurentRat_mem_sqSubfield_odd_coeff_eq_zero
    {x : laurentRat} (hx : x ∈ sqSubfield laurentRat) (n : ℤ) :
    x.coeff (n + n + 1) = 0 := by
  rw [mem_sqSubfield, isSquare_iff_exists_sq] at hx
  obtain ⟨z, hz⟩ := hx
  rw [hz, sq]
  exact coeff_mul_self_add_self_add_one z n

lemma laurentRat_mem_sqSubfield_even_coeff_mem
    {x : laurentRat} (hx : x ∈ sqSubfield laurentRat) (n : ℤ) :
    x.coeff (n + n) ∈ sqSubfield (RatFunc (ZMod 2)) := by
  rw [mem_sqSubfield, isSquare_iff_exists_sq] at hx ⊢
  obtain ⟨z, hz⟩ := hx
  exact ⟨z.coeff n, by rw [hz, sq, coeff_mul_self_add_self]⟩

/-- `1`, `u`, `v`, `u v` are linearly independent over the square subfield of
`F₂(u)((v)) = LaurentSeries (RatFunc (ZMod 2))`. -/
lemma laurentRat_sq_basis_independent
    (A B C D : sqSubfield laurentRat)
    (h : A.1 + B.1 * laurentRatInnerU + C.1 * laurentRatOuterU +
          D.1 * (laurentRatInnerU * laurentRatOuterU) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  classical
  let K := RatFunc (ZMod 2)
  let L := laurentRat
  have hA_odd : ∀ n : ℤ, A.1.coeff (n + n + 1) = 0 :=
    fun n => laurentRat_mem_sqSubfield_odd_coeff_eq_zero A.2 n
  have hB_odd : ∀ n : ℤ, B.1.coeff (n + n + 1) = 0 :=
    fun n => laurentRat_mem_sqSubfield_odd_coeff_eq_zero B.2 n
  have hC_odd : ∀ n : ℤ, C.1.coeff (n + n + 1) = 0 :=
    fun n => laurentRat_mem_sqSubfield_odd_coeff_eq_zero C.2 n
  have hD_odd : ∀ n : ℤ, D.1.coeff (n + n + 1) = 0 :=
    fun n => laurentRat_mem_sqSubfield_odd_coeff_eq_zero D.2 n
  have hA_even : ∀ n : ℤ, A.1.coeff (n + n) ∈ sqSubfield K :=
    fun n => laurentRat_mem_sqSubfield_even_coeff_mem A.2 n
  have hB_even : ∀ n : ℤ, B.1.coeff (n + n) ∈ sqSubfield K :=
    fun n => laurentRat_mem_sqSubfield_even_coeff_mem B.2 n
  have hC_even : ∀ n : ℤ, C.1.coeff (n + n) ∈ sqSubfield K :=
    fun n => laurentRat_mem_sqSubfield_even_coeff_mem C.2 n
  have hD_even : ∀ n : ℤ, D.1.coeff (n + n) ∈ sqSubfield K :=
    fun n => laurentRat_mem_sqSubfield_even_coeff_mem D.2 n
  have hAB : ∀ n : ℤ,
      A.1.coeff (n + n) = 0 ∧ B.1.coeff (n + n) = 0 := by
    intro n
    have hc := congrArg (fun z : L => z.coeff (n + n)) h
    have hC0 : (C.1 * laurentRatOuterU).coeff (n + n) = 0 := by
      rw [mul_laurentRatOuterU_coeff]
      have hodd : (n + n) - 1 = (n - 1) + (n - 1) + 1 := by ring
      rw [hodd, hC_odd (n - 1)]
    have hD0 : (D.1 * (laurentRatInnerU * laurentRatOuterU)).coeff (n + n) = 0 := by
      rw [mul_laurentRatInnerU_outerU_coeff]
      have hodd : (n + n) - 1 = (n - 1) + (n - 1) + 1 := by ring
      rw [hodd, hD_odd (n - 1), mul_zero]
    simp only [HahnSeries.coeff_add, hC0, hD0, mul_laurentRatInnerU_coeff,
      add_zero] at hc
    rw [mul_comm (RatFunc.X : K) (B.1.coeff (n + n))] at hc
    let a : sqSubfield K := ⟨A.1.coeff (n + n), hA_even n⟩
    let b : sqSubfield K := ⟨B.1.coeff (n + n), hB_even n⟩
    have hab : a.1 + b.1 * (RatFunc.X : K) = 0 := hc
    have hsmul : a • (1 : K) + b • (RatFunc.X : K) = 0 := by
      change a.1 * 1 + b.1 * RatFunc.X = 0
      rw [mul_one]
      exact hab
    have hpair := (LinearIndependent.pair_iff.mp ratFunc_X_linearIndependent) a b hsmul
    exact ⟨congrArg Subtype.val hpair.1, congrArg Subtype.val hpair.2⟩
  have hCD : ∀ n : ℤ,
      C.1.coeff (n + n) = 0 ∧ D.1.coeff (n + n) = 0 := by
    intro n
    have hc := congrArg (fun z : L => z.coeff (n + n + 1)) h
    have hm1 : (n + n + 1) - 1 = n + n := by ring
    have hA0 : A.1.coeff (n + n + 1) = 0 := hA_odd n
    have hB0 : (B.1 * laurentRatInnerU).coeff (n + n + 1) = 0 := by
      rw [mul_laurentRatInnerU_coeff, hB_odd n, mul_zero]
    simp only [HahnSeries.coeff_add, hA0, hB0, mul_laurentRatOuterU_coeff,
      mul_laurentRatInnerU_outerU_coeff, hm1, zero_add] at hc
    rw [mul_comm (RatFunc.X : K) (D.1.coeff (n + n))] at hc
    let c : sqSubfield K := ⟨C.1.coeff (n + n), hC_even n⟩
    let d : sqSubfield K := ⟨D.1.coeff (n + n), hD_even n⟩
    have hcd : c.1 + d.1 * (RatFunc.X : K) = 0 := hc
    have hsmul : c • (1 : K) + d • (RatFunc.X : K) = 0 := by
      change c.1 * 1 + d.1 * RatFunc.X = 0
      rw [mul_one]
      exact hcd
    have hpair := (LinearIndependent.pair_iff.mp ratFunc_X_linearIndependent) c d hsmul
    exact ⟨congrArg Subtype.val hpair.1, congrArg Subtype.val hpair.2⟩
  have hzero_series : ∀ x : L,
      (∀ n : ℤ, x.coeff (n + n) = 0) →
      (∀ n : ℤ, x.coeff (n + n + 1) = 0) → x = 0 := by
    intro x hxe hxo
    apply HahnSeries.ext
    funext m
    rcases int_even_or_odd_form m with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [hxe n, HahnSeries.coeff_zero]
    · rw [hxo n, HahnSeries.coeff_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    apply hzero_series A.1
    · intro n
      exact (hAB n).1
    · exact hA_odd
  · apply Subtype.ext
    apply hzero_series B.1
    · intro n
      exact (hAB n).2
    · exact hB_odd
  · apply Subtype.ext
    apply hzero_series C.1
    · intro n
      exact (hCD n).1
    · exact hC_odd
  · apply Subtype.ext
    apply hzero_series D.1
    · intro n
      exact (hCD n).2
    · exact hD_odd

end

end Counting
end ZpdPaper

namespace ZpdPaper
namespace Counting

noncomputable section

/-- The embedding `F₂(u,v) = RatFunc (F₂(u)) → F₂(u)((v)) = LaurentSeries (F₂(u))`. -/
def rat2ToLaurent : rat2 →+* laurentRat :=
  letI : Algebra rat2 laurentRat :=
    RatFunc.liftAlgebra (RatFunc (ZMod 2)) laurentRat
  algebraMap rat2 laurentRat

/-- The image of the outer rational variable `v` is the Laurent variable. -/
lemma rat2ToLaurent_v : rat2ToLaurent rat2V = laurentRatOuterU := by
  letI : Algebra rat2 laurentRat :=
    RatFunc.liftAlgebra (RatFunc (ZMod 2)) laurentRat
  change (algebraMap rat2 laurentRat) RatFunc.X =
    HahnSeries.single (1 : ℤ) (1 : RatFunc (ZMod 2))
  exact RatFunc.coe_X (F := RatFunc (ZMod 2))

/-- The image of the inner rational variable `u` is the constant Laurent series `u`. -/
lemma rat2ToLaurent_u : rat2ToLaurent rat2U = laurentRatInnerU := by
  letI : Algebra rat2 laurentRat :=
    RatFunc.liftAlgebra (RatFunc (ZMod 2)) laurentRat
  have h := RatFunc.coe_coe (F := RatFunc (ZMod 2))
    (Polynomial.C (RatFunc.X : RatFunc (ZMod 2)))
  rw [Polynomial.coe_C, PowerSeries.coe_C] at h
  have hC : (Polynomial.C (RatFunc.X : RatFunc (ZMod 2)) : rat2) = rat2U := by
    rw [Polynomial.C_eq_algebraMap]
    change algebraMap (RatFunc (ZMod 2)) rat2 (RatFunc.X : RatFunc (ZMod 2)) =
      algebraMap (RatFunc (ZMod 2)) rat2 (RatFunc.X : RatFunc (ZMod 2))
    rfl
  rw [hC] at h
  exact h.symm

/-- The embedding of the rational function field into Laurent series is injective. -/
lemma rat2ToLaurent_injective : Function.Injective rat2ToLaurent := by
  intro x y hxy
  have hdiff : rat2ToLaurent (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  by_contra hne
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hne
  have h1 : rat2ToLaurent (x - y) * rat2ToLaurent (x - y)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hz, map_one]
  rw [hdiff, zero_mul] at h1
  exact zero_ne_one h1

/-- The embedding maps squares of `F₂(u,v)` to squares of `F₂(u)((v))`. -/
lemma rat2ToLaurent_mem_sqSubfield {x : rat2} (hx : x ∈ sqSubfield rat2) :
    rat2ToLaurent x ∈ sqSubfield laurentRat := by
  rw [mem_sqSubfield, isSquare_iff_exists_sq] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  exact ⟨rat2ToLaurent y, by rw [← map_pow, hy]⟩

/-- `1`, `u`, `v`, `u v` are linearly independent over the square subfield
of the rational function field `F₂(u,v)`. -/
lemma rat2_sq_basis_independent
    (A B C D : sqSubfield rat2)
    (h : A.1 + B.1 * rat2U + C.1 * rat2V + D.1 * (rat2U * rat2V) = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  let A' : sqSubfield laurentRat :=
    ⟨rat2ToLaurent A.1, rat2ToLaurent_mem_sqSubfield A.2⟩
  let B' : sqSubfield laurentRat :=
    ⟨rat2ToLaurent B.1, rat2ToLaurent_mem_sqSubfield B.2⟩
  let C' : sqSubfield laurentRat :=
    ⟨rat2ToLaurent C.1, rat2ToLaurent_mem_sqSubfield C.2⟩
  let D' : sqSubfield laurentRat :=
    ⟨rat2ToLaurent D.1, rat2ToLaurent_mem_sqSubfield D.2⟩
  have hh : rat2ToLaurent
      (A.1 + B.1 * rat2U + C.1 * rat2V + D.1 * (rat2U * rat2V)) =
      rat2ToLaurent 0 := by rw [h]
  rw [map_zero] at hh
  have hmap : A'.1 + B'.1 * laurentRatInnerU + C'.1 * laurentRatOuterU +
      D'.1 * (laurentRatInnerU * laurentRatOuterU) = 0 := by
    simpa only [map_add, map_mul, rat2ToLaurent_u, rat2ToLaurent_v] using hh
  obtain ⟨hA, hB, hC, hD⟩ :=
    laurentRat_sq_basis_independent A' B' C' D' hmap
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    have hAval : rat2ToLaurent A.1 = 0 := by
      simpa only [ZeroMemClass.coe_zero] using congrArg Subtype.val hA
    exact rat2ToLaurent_injective (by simpa only [ZeroMemClass.coe_zero, map_zero] using hAval)
  · apply Subtype.ext
    have hBval : rat2ToLaurent B.1 = 0 := by
      simpa only [ZeroMemClass.coe_zero] using congrArg Subtype.val hB
    exact rat2ToLaurent_injective (by simpa only [ZeroMemClass.coe_zero, map_zero] using hBval)
  · apply Subtype.ext
    have hCval : rat2ToLaurent C.1 = 0 := by
      simpa only [ZeroMemClass.coe_zero] using congrArg Subtype.val hC
    exact rat2ToLaurent_injective (by simpa only [ZeroMemClass.coe_zero, map_zero] using hCval)
  · apply Subtype.ext
    have hDval : rat2ToLaurent D.1 = 0 := by
      simpa only [ZeroMemClass.coe_zero] using congrArg Subtype.val hD
    exact rat2ToLaurent_injective (by simpa only [ZeroMemClass.coe_zero, map_zero] using hDval)

/-- `F₂(u,v) = RatFunc (RatFunc (ZMod 2))` has dimension four over its
square subfield. -/
theorem finrank_sqSubfield_ratFunc_ratFunc_zmod2 :
    Module.finrank (sqSubfield rat2) rat2 = 4 := by
  classical
  let lin : (Fin 4 → sqSubfield rat2) →ₗ[sqSubfield rat2] rat2 :=
  { toFun := fun c => (c 0).1 + (c 1).1 * rat2U + (c 2).1 * rat2V +
        (c 3).1 * (rat2U * rat2V)
    map_add' := by
      intro c d
      change ((c 0).1 + (d 0).1) + ((c 1).1 + (d 1).1) * rat2U +
          ((c 2).1 + (d 2).1) * rat2V +
          ((c 3).1 + (d 3).1) * (rat2U * rat2V) =
        ((c 0).1 + (c 1).1 * rat2U + (c 2).1 * rat2V +
          (c 3).1 * (rat2U * rat2V)) +
        ((d 0).1 + (d 1).1 * rat2U + (d 2).1 * rat2V +
          (d 3).1 * (rat2U * rat2V))
      ring
    map_smul' := by
      intro t c
      change (t * c 0).1 + (t * c 1).1 * rat2U +
          (t * c 2).1 * rat2V + (t * c 3).1 * (rat2U * rat2V) =
        t.1 * ((c 0).1 + (c 1).1 * rat2U + (c 2).1 * rat2V +
          (c 3).1 * (rat2U * rat2V))
      simp only [Subfield.coe_mul]
      ring }
  have hlinj : Function.Injective lin := by
    intro c d hcd
    have hdiff : lin (c - d) = 0 := by
      rw [map_sub, hcd, sub_self]
    have hval : ((c - d) 0).1 + ((c - d) 1).1 * rat2U +
        ((c - d) 2).1 * rat2V +
        ((c - d) 3).1 * (rat2U * rat2V) = 0 := hdiff
    obtain ⟨h0, h1, h2, h3⟩ := rat2_sq_basis_independent _ _ _ _ hval
    funext i
    fin_cases i
    · have h0' : c 0 - d 0 = 0 := by
        simpa only [Pi.sub_apply] using h0
      exact sub_eq_zero.mp h0'
    · have h1' : c 1 - d 1 = 0 := by
        simpa only [Pi.sub_apply] using h1
      exact sub_eq_zero.mp h1'
    · have h2' : c 2 - d 2 = 0 := by
        simpa only [Pi.sub_apply] using h2
      exact sub_eq_zero.mp h2'
    · have h3' : c 3 - d 3 = 0 := by
        simpa only [Pi.sub_apply] using h3
      exact sub_eq_zero.mp h3'
  have hsurj : Function.Surjective lin := by
    intro z
    obtain ⟨A, B, C, D, hz⟩ := ratFunc_ratFunc_decomp z
    refine ⟨![A, B, C, D], ?_⟩
    change A.1 + B.1 * rat2U + C.1 * rat2V + D.1 * (rat2U * rat2V) = z
    exact hz.symm
  let e : (Fin 4 → sqSubfield rat2) ≃ₗ[sqSubfield rat2] rat2 :=
    LinearEquiv.ofBijective lin ⟨hlinj, hsurj⟩
  have hrank := e.finrank_eq
  have hKrank : Module.finrank (sqSubfield rat2) (Fin 4 → sqSubfield rat2) = 4 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hKrank] at hrank
  exact hrank.symm

/-- The number `N_{F₂(u,v)}` is countably infinite. -/
theorem NFAll_ratFunc_ratFunc_zmod2 :
    NFAll (RatFunc (RatFunc (ZMod 2))) = Cardinal.aleph0 := by
  haveI hcount1 : Countable (RatFunc (ZMod 2)) := countable_ratFunc (K := ZMod 2)
  haveI hcount2 : Countable (RatFunc (RatFunc (ZMod 2))) :=
    countable_ratFunc (K := RatFunc (ZMod 2))
  haveI hinf : Infinite (RatFunc (RatFunc (ZMod 2))) :=
    infinite_ratFunc (RatFunc (ZMod 2))
  haveI hcountS : Countable (sqSubfield (RatFunc (RatFunc (ZMod 2)))) :=
    countable_sqSubfield (RatFunc (RatFunc (ZMod 2)))
  haveI hinfS : Infinite (sqSubfield (RatFunc (RatFunc (ZMod 2)))) :=
    infinite_sqSubfield (RatFunc (RatFunc (ZMod 2)))
  rw [NFAll_eq_NF]
  exact NF_eq_aleph0_of_finrank_eq_four (RatFunc (RatFunc (ZMod 2)))
    finrank_sqSubfield_ratFunc_ratFunc_zmod2

end

end Counting
end ZpdPaper
