import Research.Zpd.BalancedTensorAux
import Research.Zpd.BalancedTensorPrimary
import Research.Zpd.BalancedTensorDecomp

/-!
# The abstract tensor criterion

Formalization of `thm:abstract-tensor-criterion` (Theorem 3.2 of
`results/p45-a10-tensor-commutator.md`) and its torsion-free corollary
`cor:torsion-free-abstract` (Corollary 3.4).

For a solution ring `R` of the balanced tensor identity, with `I(R)` the
two-sided commutator ideal, `T_p(R)` the `p`-primary subgroup of the additive
group of `R` and `I_p(R)` the `p`-primary part of `I(R)`:

`R ⊗[ℤ] I(R)` is trivial (a subsingleton) iff for every prime `p`, at least
one of `T_p(R)` and `I_p(R)` is divisible by all natural numbers.

The forward (nonvanishing) direction is purely at the level of abelian groups
and `p`-primary subgroups; it is a self-contained version of the argument in
`.ultramath/smy24evar/m8/ForwardCriterion.lean`.  The reverse direction uses
the quotient `A = R/T(R)` and the already formalized identities `A ⊗ I = 0`
and flatness of `A`.  On the torsion ideal, elements are decomposed into
`p`-primary components and handled by the primary tensor lemma together with
coprimality of distinct primes.
-/

open scoped TensorProduct

namespace Zpd.BalancedTensorRing

universe u

/-! ## `p`-primary subgroups and the forward nonvanishing direction -/

section PrimarySubgroup

/-- If `p ^ e` kills `x` and `e ≤ f`, then `p ^ f` kills `x`. -/
lemma smul_pow_eq_zero_of_le {M : Type*} [AddCommGroup M] {p e f : ℕ}
    (hef : e ≤ f) {x : M} (hx : p ^ e • x = 0) : p ^ f • x = 0 := by
  obtain ⟨k, hk⟩ := Nat.pow_dvd_pow p hef
  rw [hk, mul_nsmul, hx, smul_zero]

/-- The additive subgroup of elements killed by some power of `p`. -/
def pPrimarySubgroup (p : ℕ) (M : Type*) [AddCommGroup M] : AddSubgroup M where
  carrier := {x | ∃ e : ℕ, p ^ e • x = 0}
  zero_mem' := ⟨0, by simp only [pow_zero, one_smul]⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨e, he⟩ := hx
    obtain ⟨f, hf⟩ := hy
    refine ⟨max e f, ?_⟩
    have hx' : p ^ max e f • x = 0 :=
      smul_pow_eq_zero_of_le (le_max_left e f) he
    have hy' : p ^ max e f • y = 0 :=
      smul_pow_eq_zero_of_le (le_max_right e f) hf
    rw [nsmul_add, hx', hy', add_zero]
  neg_mem' := by
    intro x hx
    obtain ⟨e, he⟩ := hx
    refine ⟨e, ?_⟩
    rw [smul_neg, he, neg_zero]

/-- Membership in the `p`-primary subgroup is being killed by a power of `p`. -/
@[simp] lemma mem_pPrimarySubgroup_iff {p : ℕ} {M : Type*} [AddCommGroup M] {x : M} :
    x ∈ pPrimarySubgroup p M ↔ ∃ e : ℕ, p ^ e • x = 0 :=
  Iff.rfl

/-- The `p`-primary subgroup of a `p`-primary group is the whole group. -/
lemma pPrimarySubgroup_pprimary (p : ℕ) (M : Type*) [AddCommGroup M] :
    PPrimary p (pPrimarySubgroup p M) := by
  intro x
  obtain ⟨e, he⟩ := x.2
  refine ⟨e, ?_⟩
  apply Subtype.ext
  change p ^ e • (x : M) = 0
  exact he

/-- The `p`-primary subgroup is `p`-saturated: if `p • x` is killed by a
power of `p`, then so is `x`. -/
lemma pPrimarySubgroup_saturated (p : ℕ) (M : Type*) [AddCommGroup M] {x : M}
    (hx : p • x ∈ pPrimarySubgroup p M) : x ∈ pPrimarySubgroup p M := by
  obtain ⟨e, he⟩ := hx
  refine ⟨e + 1, ?_⟩
  calc
    p ^ (e + 1) • x = (p ^ e * p) • x := by rw [pow_succ]
    _ = p ^ e • (p • x) := by rw [mul_nsmul']
    _ = 0 := he

/-- A nonzero element of the `p`-primary subgroup has finite nonzero order. -/
lemma exists_nsmul_ne_zero_of_mem_pPrimarySubgroup {p : ℕ} (hp : p ≠ 0)
    {M : Type*} [AddCommGroup M] {x : M} (hx : x ∈ pPrimarySubgroup p M) :
    ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  obtain ⟨e, he⟩ := hx
  cases e with
  | zero =>
      refine ⟨1, Nat.one_ne_zero, ?_⟩
      simpa only [pow_zero, one_smul] using he
  | succ e =>
      refine ⟨p ^ (e + 1), pow_ne_zero _ hp, ?_⟩
      simpa only [Nat.succ_eq_add_one] using he

/-- The `p`-primary part of a two-sided ideal `I` of `R`, as a subgroup of the
additive group of `I`. -/
def idealPPrimary {R : Type*} [NonUnitalNonAssocRing R] (p : ℕ) (I : TwoSidedIdeal R) :
    AddSubgroup I :=
  (pPrimarySubgroup p R).comap I.coeAddMonoidHom

/-- Membership in the `p`-primary part of an ideal: being killed by a power
of `p` in `R`. -/
lemma mem_idealPPrimary_iff {R : Type*} [NonUnitalNonAssocRing R] {p : ℕ}
    {I : TwoSidedIdeal R} {x : I} :
    x ∈ idealPPrimary p I ↔ ∃ e : ℕ, p ^ e • (x : R) = 0 := by
  rw [idealPPrimary, AddSubgroup.mem_comap]
  rw [show I.coeAddMonoidHom x = (x : R) from rfl]
  rfl

/-- The `p`-primary part of an ideal is a `p`-primary group. -/
lemma idealPPrimary_pprimary {R : Type*} [NonUnitalNonAssocRing R] (p : ℕ)
    (I : TwoSidedIdeal R) : PPrimary p (idealPPrimary p I) := by
  intro x
  have hx : (x : I) ∈ idealPPrimary p I := x.2
  obtain ⟨e, he⟩ := (mem_idealPPrimary_iff (I := I) (x := (x : I))).mp hx
  refine ⟨e, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact he

/-- The `p`-primary part of an ideal is `p`-saturated inside the ideal. -/
lemma idealPPrimary_saturated {R : Type*} [NonUnitalNonAssocRing R] (p : ℕ)
    (I : TwoSidedIdeal R) (x : I) (hx : p • x ∈ idealPPrimary p I) :
    x ∈ idealPPrimary p I := by
  obtain ⟨e, he⟩ := (mem_idealPPrimary_iff (I := I) (x := p • x)).mp hx
  refine (mem_idealPPrimary_iff (I := I) (x := x)).mpr ⟨e + 1, ?_⟩
  calc
    p ^ (e + 1) • (x : R) = (p ^ e * p) • (x : R) := by rw [pow_succ]
    _ = p ^ e • (p • (x : R)) := by rw [mul_nsmul']
    _ = p ^ e • ((p • x : I) : R) := by rfl
    _ = 0 := he

/-- Main tensor nontriviality lemma: let `TM ≤ M` and `TN ≤ N` be `p`-primary
subgroups which are `p`-saturated.  If neither `TM` nor `TN` is divisible by
all natural numbers, then `M ⊗[ℤ] N` is not a subsingleton. -/
theorem not_subsingleton_tensor_of_pprimary_subgroups_not_divisible
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] {p : ℕ} (hp : Nat.Prime p)
    {TM : AddSubgroup M} {TN : AddSubgroup N}
    (hTMp : PPrimary p TM) (hTNp : PPrimary p TN)
    (hTMsat : ∀ x : M, p • x ∈ TM → x ∈ TM)
    (hTNsat : ∀ y : N, p • y ∈ TN → y ∈ TN)
    (hTMdiv : ¬ IsDivisibleBy TM ℕ) (hTNdiv : ¬ IsDivisibleBy TN ℕ) :
    ¬ Subsingleton (M ⊗[ℤ] N) := by
  have hMsurj : ¬ Function.Surjective (fun x : TM => p • x) := by
    intro hs
    exact hTMdiv ((pprimary_isDivisibleBy_iff_p_surjective hp hTMp).mpr hs)
  have hNsurj : ¬ Function.Surjective (fun y : TN => p • y) := by
    intro hs
    exact hTNdiv ((pprimary_isDivisibleBy_iff_p_surjective hp hTNp).mpr hs)
  obtain ⟨m, hm⟩ := not_forall.mp hMsurj
  obtain ⟨n, hn⟩ := not_forall.mp hNsurj
  let qM : M →+ M ⧸ pSmulSubgroup p M := QuotientAddGroup.mk' (pSmulSubgroup p M)
  let qN : N →+ N ⧸ pSmulSubgroup p N := QuotientAddGroup.mk' (pSmulSubgroup p N)
  have hmbar : qM m.1 ≠ 0 := by
    intro hzero
    have h0 : (QuotientAddGroup.mk (m : M) : M ⧸ pSmulSubgroup p M) = 0 := by
      simpa only [qM, QuotientAddGroup.mk'_apply] using hzero
    have hmem : (m : M) ∈ pSmulSubgroup p M := (QuotientAddGroup.eq_zero_iff _).mp h0
    obtain ⟨x, hx⟩ := mem_pSmulSubgroup_iff.mp hmem
    have hxTM : x ∈ TM := hTMsat x (by rw [hx]; exact m.2)
    exact hm ⟨⟨x, hxTM⟩, Subtype.ext hx⟩
  have hnbar : qN n.1 ≠ 0 := by
    intro hzero
    have h0 : (QuotientAddGroup.mk (n : N) : N ⧸ pSmulSubgroup p N) = 0 := by
      simpa only [qN, QuotientAddGroup.mk'_apply] using hzero
    have hmem : (n : N) ∈ pSmulSubgroup p N := (QuotientAddGroup.eq_zero_iff _).mp h0
    obtain ⟨y, hy⟩ := mem_pSmulSubgroup_iff.mp hmem
    have hyTN : y ∈ TN := hTNsat y (by rw [hy]; exact n.2)
    exact hn ⟨⟨y, hyTN⟩, Subtype.ext hy⟩
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Module (ZMod p) (M ⧸ pSmulSubgroup p M) := pQuotientModule p M
  haveI : Module (ZMod p) (N ⧸ pSmulSubgroup p N) := pQuotientModule p N
  obtain ⟨f, hf⟩ := exists_dual_apply_ne_zero (K := ZMod p) (qM m.1) hmbar
  obtain ⟨g, hg⟩ := exists_dual_apply_ne_zero (K := ZMod p) (qN n.1) hnbar
  let φ : M →+ N →+ ZMod p :=
    { toFun := fun x =>
        { toFun := fun y => f (qM x) * g (qN y)
          map_zero' := by simp only [map_zero, mul_zero]
          map_add' := fun y₁ y₂ => by simp only [map_add, mul_add] }
      map_zero' := by
        ext y
        change f (qM 0) * g (qN y) = (0 : ZMod p)
        rw [map_zero, map_zero, zero_mul]
      map_add' := fun x₁ x₂ => by
        ext y
        change f (qM (x₁ + x₂)) * g (qN y) =
          f (qM x₁) * g (qN y) + f (qM x₂) * g (qN y)
        rw [map_add, map_add, add_mul] }
  let Φ : M ⊗[ℤ] N →+ ZMod p :=
    TensorProduct.liftAddHom φ (by
      intro r x y
      rw [map_zsmul, map_zsmul]
      exact AddMonoidHom.smul_apply r (φ x) y)
  have hval : Φ (m.1 ⊗ₜ[ℤ] n.1) = f (qM m.1) * g (qN n.1) := by
    change TensorProduct.liftAddHom φ _ (m.1 ⊗ₜ[ℤ] n.1) = f (qM m.1) * g (qN n.1)
    exact TensorProduct.liftAddHom_tmul φ _ m.1 n.1
  have hne : Φ (m.1 ⊗ₜ[ℤ] n.1) ≠ 0 := by
    rw [hval]
    exact mul_ne_zero hf hg
  have hmn : m.1 ⊗ₜ[ℤ] n.1 ≠ 0 := by
    intro hzero
    exact hne (by rw [hzero, map_zero])
  intro hsub
  exact hmn (Subsingleton.elim (m.1 ⊗ₜ[ℤ] n.1) 0)

/-- If both the `p`-primary subgroup of `R` and the `p`-primary part of a
two-sided ideal `I` are not divisible, then `R ⊗[ℤ] I` is nontrivial. -/
theorem not_subsingleton_tensor_twoSidedIdeal_of_not_divisible
    {R : Type*} [NonUnitalRing R] {I : TwoSidedIdeal R} {p : ℕ} (hp : Nat.Prime p)
    (hTp : ¬ IsDivisibleBy (pPrimarySubgroup p R) ℕ)
    (hIp : ¬ IsDivisibleBy (idealPPrimary p I) ℕ) :
    ¬ Subsingleton (R ⊗[ℤ] I) := by
  exact not_subsingleton_tensor_of_pprimary_subgroups_not_divisible
    (M := R) (N := I) (p := p) hp
    (TM := pPrimarySubgroup p R) (TN := idealPPrimary p I)
    (pPrimarySubgroup_pprimary p R) (idealPPrimary_pprimary p I)
    (fun x hx => pPrimarySubgroup_saturated p R hx)
    (fun x hx => idealPPrimary_saturated p I x hx)
    hTp hIp

/-- Forward nonvanishing direction of the abstract tensor criterion, specialized
to the two-sided commutator ideal. -/
theorem abstract_tensor_criterion_forward
    {R : Type*} [NonUnitalRing R] {p : ℕ} (hp : Nat.Prime p)
    (hTp : ¬ IsDivisibleBy (pPrimarySubgroup p R) ℕ)
    (hIp : ¬ IsDivisibleBy (idealPPrimary p (commutatorIdeal R)) ℕ) :
    ¬ Subsingleton (R ⊗[ℤ] commutatorIdeal R) :=
  not_subsingleton_tensor_twoSidedIdeal_of_not_divisible
    (I := commutatorIdeal R) hp hTp hIp

/-- Existence of a prime at which neither the `p`-primary subgroup of `R` nor
that of its commutator ideal is divisible forces `R ⊗[ℤ] I(R)` to be
nontrivial. -/
theorem exists_prime_not_divisible_tensor_nontrivial
    {R : Type*} [NonUnitalRing R]
    (h : ∃ p : ℕ, Nat.Prime p ∧
      ¬ IsDivisibleBy (pPrimarySubgroup p R) ℕ ∧
      ¬ IsDivisibleBy (idealPPrimary p (commutatorIdeal R)) ℕ) :
    ¬ Subsingleton (R ⊗[ℤ] commutatorIdeal R) := by
  obtain ⟨p, hp, hTp, hIp⟩ := h
  exact abstract_tensor_criterion_forward hp hTp hIp

/-- Contrapositive form of the forward direction: if `R ⊗[ℤ] I(R)` is trivial,
then at every prime `p` at least one of the two `p`-primary parts is divisible
by all natural numbers. -/
theorem abstract_tensor_criterion_forward_of_subsingleton
    {R : Type*} [NonUnitalRing R]
    (hzero : Subsingleton (R ⊗[ℤ] commutatorIdeal R)) :
    ∀ p : ℕ, Nat.Prime p →
      IsDivisibleBy (pPrimarySubgroup p R) ℕ ∨
        IsDivisibleBy (idealPPrimary p (commutatorIdeal R)) ℕ := by
  intro p hp
  by_contra hnot
  have hTp : ¬ IsDivisibleBy (pPrimarySubgroup p R) ℕ := fun h => hnot (Or.inl h)
  have hIp : ¬ IsDivisibleBy (idealPPrimary p (commutatorIdeal R)) ℕ :=
    fun h => hnot (Or.inr h)
  exact abstract_tensor_criterion_forward hp hTp hIp hzero

/-- The forward implication in the literal form `∀ z, z = 0` for `R ⊗ I(R)`. -/
theorem abstract_tensor_criterion_forward_of_forall_eq_zero
    {R : Type*} [NonUnitalRing R]
    (hzero : ∀ z : R ⊗[ℤ] commutatorIdeal R, z = 0) :
    ∀ p : ℕ, Nat.Prime p →
      IsDivisibleBy (pPrimarySubgroup p R) ℕ ∨
        IsDivisibleBy (idealPPrimary p (commutatorIdeal R)) ℕ := by
  have hsub : Subsingleton (R ⊗[ℤ] commutatorIdeal R) :=
    ⟨fun a b => by rw [hzero a, hzero b]⟩
  exact abstract_tensor_criterion_forward_of_subsingleton hsub

end PrimarySubgroup

/-! ## Elementary tensor vanishing lemmas -/

section TensorVanishing

variable {R : Type u} [NonUnitalRing R]

/-- The commutator ideal is contained in the torsion ideal of a solution ring. -/
lemma commutatorIdeal_le_torsionIdeal (hbal : BalancedTensorIdentity R) :
    commutatorIdeal R ≤ torsionIdeal R := by
  rw [commutatorIdeal, TwoSidedIdeal.span_le]
  rintro x ⟨⟨a, b⟩, rfl⟩
  exact commutator_mem_torsionIdeal hbal a b

/-- Every element of the commutator ideal of a solution ring has finite
additive order. -/
lemma exists_nsmul_eq_zero_of_mem_commutatorIdeal (hbal : BalancedTensorIdentity R)
    (i : commutatorIdeal R) :
    ∃ n : ℕ, 1 ≤ n ∧ n • i = 0 := by
  have hmem : (i : R) ∈ torsionIdeal R :=
    commutatorIdeal_le_torsionIdeal hbal i.2
  obtain ⟨n, hn1, hni⟩ := exists_nsmul_eq_zero_of_mem_torsionIdeal hmem
  refine ⟨n, hn1, ?_⟩
  apply Subtype.ext
  change n • (i : R) = 0
  exact hni

/-- If `a • x = 0`, `b • y = 0` with `a` and `b` coprime, then `x ⊗ y = 0`.
The proof uses a Bézout identity to write `x` as a multiple of `b • x`. -/
lemma tmul_eq_zero_of_coprime_nsmul_eq_zero {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] {x : M} {y : N} {a b : ℕ} (hab : Nat.Coprime a b)
    (hx : a • x = 0) (hy : b • y = 0) :
    x ⊗ₜ[ℤ] y = 0 := by
  have hbez : (a : ℤ) * (Nat.gcdA a b) + (b : ℤ) * (Nat.gcdB a b) = 1 := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [Nat.coprime_iff_gcd_eq_one.mp hab] at h
    simpa only [Int.natCast_one] using h.symm
  have hxZ : (a : ℤ) • x = 0 := by simpa only [natCast_zsmul] using hx
  have hyZ : (b : ℤ) • y = 0 := by simpa only [natCast_zsmul] using hy
  let A : ℤ := Nat.gcdA a b
  let B : ℤ := Nat.gcdB a b
  have hbez' : (a : ℤ) * A + (b : ℤ) * B = 1 := by simpa only [A, B] using hbez
  have hterm : ((a : ℤ) * A) • x = 0 := by
    rw [mul_comm (a : ℤ) A, mul_smul, hxZ, smul_zero]
  have hdecomp : x = ((b : ℤ) * B) • x := by
    calc
      x = (1 : ℤ) • x := by rw [one_zsmul]
      _ = ((a : ℤ) * A + (b : ℤ) * B) • x := by rw [hbez']
      _ = ((a : ℤ) * A) • x + ((b : ℤ) * B) • x := by rw [add_zsmul]
      _ = 0 + ((b : ℤ) * B) • x := by rw [hterm]
      _ = ((b : ℤ) * B) • x := by rw [zero_add]
  have hlast : ((b : ℤ) * B) • y = 0 := by
    rw [mul_comm (b : ℤ) B, mul_smul, hyZ, smul_zero]
  calc
    x ⊗ₜ[ℤ] y = (((b : ℤ) * B) • x) ⊗ₜ[ℤ] y :=
      congrArg (fun z : M => z ⊗ₜ[ℤ] y) hdecomp
    _ = x ⊗ₜ[ℤ] (((b : ℤ) * B) • y) := TensorProduct.smul_tmul ((b : ℤ) * B) x y
    _ = x ⊗ₜ[ℤ] 0 := by rw [hlast]
    _ = 0 := by rw [TensorProduct.tmul_zero]

/-- Vanishing of a single `p`-primary pure tensor `x ⊗ y` in `R ⊗[ℤ] I(R)`
when either the `p`-primary subgroup of `R` or that of `I(R)` is divisible. -/
lemma tmul_eq_zero_of_pPrimary_divisible {p : ℕ} (hp : Nat.Prime p)
    {x : R} {y : commutatorIdeal R}
    (hdiv : IsDivisibleBy (pPrimarySubgroup p R) ℕ ∨
      IsDivisibleBy (idealPPrimary p (commutatorIdeal R)) ℕ)
    (hx : ∃ e : ℕ, p ^ e • x = 0)
    (hy : ∃ f : ℕ, p ^ f • y = 0) :
    x ⊗ₜ[ℤ] y = 0 := by
  rcases hdiv with hdivT | hdivI
  · -- Case 1: the `p`-primary subgroup of `R` is divisible.
    obtain ⟨f, hfy⟩ := hy
    have hxmem : x ∈ pPrimarySubgroup p R := ⟨hx.choose, hx.choose_spec⟩
    obtain ⟨x', hx'⟩ := hdivT.exists_div (a := ⟨x, hxmem⟩) (n := p ^ f)
      (pow_ne_zero f hp.ne_zero)
    have hxval : p ^ f • (x' : R) = x := by
      have hh := congrArg Subtype.val hx'
      change (p ^ f • (x' : R)) = x at hh
      exact hh
    calc
      x ⊗ₜ[ℤ] y = ((p ^ f • (x' : R)) ⊗ₜ[ℤ] y) := by rw [hxval]
      _ = (x' : R) ⊗ₜ[ℤ] (p ^ f • y) :=
        TensorProduct.smul_tmul (p ^ f) (x' : R) y
      _ = 0 := by rw [hfy, TensorProduct.tmul_zero]
  · -- Case 2: the `p`-primary part of `I(R)` is divisible.
    obtain ⟨e, hxe⟩ := hx
    obtain ⟨f, hfy⟩ := hy
    have hyval : p ^ f • (y : R) = 0 := by
      have hh := congrArg (fun z : commutatorIdeal R => (z : R)) hfy
      change (p ^ f • (y : R)) = (0 : R) at hh
      exact hh
    have hymem : y ∈ idealPPrimary p (commutatorIdeal R) := by
      rw [mem_idealPPrimary_iff]
      exact ⟨f, hyval⟩
    obtain ⟨y', hy'⟩ := hdivI.exists_div (a := ⟨y, hymem⟩) (n := p ^ e)
      (pow_ne_zero e hp.ne_zero)
    have hy'val : p ^ e • (y' : commutatorIdeal R) = y := by
      have hh := congrArg (fun z : idealPPrimary p (commutatorIdeal R) =>
        (z : commutatorIdeal R)) hy'
      change (p ^ e • (y' : commutatorIdeal R)) = y at hh
      exact hh
    calc
      x ⊗ₜ[ℤ] y = x ⊗ₜ[ℤ] ((p ^ e • (y' : commutatorIdeal R))) := by rw [hy'val]
      _ = ((p ^ e • x) ⊗ₜ[ℤ] (y' : commutatorIdeal R)) :=
        (TensorProduct.smul_tmul (p ^ e) x (y' : commutatorIdeal R)).symm
      _ = 0 := by rw [hxe, TensorProduct.zero_tmul]

/-- Under the divisibility hypothesis at every prime, every pure tensor
`x ⊗ y` with `x ∈ T(R)` and `y ∈ I(R)` vanishes in `R ⊗[ℤ] I(R)`.

Proof: decompose `x` and `y` into finitely many `p`-primary components.  For
two components of distinct primes the tensor vanishes by coprimality; for
components of the same prime `p` it vanishes by the divisibility hypothesis at
`p` and the previous lemma. -/
lemma tmul_eq_zero_of_abstract_tensor_hyp (hbal : BalancedTensorIdentity R)
    (hdiv : ∀ p : ℕ, Nat.Prime p →
      IsDivisibleBy (pPrimarySubgroup p R) ℕ ∨
        IsDivisibleBy (idealPPrimary p (commutatorIdeal R)) ℕ)
    {x : R} (hx : x ∈ torsionIdeal R) (y : commutatorIdeal R) :
    x ⊗ₜ[ℤ] y = 0 := by
  obtain ⟨n, hn1, hnx⟩ := exists_nsmul_eq_zero_of_mem_torsionIdeal hx
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn1)
  obtain ⟨m, hm1, hmy⟩ := exists_nsmul_eq_zero_of_mem_commutatorIdeal hbal y
  have hm0 : m ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm1)
  obtain ⟨S, c, hSprime, _, hSkill, _, hSsum⟩ :=
    exists_prime_primary_decomp (M := R) n x hn0 hnx
  obtain ⟨T, d, hTprime, _, hTkill, _, hTsum⟩ :=
    exists_prime_primary_decomp (M := commutatorIdeal R) m y hm0 hmy
  have hexp : x ⊗ₜ[ℤ] y = ∑ p ∈ S, ∑ q ∈ T, c p ⊗ₜ[ℤ] d q := by
    rw [hSsum, hTsum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl ?_
    intro p hpS
    rw [TensorProduct.tmul_sum]
  rw [hexp]
  refine Finset.sum_eq_zero ?_
  intro p hpS
  refine Finset.sum_eq_zero ?_
  intro q hqT
  by_cases hpq : p = q
  · subst q
    exact tmul_eq_zero_of_pPrimary_divisible (hSprime p hpS)
      (hdiv p (hSprime p hpS)) (hSkill p hpS) (hTkill p hqT)
  · have hcop : Nat.Coprime (p ^ (hSkill p hpS).choose)
        (q ^ (hTkill q hqT).choose) :=
      ((Nat.coprime_primes (hSprime p hpS) (hTprime q hqT)).mpr hpq).pow _ _
    exact tmul_eq_zero_of_coprime_nsmul_eq_zero hcop
      (hSkill p hpS).choose_spec (hTkill q hqT).choose_spec

end TensorVanishing

/-! ## The reverse direction and the main criterion -/

section MainTheorem

variable {R : Type u} [NonUnitalRing R]

/-- `A ⊗ I = 0` for `A = R/T(R)` and `I = I(R)` is a subsingleton. -/
lemma subsingleton_tensor_torsionQuotient_commutator (hbal : BalancedTensorIdentity R) :
    Subsingleton ((R ⧸ torsionSubmodule R) ⊗[ℤ] commutatorSubmodule R) := by
  refine ⟨fun z w => ?_⟩
  have hz : z = 0 := by
    refine TensorProduct.inductionOn z ?_ ?_
    · intro x j
      obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective (torsionSubmodule R) x
      exact A_tensor_I_zero hbal a' j
    · intro z₁ z₂ h₁ h₂
      rw [h₁, h₂, add_zero]
  have hw : w = 0 := by
    refine TensorProduct.inductionOn w ?_ ?_
    · intro x j
      obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective (torsionSubmodule R) x
      exact A_tensor_I_zero hbal a' j
    · intro z₁ z₂ h₁ h₂
      rw [h₁, h₂, add_zero]
  rw [hz, hw]

/-- The inclusion of `T(R)` into `R`, tensored with `I(R)`, kills every
element of `T(R) ⊗ I(R)` under the divisibility hypothesis. -/
lemma rTensor_torsion_subtype_eq_zero (hbal : BalancedTensorIdentity R)
    (hdiv : ∀ p : ℕ, Nat.Prime p →
      IsDivisibleBy (pPrimarySubgroup p R) ℕ ∨
        IsDivisibleBy (idealPPrimary p (commutatorIdeal R)) ℕ) :
    ∀ y : torsionSubmodule R ⊗[ℤ] commutatorSubmodule R,
      LinearMap.rTensor (commutatorSubmodule R) (torsionSubmodule R).subtype y = 0 := by
  intro y
  refine TensorProduct.inductionOn y ?_ ?_
  · intro t j
    rw [LinearMap.rTensor_tmul]
    exact tmul_eq_zero_of_abstract_tensor_hyp hbal hdiv
      ((mem_torsionIdeal _).mpr (mem_torsionSubmodule.mp t.2)) j
  · intro y₁ y₂ h₁ h₂
    rw [map_add, h₁, h₂, add_zero]

/-- Reverse implication of the abstract tensor criterion: if at every prime
`p` the subgroup `T_p(R)` or the subgroup `I_p(R)` is divisible, then
`R ⊗[ℤ] I(R)` is trivial. -/
theorem abstract_tensor_criterion_backward (hbal : BalancedTensorIdentity R)
    (hdiv : ∀ p : ℕ, Nat.Prime p →
      IsDivisibleBy (pPrimarySubgroup p R) ℕ ∨
        IsDivisibleBy (idealPPrimary p (commutatorIdeal R)) ℕ) :
    Subsingleton (R ⊗[ℤ] commutatorIdeal R) := by
  refine ⟨fun z w => ?_⟩
  let T := torsionSubmodule R
  let I := commutatorSubmodule R
  let q := Submodule.mkQ T
  have hAI : Subsingleton ((R ⧸ T) ⊗[ℤ] I) :=
    subsingleton_tensor_torsionQuotient_commutator hbal
  have hker : LinearMap.ker (LinearMap.rTensor I q) =
      LinearMap.range (LinearMap.rTensor I T.subtype) := by
    simpa only using (rTensor_mkQ I T)
  let zI : R ⊗[ℤ] I := z
  let wI : R ⊗[ℤ] I := w
  have hz0 : zI = 0 := by
    have hzker : LinearMap.rTensor I q zI = 0 :=
      Subsingleton.elim (LinearMap.rTensor I q zI) 0
    have hzmem : zI ∈ LinearMap.ker (LinearMap.rTensor I q) := hzker
    rw [hker] at hzmem
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hzmem
    have hkill := rTensor_torsion_subtype_eq_zero hbal hdiv y
    calc
      zI = LinearMap.rTensor I T.subtype y := hy.symm
      _ = 0 := hkill
  have hw0 : wI = 0 := by
    have hwker : LinearMap.rTensor I q wI = 0 :=
      Subsingleton.elim (LinearMap.rTensor I q wI) 0
    have hwmem : wI ∈ LinearMap.ker (LinearMap.rTensor I q) := hwker
    rw [hker] at hwmem
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hwmem
    have hkill := rTensor_torsion_subtype_eq_zero hbal hdiv y
    calc
      wI = LinearMap.rTensor I T.subtype y := hy.symm
      _ = 0 := hkill
  exact hz0.trans hw0.symm

/-- Theorem `thm:abstract-tensor-criterion` (P45 Theorem 3.2): for a solution
ring `R`, the abstract tensor product `R ⊗[ℤ] I(R)` is trivial if and only if
for every prime `p`, the `p`-primary subgroup `T_p(R)` or the `p`-primary part
`I_p(R)` of the commutator ideal is divisible by all natural numbers. -/
theorem thm_abstract_tensor_criterion (hbal : BalancedTensorIdentity R) :
    Subsingleton (R ⊗[ℤ] commutatorIdeal R) ↔
      ∀ p : ℕ, Nat.Prime p →
        IsDivisibleBy (pPrimarySubgroup p R) ℕ ∨
          IsDivisibleBy (idealPPrimary p (commutatorIdeal R)) ℕ := by
  constructor
  · intro hsub
    exact abstract_tensor_criterion_forward_of_subsingleton hsub
  · intro hdiv
    exact abstract_tensor_criterion_backward hbal hdiv

/-- Literal additive form of `thm:abstract-tensor-criterion`: every element of
`R ⊗[ℤ] I(R)` vanishes. -/
theorem thm_abstract_tensor_criterion_of_forall_eq_zero
    (hbal : BalancedTensorIdentity R) :
    (∀ z : R ⊗[ℤ] commutatorIdeal R, z = 0) ↔
      ∀ p : ℕ, Nat.Prime p →
        IsDivisibleBy (pPrimarySubgroup p R) ℕ ∨
          IsDivisibleBy (idealPPrimary p (commutatorIdeal R)) ℕ := by
  constructor
  · intro hz
    exact abstract_tensor_criterion_forward_of_forall_eq_zero hz
  · intro hdiv z
    have hsub := (thm_abstract_tensor_criterion hbal).mpr hdiv
    exact Subsingleton.elim z 0

/-- In a torsion-free solution ring, `R ⊗[ℤ] I(R)` is trivial (abstract
tensor vanishing form of `cor:torsion-free-abstract`). -/
theorem cor_torsion_free_abstract_tensor_zero [IsAddTorsionFree R]
    (hbal : BalancedTensorIdentity R) :
    Subsingleton (R ⊗[ℤ] commutatorIdeal R) := by
  refine subsingleton_tensor_of_tmul_zero ?_
  intro x y
  have hy0 : y = 0 := by
    apply Subtype.ext
    have hybot : (y : R) ∈ (⊥ : TwoSidedIdeal R) := by
      rw [← (cor_torsion_free_abstract hbal).1]
      exact y.2
    exact (TwoSidedIdeal.mem_bot R).mp hybot
  rw [hy0, TensorProduct.tmul_zero]

/-- In a torsion-free solution ring, the canonical map
`R ⊗[ℤ] I(R) → R ⊗[ℤ] R` is injective, since `R` is flat over `ℤ`. -/
theorem cor_torsion_free_abstract_injective [IsAddTorsionFree R]
    (_hbal : BalancedTensorIdentity R) :
    Function.Injective (LinearMap.lTensor R (commutatorSubmodule R).subtype) := by
  haveI : Module.Flat ℤ R := by
    haveI : Module.IsTorsionFree ℤ R := moduleIsTorsionFree_int_of_isAddTorsionFree
    infer_instance
  exact Module.Flat.lTensor_preserves_injective_linearMap
    (commutatorSubmodule R).subtype Subtype.val_injective

/-- Combined form of `cor:torsion-free-abstract` (P45 Corollary 3.4): a
torsion-free solution ring has trivial commutator ideal, trivial abstract
tensor product with its commutator ideal, and the canonical map to `R ⊗ R` is
injective. -/
theorem cor_torsion_free_abstract_full [IsAddTorsionFree R]
    (hbal : BalancedTensorIdentity R) :
    commutatorIdeal R = ⊥ ∧
      Subsingleton (R ⊗[ℤ] commutatorIdeal R) ∧
      Function.Injective (LinearMap.lTensor R (commutatorSubmodule R).subtype) :=
  ⟨(cor_torsion_free_abstract hbal).1,
    cor_torsion_free_abstract_tensor_zero hbal,
    cor_torsion_free_abstract_injective hbal⟩

end MainTheorem

end Zpd.BalancedTensorRing
