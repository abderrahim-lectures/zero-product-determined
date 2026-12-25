import Research.Zpd.BalancedTensorAbstract
import Research.Zpd.BalancedTensorPrimary

/-!
# Reduced classification for balanced nonunital rings

This file formalizes Theorem 4.4 of `results/p48-a10-reduced-torsion.md`
(the item `thm:reduced-classification`).  Let `T` be a `p`-primary torsion
abelian group and let `K = ulmSubgroup T = ⋂_{n ≥ 1} nT` be its first Ulm
subgroup.  Suppose `T` carries a (not necessarily unital) ring structure
satisfying the balanced tensor identity and `R² ⊆ K`.  Then:

* `K` annihilates `T` on both sides, `R³ = 0`, and the only idempotent is `0`;
* multiplication descends to a `ℤ`-bilinear (equivalently biadditive) map
  `β : (T / K) →+ ((T / K) →+ K)` with `β (mk a) (mk b) = a * b`;
* conversely every such `β` defines an associative nonunital ring structure
  on `T` satisfying the balanced tensor identity and with `R² ⊆ K`;
* in both directions, `R²` is the range of `β`, `[R,R]` is the additive span
  of the antisymmetric values `β x y - β y x`, and the two-sided commutator
  ideal `I(R)` equals `[R,R] ⊆ R² ⊆ K`.

All declarations live in `Zpd.BalancedTensorRing` and reuse the existing
definitions `ulmSubgroup`, `prodAddSubgroup`, `commutatorSubgroup`,
`commutatorIdeal`, `BalancedTensorIdentity`, and `PPrimary`.
-/

open scoped TensorProduct

namespace Zpd.BalancedTensorRing

universe u

/-! ## Torsion additive groups and annihilation by the Ulm subgroup -/

section Basic

/-- An additively torsion abelian group: every element has finite positive
additive order. -/
def IsTorsionAddGroup (T : Type u) [AddCommGroup T] : Prop :=
  ∀ x : T, ∃ m : ℕ, 1 ≤ m ∧ m • x = 0

/-- A `p`-primary torsion group is additively torsion when `p` is prime. -/
lemma isTorsionAddGroup_of_pprimary {p : ℕ} (hp : p.Prime) {T : Type u}
    [AddCommGroup T] (h : PPrimary p T) : IsTorsionAddGroup T := by
  intro x
  obtain ⟨e, he⟩ := h x
  exact ⟨p ^ e, Nat.one_le_iff_ne_zero.mpr (pow_ne_zero e hp.ne_zero), he⟩

end Basic

section ScalarMultiplication

variable {T : Type u} [NonUnitalRing T]

/-- Natural scalar multiplication distributes over multiplication on the
left: `(n • a) * b = n • (a * b)`. -/
lemma nsmul_mul_eq (n : ℕ) (a b : T) :
    (n • a) * b = n • (a * b) := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, zero_mul]
  | succ n ih => rw [succ_nsmul, add_mul, ih, succ_nsmul]

/-- Natural scalar multiplication distributes over multiplication on the
right: `a * (n • b) = n • (a * b)`. -/
lemma mul_nsmul_eq (n : ℕ) (a b : T) :
    a * (n • b) = n • (a * b) := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, mul_zero]
  | succ n ih => rw [succ_nsmul, mul_add, ih, succ_nsmul]

end ScalarMultiplication

section Annihilation

variable {T : Type u}

/-- An element of the first Ulm subgroup annihilates `T` on the left in any
nonunital ring whose additive group is torsion. -/
lemma ulm_mul_eq_zero [NonUnitalRing T] (htor : IsTorsionAddGroup T)
    {k : T} (hk : k ∈ ulmSubgroup T) (r : T) : k * r = 0 := by
  obtain ⟨m, hm1, hmr⟩ := htor r
  obtain ⟨s, hs⟩ := (mem_ulmSubgroup.mp hk) m hm1
  calc
    k * r = (m • s) * r := by rw [hs]
    _ = m • (s * r) := nsmul_mul_eq m s r
    _ = s * (m • r) := (mul_nsmul_eq m s r).symm
    _ = s * 0 := by rw [hmr]
    _ = 0 := mul_zero s

/-- An element of the first Ulm subgroup annihilates `T` on the right in any
nonunital ring whose additive group is torsion. -/
lemma ulm_mul_eq_zero_right [NonUnitalRing T] (htor : IsTorsionAddGroup T)
    {k : T} (hk : k ∈ ulmSubgroup T) (r : T) : r * k = 0 := by
  obtain ⟨m, hm1, hmr⟩ := htor r
  obtain ⟨s, hs⟩ := (mem_ulmSubgroup.mp hk) m hm1
  calc
    r * k = r * (m • s) := by rw [hs]
    _ = m • (r * s) := mul_nsmul_eq m r s
    _ = (m • r) * s := (nsmul_mul_eq m r s).symm
    _ = 0 * s := by rw [hmr]
    _ = 0 := zero_mul s

/-- If every product lies in `K(T)` and `T` is additively torsion, then every
triple product vanishes. -/
lemma triple_mul_eq_zero [NonUnitalRing T] (htor : IsTorsionAddGroup T)
    (hsq : ∀ a b : T, a * b ∈ ulmSubgroup T) (a b c : T) :
    (a * b) * c = 0 :=
  ulm_mul_eq_zero htor (hsq a b) c

/-- Under the same hypotheses, the only idempotent of `T` is zero. -/
lemma idempotent_eq_zero [NonUnitalRing T] (htor : IsTorsionAddGroup T)
    (hsq : ∀ a b : T, a * b ∈ ulmSubgroup T) {e : T} (he : e * e = e) :
    e = 0 := by
  have h := triple_mul_eq_zero htor hsq e e e
  rw [he] at h
  exact he.symm.trans h

end Annihilation

/-! ## Tensor-nullity of the Ulm subgroup and the balanced identity -/

section TensorNull

variable {T : Type u} [AddCommGroup T]

/-- Tensor-null lemma: in an additively torsion abelian group, every element
of the first Ulm subgroup is tensor-null on both sides against every element. -/
lemma tensor_null_of_mem_ulm (htor : IsTorsionAddGroup T)
    {u : T} (hu : u ∈ ulmSubgroup T) (z : T) :
    u ⊗ₜ[ℤ] z = 0 ∧ z ⊗ₜ[ℤ] u = 0 := by
  obtain ⟨m, hm1, hmz⟩ := htor z
  obtain ⟨v, hv⟩ := (mem_ulmSubgroup.mp hu) m hm1
  have hvz : (m : ℤ) • v = u := by
    rw [natCast_zsmul]
    exact hv
  have hmzz : (m : ℤ) • z = 0 := by
    rw [natCast_zsmul]
    exact hmz
  constructor
  · calc
      u ⊗ₜ[ℤ] z = ((m : ℤ) • v) ⊗ₜ[ℤ] z := by rw [hvz]
      _ = v ⊗ₜ[ℤ] ((m : ℤ) • z) := TensorProduct.smul_tmul (m : ℤ) v z
      _ = 0 := by rw [hmzz, TensorProduct.tmul_zero]
  · calc
      z ⊗ₜ[ℤ] u = z ⊗ₜ[ℤ] ((m : ℤ) • v) := by rw [hvz]
      _ = ((m : ℤ) • z) ⊗ₜ[ℤ] v :=
        (TensorProduct.smul_tmul (m : ℤ) z v).symm
      _ = 0 := by rw [hmzz, TensorProduct.zero_tmul]

end TensorNull

section TensorNullRing

variable {T : Type u}

/-- If every product lies in `K(T)` and `T` is additively torsion, then the
balanced tensor identity holds automatically. -/
lemma balanced_of_products_mem_ulm [NonUnitalRing T]
    (htor : IsTorsionAddGroup T)
    (hsq : ∀ a b : T, a * b ∈ ulmSubgroup T) :
    BalancedTensorIdentity T := by
  intro a b c
  have h1 : (a * b) ⊗ₜ[ℤ] c = 0 :=
    (tensor_null_of_mem_ulm htor (hsq a b) c).1
  have h2 : a ⊗ₜ[ℤ] (b * c) = 0 :=
    (tensor_null_of_mem_ulm htor (hsq b c) a).2
  rw [h1, h2]

end TensorNullRing

/-! ## Descent of multiplication to `T / K` -/

section Descent

variable {T : Type u}

/-- For fixed `a`, the additive homomorphism `b ↦ a * b` viewed with values
in `K` (using `hsq`). -/
noncomputable def mulRightHom [NonUnitalRing T] (K : AddSubgroup T)
    (hsq : ∀ a b : T, a * b ∈ K) (a : T) : T →+ K where
  toFun b := ⟨a * b, hsq a b⟩
  map_zero' := by
    apply Subtype.ext
    change a * 0 = 0
    rw [mul_zero]
  map_add' b c := by
    apply Subtype.ext
    change a * (b + c) = a * b + a * c
    rw [mul_add]

/-- For fixed `a`, the homomorphism `b ↦ a * b` descends to `T / K` when
every element of `K` kills `T` on the right. -/
noncomputable def mulRightQuotHom [NonUnitalRing T] (K : AddSubgroup T)
    (hsq : ∀ a b : T, a * b ∈ K)
    (hann_right : ∀ k : T, k ∈ K → ∀ r : T, r * k = 0) (a : T) :
    (T ⧸ K) →+ K :=
  QuotientAddGroup.lift K (mulRightHom K hsq a) (by
    intro k hk
    change mulRightHom K hsq a k = 0
    apply Subtype.ext
    change a * k = 0
    exact hann_right k hk a)

/-- Evaluation of `mulRightQuotHom` on a quotient class. -/
@[simp] lemma mulRightQuotHom_mk [NonUnitalRing T] (K : AddSubgroup T)
    (hsq : ∀ a b : T, a * b ∈ K)
    (hann_right : ∀ k : T, k ∈ K → ∀ r : T, r * k = 0)
    (a b : T) :
    mulRightQuotHom K hsq hann_right a (QuotientAddGroup.mk' K b) =
      mulRightHom K hsq a b := by
  exact QuotientAddGroup.lift_mk' (N := K)
    (φ := mulRightHom K hsq a)
    (HN := by
      intro k hk
      change mulRightHom K hsq a k = 0
      apply Subtype.ext
      change a * k = 0
      exact hann_right k hk a) b

/-- The additive map `a ↦ (b ↦ ⟨a * b, _⟩)` before factoring out `K`. -/
noncomputable def betaUnliftedHom [NonUnitalRing T] (K : AddSubgroup T)
    (hsq : ∀ a b : T, a * b ∈ K)
    (hann_right : ∀ k : T, k ∈ K → ∀ r : T, r * k = 0) :
    T →+ ((T ⧸ K) →+ K) where
  toFun a := mulRightQuotHom K hsq hann_right a
  map_zero' := by
    refine QuotientAddGroup.addMonoidHom_ext K ?_
    refine AddMonoidHom.ext fun b => ?_
    change mulRightQuotHom K hsq hann_right 0
      (QuotientAddGroup.mk' K b) = 0
    rw [mulRightQuotHom_mk]
    apply Subtype.ext
    change 0 * b = 0
    rw [zero_mul]
  map_add' a₁ a₂ := by
    refine QuotientAddGroup.addMonoidHom_ext K ?_
    refine AddMonoidHom.ext fun b => ?_
    change mulRightQuotHom K hsq hann_right (a₁ + a₂)
      (QuotientAddGroup.mk' K b) =
      mulRightQuotHom K hsq hann_right a₁ (QuotientAddGroup.mk' K b) +
        mulRightQuotHom K hsq hann_right a₂ (QuotientAddGroup.mk' K b)
    rw [mulRightQuotHom_mk, mulRightQuotHom_mk, mulRightQuotHom_mk]
    apply Subtype.ext
    change (a₁ + a₂) * b = a₁ * b + a₂ * b
    rw [add_mul]

/-- The descended biadditive map `β : T / K →+ (T / K →+ K)` with
`β (mk a) (mk b) = a * b`. -/
noncomputable def descendedBeta [NonUnitalRing T] (K : AddSubgroup T)
    (hsq : ∀ a b : T, a * b ∈ K)
    (hann_left : ∀ k : T, k ∈ K → ∀ r : T, k * r = 0)
    (hann_right : ∀ k : T, k ∈ K → ∀ r : T, r * k = 0) :
    (T ⧸ K) →+ ((T ⧸ K) →+ K) :=
  QuotientAddGroup.lift K (betaUnliftedHom K hsq hann_right) (by
    intro k hk
    change betaUnliftedHom K hsq hann_right k = 0
    refine QuotientAddGroup.addMonoidHom_ext K ?_
    refine AddMonoidHom.ext fun b => ?_
    change mulRightQuotHom K hsq hann_right k
      (QuotientAddGroup.mk' K b) = 0
    rw [mulRightQuotHom_mk]
    apply Subtype.ext
    change k * b = 0
    exact hann_left k hk b)

/-- Evaluation of `descendedBeta` on quotient classes. -/
@[simp] lemma descendedBeta_mk [NonUnitalRing T] (K : AddSubgroup T)
    (hsq : ∀ a b : T, a * b ∈ K)
    (hann_left : ∀ k : T, k ∈ K → ∀ r : T, k * r = 0)
    (hann_right : ∀ k : T, k ∈ K → ∀ r : T, r * k = 0) (a b : T) :
    descendedBeta K hsq hann_left hann_right
      (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b) =
      ⟨a * b, hsq a b⟩ := by
  unfold descendedBeta
  rw [QuotientAddGroup.mk'_apply]
  rw [QuotientAddGroup.lift_mk']
  change mulRightQuotHom K hsq hann_right a
      (QuotientAddGroup.mk' K b) = ⟨a * b, hsq a b⟩
  rw [mulRightQuotHom_mk]
  apply Subtype.ext
  rfl

/-- Coercion to `T` of the descended β on quotient classes. -/
lemma descendedBeta_mk_coe [NonUnitalRing T] (K : AddSubgroup T)
    (hsq : ∀ a b : T, a * b ∈ K)
    (hann_left : ∀ k : T, k ∈ K → ∀ r : T, k * r = 0)
    (hann_right : ∀ k : T, k ∈ K → ∀ r : T, r * k = 0) (a b : T) :
    ((descendedBeta K hsq hann_left hann_right
      (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b) : K) : T) =
      a * b := by
  rw [descendedBeta_mk]

/-- The explicit descended β in the torsion setting when `K = K(T)`. -/
noncomputable def descendedBetaOf [NonUnitalRing T] (K : AddSubgroup T)
    (hK : K = ulmSubgroup T) (htor : IsTorsionAddGroup T)
    (hsq : ∀ a b : T, a * b ∈ K) :
    (T ⧸ K) →+ ((T ⧸ K) →+ K) :=
  descendedBeta K hsq
    (fun k hk r => by
      rw [hK] at hk
      exact ulm_mul_eq_zero htor hk r)
    (fun k hk r => by
      rw [hK] at hk
      exact ulm_mul_eq_zero_right htor hk r)

/-- Coercion to `T` of `descendedBetaOf` on quotient classes. -/
lemma descendedBetaOf_mk_coe [NonUnitalRing T] (K : AddSubgroup T)
    (hK : K = ulmSubgroup T) (htor : IsTorsionAddGroup T)
    (hsq : ∀ a b : T, a * b ∈ K) (a b : T) :
    ((descendedBetaOf K hK htor hsq
      (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b) : K) : T) =
      a * b :=
  descendedBeta_mk_coe K hsq _ _ a b

end Descent

/-! ## Constructing a ring structure from a biadditive map -/

section Construction

variable {T : Type u} [AddCommGroup T]

/-- The quotient class map `T → T / K` sends elements of `K` to zero. -/
lemma mkQ_eq_zero_of_mem (K : AddSubgroup T) {k : T} (hk : k ∈ K) :
    QuotientAddGroup.mk' K k = 0 := by
  simpa only [QuotientAddGroup.mk'_apply] using
    (QuotientAddGroup.eq_zero_iff (N := K) k).mpr hk

/-- Multiplication on `T` defined from a biadditive map
`β : (T / K) →+ (T / K →+ K)` by `a * b = β (mk a) (mk b)`. -/
noncomputable def mulOfBeta (K : AddSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K)) (a b : T) : T :=
  ((β (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b) : K) : T)

/-- Every value of `mulOfBeta` lies in `K`. -/
lemma mulOfBeta_mem (K : AddSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K)) (a b : T) :
    mulOfBeta K β a b ∈ K := by
  change ((β (QuotientAddGroup.mk' K a)
    (QuotientAddGroup.mk' K b) : K) : T) ∈ K
  exact (β (QuotientAddGroup.mk' K a)
    (QuotientAddGroup.mk' K b)).2

/-- Elements of `K` kill `mulOfBeta` on the left. -/
lemma mulOfBeta_eq_zero_left (K : AddSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K)) {k : T} (hk : k ∈ K) (r : T) :
    mulOfBeta K β k r = 0 := by
  change ((β (QuotientAddGroup.mk' K k)
    (QuotientAddGroup.mk' K r) : K) : T) = 0
  rw [mkQ_eq_zero_of_mem K hk]
  rw [map_zero β]
  change ((0 : K) : T) = 0
  rfl

/-- Elements of `K` kill `mulOfBeta` on the right. -/
lemma mulOfBeta_eq_zero_right (K : AddSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K)) {k : T} (hk : k ∈ K) (r : T) :
    mulOfBeta K β r k = 0 := by
  change ((β (QuotientAddGroup.mk' K r)
    (QuotientAddGroup.mk' K k) : K) : T) = 0
  rw [mkQ_eq_zero_of_mem K hk]
  rw [map_zero (β (QuotientAddGroup.mk' K r))]
  change ((0 : K) : T) = 0
  rfl

/-- `mulOfBeta K β 0 b = 0`. -/
lemma mulOfBeta_zero_left (K : AddSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K)) (b : T) :
    mulOfBeta K β 0 b = 0 :=
  mulOfBeta_eq_zero_left K β K.zero_mem b

/-- `mulOfBeta K β a 0 = 0`. -/
lemma mulOfBeta_zero_right (K : AddSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K)) (a : T) :
    mulOfBeta K β a 0 = 0 :=
  mulOfBeta_eq_zero_right K β K.zero_mem a

/-- Additivity of `mulOfBeta` in the first argument. -/
lemma mulOfBeta_add_left (K : AddSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K)) (a₁ a₂ b : T) :
    mulOfBeta K β (a₁ + a₂) b =
      mulOfBeta K β a₁ b + mulOfBeta K β a₂ b := by
  change ((β (QuotientAddGroup.mk' K (a₁ + a₂))
      (QuotientAddGroup.mk' K b) : K) : T) =
    ((β (QuotientAddGroup.mk' K a₁) (QuotientAddGroup.mk' K b) : K) : T) +
      ((β (QuotientAddGroup.mk' K a₂)
        (QuotientAddGroup.mk' K b) : K) : T)
  rw [map_add (QuotientAddGroup.mk' K) a₁ a₂]
  rw [map_add β (QuotientAddGroup.mk' K a₁) (QuotientAddGroup.mk' K a₂)]
  change (((β (QuotientAddGroup.mk' K a₁) +
      β (QuotientAddGroup.mk' K a₂))
      (QuotientAddGroup.mk' K b) : K) : T) =
    ((β (QuotientAddGroup.mk' K a₁) (QuotientAddGroup.mk' K b) : K) : T) +
      ((β (QuotientAddGroup.mk' K a₂)
        (QuotientAddGroup.mk' K b) : K) : T)
  rfl

/-- Additivity of `mulOfBeta` in the second argument. -/
lemma mulOfBeta_add_right (K : AddSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K)) (a b₁ b₂ : T) :
    mulOfBeta K β a (b₁ + b₂) =
      mulOfBeta K β a b₁ + mulOfBeta K β a b₂ := by
  change ((β (QuotientAddGroup.mk' K a)
      (QuotientAddGroup.mk' K (b₁ + b₂)) : K) : T) =
    ((β (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b₁) : K) : T) +
      ((β (QuotientAddGroup.mk' K a)
        (QuotientAddGroup.mk' K b₂) : K) : T)
  rw [map_add (QuotientAddGroup.mk' K) b₁ b₂]
  rw [map_add (β (QuotientAddGroup.mk' K a))
    (QuotientAddGroup.mk' K b₁) (QuotientAddGroup.mk' K b₂)]
  rfl

/-- Associativity of `mulOfBeta`: all products lie in `K`, which annihilates
`mulOfBeta` on both sides. -/
lemma mulOfBeta_assoc (K : AddSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K)) (a b c : T) :
    mulOfBeta K β (mulOfBeta K β a b) c =
      mulOfBeta K β a (mulOfBeta K β b c) := by
  rw [mulOfBeta_eq_zero_left K β (mulOfBeta_mem K β a b) c]
  rw [mulOfBeta_eq_zero_right K β (mulOfBeta_mem K β b c) a]

/-- The `NonUnitalRing` structure on `T` associated to a biadditive map
`β : (T / K) →+ (T / K →+ K)`. -/
@[instance_reducible] noncomputable def nonUnitalRingOfBeta (K : AddSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K)) : NonUnitalRing T where
  mul := mulOfBeta K β
  mul_assoc := fun a b c => mulOfBeta_assoc K β a b c
  zero_mul := fun b => mulOfBeta_zero_left K β b
  mul_zero := fun a => mulOfBeta_zero_right K β a
  left_distrib := fun a b c => mulOfBeta_add_right K β a b c
  right_distrib := fun a b c => mulOfBeta_add_left K β a b c

/-- Multiplication in `nonUnitalRingOfBeta` is `mulOfBeta`. -/
@[simp] lemma nonUnitalRingOfBeta_mul (K : AddSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K)) (a b : T) :
    letI : NonUnitalRing T := nonUnitalRingOfBeta K β
    a * b = mulOfBeta K β a b := by
  rfl

end Construction

/-! ## Squares, commutators, and the commutator ideal -/

section RingInvariants

variable {T : Type u}

/-- View a two-sided ideal as an additive subgroup. -/
def twoSidedIdealToAddSubgroup [NonUnitalRing T] (I : TwoSidedIdeal T) :
    AddSubgroup T where
  carrier := (I : Set T)
  zero_mem' := I.zero_mem
  add_mem' := fun hx hy => I.add_mem hx hy
  neg_mem' := fun hx => I.neg_mem hx

/-- The additive subgroup generated by all values of a biadditive map `β`. -/
noncomputable def betaRange [AddCommGroup T] (K : AddSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K)) : AddSubgroup T :=
  AddSubgroup.closure (Set.range (fun q : (T ⧸ K) × (T ⧸ K) =>
    ((β q.1 q.2 : K) : T)))

/-- The additive subgroup generated by the values
`β x y - β y x` of a biadditive map `β`. -/
noncomputable def betaCommutatorSpan [AddCommGroup T] (K : AddSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K)) : AddSubgroup T :=
  AddSubgroup.closure (Set.range (fun q : (T ⧸ K) × (T ⧸ K) =>
    ((β q.1 q.2 - β q.2 q.1 : K) : T)))

/-- A biadditive map on `T / K` is determined by its values on products:
if two biadditive maps both send `(mk a, mk b)` to `a * b`, then they agree. -/
lemma beta_ext_of_eval [NonUnitalRing T] (K : AddSubgroup T)
    (β₁ β₂ : (T ⧸ K) →+ ((T ⧸ K) →+ K))
    (h₁ : ∀ a b : T,
      ((β₁ (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b) : K) : T) =
        a * b)
    (h₂ : ∀ a b : T,
      ((β₂ (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b) : K) : T) =
        a * b) :
    β₁ = β₂ := by
  refine AddMonoidHom.ext fun q₁ => ?_
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective K q₁
  refine AddMonoidHom.ext fun q₂ => ?_
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective K q₂
  apply Subtype.ext
  rw [h₁ a b, h₂ a b]

/-- The descended β is the unique biadditive map whose value on
`(mk a, mk b)` is `a * b`. -/
lemma descendedBetaOf_unique [NonUnitalRing T] (K : AddSubgroup T)
    (hK : K = ulmSubgroup T) (htor : IsTorsionAddGroup T)
    (hsq : ∀ a b : T, a * b ∈ K)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K))
    (hβ : ∀ a b : T,
      ((β (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b) : K) : T) =
        a * b) :
    β = descendedBetaOf K hK htor hsq :=
  beta_ext_of_eval K β (descendedBetaOf K hK htor hsq) hβ
    (fun a b => descendedBetaOf_mk_coe K hK htor hsq a b)

/-- If `a * b = β (mk a) (mk b)`, then `R²` is the subgroup generated by the
values of `β`. -/
lemma prodAddSubgroup_eq_betaRange [NonUnitalRing T] (K : AddSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K))
    (hβ : ∀ a b : T,
      ((β (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b) : K) : T) =
        a * b) :
    prodAddSubgroup T = betaRange K β := by
  apply le_antisymm
  · intro x hx
    refine AddSubgroup.closure_induction
      (p := fun y _ => y ∈ betaRange K β) ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨⟨a, b⟩, rfl⟩
      apply AddSubgroup.subset_closure
      refine ⟨(QuotientAddGroup.mk' K a, QuotientAddGroup.mk' K b), ?_⟩
      exact hβ a b
    · exact (betaRange K β).zero_mem
    · intro y z hy hz ihy ihz
      exact (betaRange K β).add_mem ihy ihz
    · intro y hy ihy
      exact (betaRange K β).neg_mem ihy
  · intro x hx
    refine AddSubgroup.closure_induction
      (p := fun y _ => y ∈ prodAddSubgroup T) ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨⟨q₁, q₂⟩, rfl⟩
      obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective K q₁
      obtain ⟨b, hb⟩ := QuotientAddGroup.mk'_surjective K q₂
      rw [← ha, ← hb]
      change ((β (QuotientAddGroup.mk' K a)
        (QuotientAddGroup.mk' K b) : K) : T) ∈ prodAddSubgroup T
      rw [hβ a b]
      exact mul_mem_prodAddSubgroup a b
    · exact (prodAddSubgroup T).zero_mem
    · intro y z hy hz ihy ihz
      exact (prodAddSubgroup T).add_mem ihy ihz
    · intro y hy ihy
      exact (prodAddSubgroup T).neg_mem ihy

/-- If `a * b = β (mk a) (mk b)`, then `[T,T]` is the additive span of the
antisymmetric values `β x y - β y x`. -/
lemma commutatorSubgroup_eq_betaCommutatorSpan [NonUnitalRing T]
    (K : AddSubgroup T) (β : (T ⧸ K) →+ ((T ⧸ K) →+ K))
    (hβ : ∀ a b : T,
      ((β (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b) : K) : T) =
        a * b) :
    commutatorSubgroup T = betaCommutatorSpan K β := by
  have hsub : ∀ a b : T,
      ((β (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b) -
        β (QuotientAddGroup.mk' K b) (QuotientAddGroup.mk' K a) : K) : T) =
        a * b - b * a := by
    intro a b
    change ((β (QuotientAddGroup.mk' K a)
        (QuotientAddGroup.mk' K b) : K) : T) -
      ((β (QuotientAddGroup.mk' K b)
        (QuotientAddGroup.mk' K a) : K) : T) = a * b - b * a
    rw [hβ a b, hβ b a]
  apply le_antisymm
  · intro x hx
    refine AddSubgroup.closure_induction
      (p := fun y _ => y ∈ betaCommutatorSpan K β) ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨⟨a, b⟩, rfl⟩
      apply AddSubgroup.subset_closure
      refine ⟨(QuotientAddGroup.mk' K a, QuotientAddGroup.mk' K b), ?_⟩
      exact hsub a b
    · exact (betaCommutatorSpan K β).zero_mem
    · intro y z hy hz ihy ihz
      exact (betaCommutatorSpan K β).add_mem ihy ihz
    · intro y hy ihy
      exact (betaCommutatorSpan K β).neg_mem ihy
  · intro x hx
    refine AddSubgroup.closure_induction
      (p := fun y _ => y ∈ commutatorSubgroup T) ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨⟨q₁, q₂⟩, rfl⟩
      obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective K q₁
      obtain ⟨b, hb⟩ := QuotientAddGroup.mk'_surjective K q₂
      rw [← ha, ← hb]
      change ((β (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b) -
        β (QuotientAddGroup.mk' K b) (QuotientAddGroup.mk' K a) : K) : T) ∈
        commutatorSubgroup T
      rw [hsub a b]
      exact commutator_sub_mem a b
    · exact (commutatorSubgroup T).zero_mem
    · intro y z hy hz ihy ihz
      exact (commutatorSubgroup T).add_mem ihy ihz
    · intro y hy ihy
      exact (commutatorSubgroup T).neg_mem ihy

/-- The commutator subgroup is contained in `prodAddSubgroup T = R²`. -/
lemma commutatorSubgroup_le_prodAddSubgroup [NonUnitalRing T] :
    commutatorSubgroup T ≤ prodAddSubgroup T :=
  fun _ hx => mem_prodAddSubgroup_of_mem_commutatorSubgroup hx

/-- The commutator subgroup is contained in any additive subgroup containing
all products. -/
lemma commutatorSubgroup_le_of_products_mem [NonUnitalRing T]
    (K : AddSubgroup T) (hsq : ∀ a b : T, a * b ∈ K) :
    commutatorSubgroup T ≤ K := by
  intro x hx
  refine AddSubgroup.closure_induction
    (p := fun y _ => y ∈ K) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨⟨a, b⟩, rfl⟩
    exact K.sub_mem (hsq a b) (hsq b a)
  · exact K.zero_mem
  · intro y z hy hz ihy ihz
    exact K.add_mem ihy ihz
  · intro y hy ihy
    exact K.neg_mem ihy

/-- The product subgroup `R²` is contained in any additive subgroup
containing all products. -/
lemma prodAddSubgroup_le_of_products_mem [NonUnitalRing T]
    (K : AddSubgroup T) (hsq : ∀ a b : T, a * b ∈ K) :
    prodAddSubgroup T ≤ K := by
  intro x hx
  refine AddSubgroup.closure_induction
    (p := fun y _ => y ∈ K) ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with ⟨⟨a, b⟩, rfl⟩
    exact hsq a b
  · exact K.zero_mem
  · intro y z hy hz ihy ihz
    exact K.add_mem ihy ihz
  · intro y hy ihy
    exact K.neg_mem ihy

/-- The two-sided commutator ideal equals the additive commutator subgroup
when `K` annihilates `T` on both sides. -/
lemma commutatorIdeal_toAddSubgroup_eq [NonUnitalRing T] (K : AddSubgroup T)
    (hsq : ∀ a b : T, a * b ∈ K)
    (hann_left : ∀ k : T, k ∈ K → ∀ r : T, k * r = 0)
    (hann_right : ∀ k : T, k ∈ K → ∀ r : T, r * k = 0) :
    twoSidedIdealToAddSubgroup (commutatorIdeal T) = commutatorSubgroup T := by
  apply SetLike.ext
  intro x
  constructor
  · intro hx
    change x ∈ commutatorIdeal T at hx
    refine TwoSidedIdeal.span_induction
      (p := fun y _ => y ∈ commutatorSubgroup T) ?_ ?_ ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨⟨a, b⟩, rfl⟩
      exact commutator_sub_mem a b
    · exact (commutatorSubgroup T).zero_mem
    · intro y z hy hz ihy ihz
      exact (commutatorSubgroup T).add_mem ihy ihz
    · intro y hy ihy
      exact (commutatorSubgroup T).neg_mem ihy
    · intro a y hy ihy
      have hyK : y ∈ K := commutatorSubgroup_le_of_products_mem K hsq ihy
      rw [hann_right y hyK a]
      exact (commutatorSubgroup T).zero_mem
    · intro b y hy ihy
      have hyK : y ∈ K := commutatorSubgroup_le_of_products_mem K hsq ihy
      rw [hann_left y hyK b]
      exact (commutatorSubgroup T).zero_mem
  · intro hx
    change x ∈ commutatorIdeal T
    refine AddSubgroup.closure_induction
      (p := fun y _ => y ∈ commutatorIdeal T) ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases hy with ⟨⟨a, b⟩, rfl⟩
      exact commutator_sub_mem_commutatorIdeal a b
    · exact (commutatorIdeal T).zero_mem
    · intro y z hy hz ihy ihz
      exact (commutatorIdeal T).add_mem ihy ihz
    · intro y hy ihy
      exact (commutatorIdeal T).neg_mem ihy

end RingInvariants

/-! ## The reduced classification theorem -/

section ClassificationForward

variable {T : Type u} [NonUnitalRing T]

/-- Forward direction of the reduced classification theorem (P48 Theorem
4.4): for an additively torsion ring `T` satisfying the balanced identity,
with `K = K(T)` containing all products, `K` annihilates `T`, triple products
vanish, idempotents vanish, multiplication descends to a biadditive map
`β : (T / K) →+ (T / K →+ K)`, and the square and commutator invariants are
identified. -/
theorem thm_reduced_classification_forward
    (p : ℕ) (hp : p.Prime)
    (hprim : PPrimary p T)
    (_hbal : BalancedTensorIdentity T)
    (K : AddSubgroup T) (hK : K = ulmSubgroup T)
    (hsq : ∀ a b : T, a * b ∈ K) :
    (∀ k : T, k ∈ K → ∀ r : T, k * r = 0) ∧
    (∀ k : T, k ∈ K → ∀ r : T, r * k = 0) ∧
    (∀ a b c : T, (a * b) * c = 0) ∧
    (∀ e : T, e * e = e → e = 0) ∧
    (∃ β : (T ⧸ K) →+ ((T ⧸ K) →+ K),
      (∀ a b : T,
        ((β (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b) : K) : T) =
          a * b) ∧
      prodAddSubgroup T = betaRange K β ∧
      commutatorSubgroup T = betaCommutatorSpan K β) ∧
    twoSidedIdealToAddSubgroup (commutatorIdeal T) = commutatorSubgroup T ∧
    commutatorSubgroup T ≤ K ∧
    commutatorSubgroup T ≤ prodAddSubgroup T ∧
    prodAddSubgroup T ≤ K := by
  have htor : IsTorsionAddGroup T := isTorsionAddGroup_of_pprimary hp hprim
  have hsqU : ∀ a b : T, a * b ∈ ulmSubgroup T := by
    intro a b
    rw [← hK]
    exact hsq a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk r
    rw [hK] at hk
    exact ulm_mul_eq_zero htor hk r
  · intro k hk r
    rw [hK] at hk
    exact ulm_mul_eq_zero_right htor hk r
  · intro a b c
    exact triple_mul_eq_zero htor hsqU a b c
  · intro e he
    exact idempotent_eq_zero htor hsqU he
  · refine ⟨descendedBetaOf K hK htor hsq, ?_, ?_, ?_⟩
    · intro a b
      exact descendedBetaOf_mk_coe K hK htor hsq a b
    · exact prodAddSubgroup_eq_betaRange K (descendedBetaOf K hK htor hsq)
        (fun a b => descendedBetaOf_mk_coe K hK htor hsq a b)
    · exact commutatorSubgroup_eq_betaCommutatorSpan K
        (descendedBetaOf K hK htor hsq)
        (fun a b => descendedBetaOf_mk_coe K hK htor hsq a b)
  · exact commutatorIdeal_toAddSubgroup_eq K hsq
      (fun k hk r => by
        rw [hK] at hk
        exact ulm_mul_eq_zero htor hk r)
      (fun k hk r => by
        rw [hK] at hk
        exact ulm_mul_eq_zero_right htor hk r)
  · exact commutatorSubgroup_le_of_products_mem K hsq
  · exact commutatorSubgroup_le_prodAddSubgroup
  · exact prodAddSubgroup_le_of_products_mem K hsq


/-- The reduced classification theorem in the standard form in which the Ulm
subgroup is `K = ulmSubgroup T` and all products lie in `K`.  This packages
the forward direction of P48 Theorem 4.4; the converse direction is
`thm_reduced_classification_converse`. -/
theorem thm_reduced_classification
    (p : ℕ) (hp : p.Prime)
    (hprim : PPrimary p T)
    (hbal : BalancedTensorIdentity T)
    (hsq : ∀ a b : T, a * b ∈ ulmSubgroup T) :
    (∀ k : T, k ∈ ulmSubgroup T → ∀ r : T, k * r = 0) ∧
    (∀ k : T, k ∈ ulmSubgroup T → ∀ r : T, r * k = 0) ∧
    (∀ a b c : T, (a * b) * c = 0) ∧
    (∀ e : T, e * e = e → e = 0) ∧
    (∃ β : (T ⧸ ulmSubgroup T) →+
        ((T ⧸ ulmSubgroup T) →+ ulmSubgroup T),
      (∀ a b : T,
        ((β (QuotientAddGroup.mk' (ulmSubgroup T) a)
            (QuotientAddGroup.mk' (ulmSubgroup T) b) :
              ulmSubgroup T) : T) = a * b) ∧
      prodAddSubgroup T = betaRange (ulmSubgroup T) β ∧
      commutatorSubgroup T = betaCommutatorSpan (ulmSubgroup T) β) ∧
    twoSidedIdealToAddSubgroup (commutatorIdeal T) = commutatorSubgroup T ∧
    commutatorSubgroup T ≤ ulmSubgroup T ∧
    commutatorSubgroup T ≤ prodAddSubgroup T ∧
    prodAddSubgroup T ≤ ulmSubgroup T :=
  thm_reduced_classification_forward p hp hprim hbal (ulmSubgroup T) rfl hsq

end ClassificationForward

section ClassificationConverse

variable {T : Type u} [AddCommGroup T]

/-- Converse direction of the reduced classification theorem (P48 Theorem
4.4): every biadditive map `β : (T / K) →+ (T / K →+ K)` with
`K = K(T)` defines an associative nonunital ring structure on `T` with
products in `K`, satisfying the balanced tensor identity, and with the same
identification of square, commutator subgroup and commutator ideal. -/
theorem thm_reduced_classification_converse
    (p : ℕ) (hp : p.Prime)
    (hprim : PPrimary p T)
    (K : AddSubgroup T) (hK : K = ulmSubgroup T)
    (β : (T ⧸ K) →+ ((T ⧸ K) →+ K)) :
    letI : NonUnitalRing T := nonUnitalRingOfBeta K β
    BalancedTensorIdentity T ∧
    (∀ a b : T, a * b = mulOfBeta K β a b) ∧
    (∀ a b : T, a * b ∈ K) ∧
    (∀ a b c : T, (a * b) * c = 0) ∧
    (∀ e : T, e * e = e → e = 0) ∧
    prodAddSubgroup T = betaRange K β ∧
    commutatorSubgroup T = betaCommutatorSpan K β ∧
    twoSidedIdealToAddSubgroup (commutatorIdeal T) = commutatorSubgroup T ∧
    commutatorSubgroup T ≤ K ∧
    commutatorSubgroup T ≤ prodAddSubgroup T ∧
    prodAddSubgroup T ≤ K := by
  letI : NonUnitalRing T := nonUnitalRingOfBeta K β
  have htor : IsTorsionAddGroup T := isTorsionAddGroup_of_pprimary hp hprim
  have hβ : ∀ a b : T,
      ((β (QuotientAddGroup.mk' K a) (QuotientAddGroup.mk' K b) : K) : T) =
        a * b := by
    intro a b
    rfl
  have hsq : ∀ a b : T, a * b ∈ K := by
    intro a b
    exact mulOfBeta_mem K β a b
  have hsqU : ∀ a b : T, a * b ∈ ulmSubgroup T := by
    intro a b
    rw [← hK]
    exact hsq a b
  have hann_left : ∀ k : T, k ∈ K → ∀ r : T, k * r = 0 := by
    intro k hk r
    exact mulOfBeta_eq_zero_left K β hk r
  have hann_right : ∀ k : T, k ∈ K → ∀ r : T, r * k = 0 := by
    intro k hk r
    exact mulOfBeta_eq_zero_right K β hk r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact balanced_of_products_mem_ulm htor hsqU
  · intro a b
    rfl
  · intro a b
    exact hsq a b
  · intro a b c
    exact triple_mul_eq_zero htor hsqU a b c
  · intro e he
    exact idempotent_eq_zero htor hsqU he
  · exact prodAddSubgroup_eq_betaRange K β hβ
  · exact commutatorSubgroup_eq_betaCommutatorSpan K β hβ
  · exact commutatorIdeal_toAddSubgroup_eq K hsq hann_left hann_right
  · exact commutatorSubgroup_le_of_products_mem K hsq
  · exact commutatorSubgroup_le_prodAddSubgroup
  · exact prodAddSubgroup_le_of_products_mem K hsq

end ClassificationConverse

end Zpd.BalancedTensorRing
