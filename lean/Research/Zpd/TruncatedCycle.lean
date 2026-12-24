import Research.Zpd.Foundation

set_option linter.unusedSectionVars false

open scoped TensorProduct
open LinearMap

namespace TruncatedCycle

/-- Coefficient space of the truncated oriented cycle algebra `B_q` over `F`. -/
structure Bq (F : Type*) (q : ℕ) where
  coeff : Fin q → Fin (q+1) → F

namespace Bq

@[ext]
lemma ext {F : Type*} {q : ℕ} {x y : Bq F q} (h : x.coeff = y.coeff) : x = y := by
  cases x; cases y; congr

/-- Forgetful equivalence to functions on the basis. -/
def equivFun (F : Type*) (q : ℕ) : Bq F q ≃ (Fin q → Fin (q+1) → F) where
  toFun := Bq.coeff
  invFun := fun f => ⟨f⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun f => rfl

end Bq

section Basics

variable {F : Type*} [Field F] {q : ℕ} [NeZero q]

instance : AddCommGroup (Bq F q) := (Bq.equivFun F q).addCommGroup

def Bq.addEquiv : Bq F q ≃+ (Fin q → Fin (q+1) → F) where
  toFun := Bq.coeff
  invFun := fun f => ⟨f⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun f => rfl
  map_add' := by
    intro x y
    rfl

instance : Module F (Bq F q) := AddEquiv.module F Bq.addEquiv

@[simp] lemma coeff_add (x y : Bq F q) (i : Fin q) (r : Fin (q+1)) :
    (x + y).coeff i r = x.coeff i r + y.coeff i r := rfl

@[simp] lemma coeff_zero (i : Fin q) (r : Fin (q+1)) :
    (0 : Bq F q).coeff i r = 0 := rfl

@[simp] lemma coeff_neg (x : Bq F q) (i : Fin q) (r : Fin (q+1)) :
    (-x).coeff i r = -x.coeff i r := rfl

@[simp] lemma coeff_sub (x y : Bq F q) (i : Fin q) (r : Fin (q+1)) :
    (x - y).coeff i r = x.coeff i r - y.coeff i r := rfl

@[simp] lemma coeff_smul (c : F) (x : Bq F q) (i : Fin q) (r : Fin (q+1)) :
    (c • x).coeff i r = c * x.coeff i r := by
  change c • (Bq.equivFun F q x i r) = c * x.coeff i r
  rw [smul_eq_mul]
  simp [Bq.equivFun]

/-- Modular shift of the starting vertex by a path length. -/
def shift (i : Fin q) (r : ℕ) : Fin q :=
  ⟨(i.val + r) % q, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))⟩

@[simp] lemma shift_val (i : Fin q) (r : ℕ) : (shift i r).val = (i.val + r) % q := rfl

@[simp] lemma shift_zero (i : Fin q) : shift i 0 = i := by
  ext
  simp [shift, Nat.mod_eq_of_lt i.isLt]

lemma shift_add (i : Fin q) (r s : ℕ) : shift (shift i r) s = shift i (r + s) := by
  ext
  simp only [shift_val]
  rw [Nat.mod_add_mod, Nat.add_assoc]

@[simp] lemma shift_q (i : Fin q) : shift i q = i := by
  ext
  simp [shift, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma shift_eq_iff (i j : Fin q) (r : ℕ) : shift i r = j ↔ (i.val + r) % q = j.val := by
  constructor
  · intro h; rw [← h]; rfl
  · intro h; ext; simpa [shift] using h

/-- A basis path `p_{i,r}`; it is zero if `r > q`. -/
def p (i : Fin q) (r : ℕ) : Bq F q :=
  ⟨fun j s => if j = i ∧ s.val = r then (1 : F) else (0 : F)⟩

@[simp] lemma coeff_p (i j : Fin q) (r : ℕ) (s : Fin (q+1)) :
    (p i r).coeff j s = if j = i ∧ s.val = r then (1 : F) else (0 : F) := rfl

lemma p_of_gt (i : Fin q) {r : ℕ} (hr : q < r) : (p i r : Bq F q) = 0 := by
  ext a t
  simp only [coeff_p, coeff_zero]
  rw [if_neg]
  intro hc
  exact absurd hc.2 (by omega)


/-- The algebra multiplication by the path formula. -/
def mul (x y : Bq F q) : Bq F q :=
  ⟨fun i t =>
    ∑ r : Fin (q+1),
      if h : r.val ≤ t.val then
        x.coeff i r * y.coeff (shift i r.val) ⟨t.val - r.val, by omega⟩
      else 0⟩

@[simp] lemma coeff_mul (x y : Bq F q) (i : Fin q) (t : Fin (q+1)) :
    (mul x y).coeff i t =
      ∑ r : Fin (q+1),
        if h : r.val ≤ t.val then
          x.coeff i r * y.coeff (shift i r.val) ⟨t.val - r.val, by omega⟩
        else 0 := rfl

lemma mul_p (i j : Fin q) (r s : ℕ) :
    mul (p i r) (p j s) =
      if j = shift i r ∧ r + s ≤ q then p i (r + s) else (0 : Bq F q) := by
  ext a t
  rw [coeff_mul]
  simp only [coeff_p]
  by_cases hmain : j = shift i r ∧ r + s ≤ q
  · rw [if_pos hmain]
    rw [coeff_p]
    have hmain1 : j = shift i r := hmain.1
    have hmain2 : r + s ≤ q := hmain.2
    by_cases h : a = i ∧ t.val = r + s
    · rw [if_pos h]
      have hu0 : r ≤ t.val := by omega
      have hfin : (⟨r, by omega⟩ : Fin (q+1)).val = r := rfl
      rw [Finset.sum_eq_single (⟨r, by omega⟩ : Fin (q+1))]
      · rw [dif_pos (by simpa using hu0)]
        rw [if_pos ⟨h.1, hfin⟩]
        have hsecond : shift a r = j ∧ t.val - r = s := by
          constructor
          · rw [h.1]; exact hmain1.symm
          · omega
        rw [if_pos hsecond, one_mul]
      · intro u hu hne
        by_cases hu_t : u.val ≤ t.val
        · rw [dif_pos hu_t]
          by_cases hau : a = i ∧ u.val = r
          · rw [if_pos hau]
            exfalso
            have : u = (⟨r, by omega⟩ : Fin (q+1)) := by
              ext; exact hau.2
            exact hne this
          · rw [if_neg hau, zero_mul]
        · rw [dif_neg hu_t]
      · intro hnot
        simp at hnot
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro u hu
      by_cases hu_t : u.val ≤ t.val
      · rw [dif_pos hu_t]
        by_cases hau : a = i ∧ u.val = r
        · rw [if_pos hau]
          by_cases hsecond : shift a u.val = j ∧ t.val - u.val = s
          · rw [if_pos hsecond]
            exfalso
            apply h
            constructor
            · exact hau.1
            · omega
          · rw [if_neg hsecond, mul_zero]
        · rw [if_neg hau, zero_mul]
      · rw [dif_neg hu_t]
  · rw [if_neg hmain]
    rw [coeff_zero]
    apply Finset.sum_eq_zero
    intro u hu
    by_cases hu_t : u.val ≤ t.val
    · rw [dif_pos hu_t]
      by_cases hau : a = i ∧ u.val = r
      · rw [if_pos hau]
        by_cases hsecond : shift a u.val = j ∧ t.val - u.val = s
        · rw [if_pos hsecond]
          exfalso
          apply hmain
          refine ⟨?_, ?_⟩
          · calc j = shift a u.val := hsecond.1.symm
              _ = shift i r := by rw [hau.1, hau.2]
          · omega
        · rw [if_neg hsecond, mul_zero]
      · rw [if_neg hau, zero_mul]
    · rw [dif_neg hu_t]

end Basics

end TruncatedCycle

namespace TruncatedCycle

namespace Bq

section RingLemmas

variable {F : Type*} [Field F] {q : ℕ} [NeZero q]

@[simp] lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Bq F q) (i : Fin q) (r : Fin (q+1)) :
    (∑ a ∈ s, f a).coeff i r = ∑ a ∈ s, (f a).coeff i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

lemma mul_add_left (x y z : Bq F q) : mul x (y + z) = mul x y + mul x z := by
  ext a t
  rw [coeff_add, coeff_mul, coeff_mul, coeff_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : r.val ≤ t.val
  · simp only [dif_pos h, coeff_add, mul_add]
  · simp only [dif_neg h, add_zero]

lemma add_mul_left (x y z : Bq F q) : mul (x + y) z = mul x z + mul y z := by
  ext a t
  rw [coeff_add, coeff_mul, coeff_mul, coeff_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : r.val ≤ t.val
  · simp only [dif_pos h, coeff_add, add_mul]
  · simp only [dif_neg h, add_zero]

lemma mul_smul_left (c : F) (x y : Bq F q) : mul (c • x) y = c • mul x y := by
  ext a t
  rw [coeff_smul, coeff_mul, coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : r.val ≤ t.val
  · simp only [dif_pos h, coeff_smul, mul_assoc]
  · simp only [dif_neg h, mul_zero]

lemma mul_smul_right (c : F) (x y : Bq F q) : mul x (c • y) = c • mul x y := by
  ext a t
  rw [coeff_smul, coeff_mul, coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : r.val ≤ t.val
  · simp only [dif_pos h, coeff_smul]
    ring
  · simp only [dif_neg h, mul_zero]

lemma mul_zero_left (x : Bq F q) : mul x 0 = 0 := by
  ext a t
  simp [coeff_mul]

lemma mul_zero_right (x : Bq F q) : mul 0 x = 0 := by
  ext a t
  simp [coeff_mul]

/-- The unit `1 = ∑_i e_i`. -/
def one : Bq F q := ⟨fun _ r => if r.val = 0 then (1 : F) else 0⟩

@[simp] lemma coeff_one (i : Fin q) (r : Fin (q+1)) :
    one.coeff i r = if r.val = 0 then (1 : F) else 0 := rfl

lemma mul_sum_left {ι : Type*} (s : Finset ι) (f : ι → Bq F q) (y : Bq F q) :
    mul (∑ a ∈ s, f a) y = ∑ a ∈ s, mul (f a) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul_zero_right]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_mul_left, ih, Finset.sum_insert ha]

lemma mul_sum_right {ι : Type*} (s : Finset ι) (x : Bq F q) (f : ι → Bq F q) :
    mul x (∑ a ∈ s, f a) = ∑ a ∈ s, mul x (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, mul_add_left, ih, Finset.sum_insert ha]

lemma one_eq_sum_p : (one : Bq F q) = ∑ i : Fin q, p i 0 := by
  ext a r
  simp only [coeff_one, coeff_sum]
  by_cases h : r.val = 0
  · rw [if_pos h]
    simp [coeff_p, h]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    simp [coeff_p, h]

lemma mul_p_one (i : Fin q) (r : ℕ) : mul (p i r : Bq F q) (one : Bq F q) = p i r := by
  rw [one_eq_sum_p, mul_sum_right]
  by_cases hr : r ≤ q
  · rw [Finset.sum_eq_single (shift i r)]
    · rw [mul_p]
      have hs : shift i r = shift i r := rfl
      rw [if_pos ⟨rfl, by omega⟩]
      simp
    · intro j hj hne
      rw [mul_p]
      rw [if_neg]
      intro hc
      exact hne hc.1
    · intro hnot; simp at hnot
  · rw [Finset.sum_eq_zero]
    · -- RHS zero
      symm
      ext a t
      simp only [coeff_zero, coeff_p]
      rw [if_neg (by omega)]
    · intro j hj
      rw [mul_p]
      rw [if_neg (by omega)]

lemma one_mul_p (i : Fin q) (r : ℕ) : mul (one : Bq F q) (p i r) = p i r := by
  rw [one_eq_sum_p, mul_sum_left]
  by_cases hr : r ≤ q
  · rw [Finset.sum_eq_single i]
    · rw [mul_p]
      rw [if_pos ⟨by simp, by omega⟩]
      simp
    · intro j hj hne
      rw [mul_p]
      rw [if_neg]
      intro hc
      exact hne (by simpa [shift_zero] using hc.1.symm)
    · intro hnot; simp at hnot
  · rw [Finset.sum_eq_zero]
    · symm
      ext a t
      simp only [coeff_zero, coeff_p]
      rw [if_neg (by omega)]
    · intro j hj
      rw [mul_p]
      rw [if_neg (by omega)]

end RingLemmas

end Bq

end TruncatedCycle

namespace TruncatedCycle

namespace Bq

section AlgebraStructure

variable {F : Type*} [Field F] {q : ℕ} [NeZero q]

lemma sum_basis (x : Bq F q) :
    x = ∑ i : Fin q, ∑ r : Fin (q+1), x.coeff i r • p i r.val := by
  ext a t
  simp only [coeff_sum, coeff_smul, coeff_p]
  symm
  calc (∑ i : Fin q, ∑ r : Fin (q+1), x.coeff i r * (if a = i ∧ t.val = r.val then (1 : F) else 0))
      = ∑ i : Fin q, (if a = i then x.coeff a t else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hia : i = a
        · subst i
          rw [Finset.sum_eq_single t]
          · simp
          · intro r hr hne
            have hne' : ¬ (t.val = r.val) := fun h => hne (Fin.ext h.symm)
            simp [hne']
          · intro hnot; simp at hnot
        · have hai : a ≠ i := fun h => hia h.symm
          simp [hai]
    _ = x.coeff a t := by simp

lemma one_mul (x : Bq F q) : mul one x = x := by
  conv_lhs => rw [sum_basis x]
  conv_rhs => rw [sum_basis x]
  rw [mul_sum_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_sum_right]
  apply Finset.sum_congr rfl
  intro r hr
  rw [mul_smul_right, one_mul_p]

lemma mul_one (x : Bq F q) : mul x one = x := by
  conv_lhs => rw [sum_basis x]
  conv_rhs => rw [sum_basis x]
  rw [mul_sum_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_sum_left]
  apply Finset.sum_congr rfl
  intro r hr
  rw [mul_smul_left, mul_p_one]

lemma mul_ite_left (c : Prop) [Decidable c] (x y : Bq F q) :
    mul (if c then x else 0) y = if c then mul x y else 0 := by
  split_ifs <;> simp [mul_zero_right, mul_zero_left]

lemma mul_ite_right (c : Prop) [Decidable c] (x y : Bq F q) :
    mul x (if c then y else 0) = if c then mul x y else 0 := by
  split_ifs <;> simp [mul_zero_right, mul_zero_left]

lemma mul_p_assoc (i j k : Fin q) (r s t : ℕ) :
    mul (mul (p i r : Bq F q) (p j s)) (p k t) =
      mul (p i r) (mul (p j s) (p k t)) := by
  have h1 : mul (mul (p i r : Bq F q) (p j s)) (p k t) =
      (if j = shift i r ∧ r + s ≤ q then mul (p i (r + s)) (p k t) else (0 : Bq F q)) := by
    rw [mul_p, mul_ite_left]
  have h2 : mul (p i r : Bq F q) (mul (p j s) (p k t)) =
      (if k = shift j s ∧ s + t ≤ q then mul (p i r) (p j (s + t)) else (0 : Bq F q)) := by
    rw [mul_p, mul_ite_right]
  rw [h1, h2]
  simp only [mul_p]
  by_cases hjr : j = shift i r
  · subst j
    by_cases hsum : r + s + t ≤ q
    · have hrs : r + s ≤ q := by omega
      have hst : s + t ≤ q := by omega
      have hrst : r + (s + t) ≤ q := by omega
      have hshift : shift (shift i r) s = shift i (r + s) := shift_add i r s
      simp [hrs, hst, hrst, hsum, hshift, Nat.add_assoc]
    · have hB : ¬ ((r + s) + t ≤ q) := by omega
      have hD : ¬ (r + (s + t) ≤ q) := by omega
      simp [hB, hD]
  · simp [hjr]

lemma bq_mul_assoc (x y z : Bq F q) : mul (mul x y) z = mul x (mul y z) := by
  conv_lhs =>
    rw [sum_basis x]
    rw [sum_basis y]
    rw [sum_basis z]
  conv_rhs =>
    rw [sum_basis x]
    rw [sum_basis y]
    rw [sum_basis z]
  simp only [mul_sum_left, mul_sum_right, mul_smul_left, mul_smul_right,
    smul_smul, mul_p_assoc, Nat.add_assoc]

end AlgebraStructure

end Bq
end TruncatedCycle

namespace TruncatedCycle

namespace Bq

section Instances

variable {F : Type*} [Field F] {q : ℕ} [NeZero q]

instance : Mul (Bq F q) := ⟨mul⟩
instance : One (Bq F q) := ⟨one⟩

@[simp] lemma mul_eq (x y : Bq F q) : x * y = mul x y := rfl
@[simp] lemma one_eq (x : Bq F q) : (1 : Bq F q) = one := rfl

instance : NatCast (Bq F q) := ⟨fun n => n • (1 : Bq F q)⟩
instance : IntCast (Bq F q) := ⟨fun n => n • (1 : Bq F q)⟩

instance : Monoid (Bq F q) where
  mul := (· * ·)
  one := 1
  mul_assoc := bq_mul_assoc
  one_mul := one_mul
  mul_one := mul_one

instance : MulZeroClass (Bq F q) where
  zero_mul := mul_zero_right
  mul_zero := mul_zero_left

instance : LeftDistribClass (Bq F q) where
  left_distrib := mul_add_left

instance : RightDistribClass (Bq F q) where
  right_distrib := add_mul_left

instance : Semiring (Bq F q) where
  toAddCommMonoid := inferInstance
  toMonoid := inferInstance
  zero_mul := mul_zero_right
  mul_zero := mul_zero_left
  toLeftDistribClass := inferInstance
  toRightDistribClass := inferInstance
  natCast := fun n => n • (1 : Bq F q)
  natCast_zero := by simp
  natCast_succ := by intro n; simp [add_nsmul]

lemma zsmul_one_eq_nsmul (n : ℕ) :
    ((n : ℤ) • (1 : Bq F q)) = n • (1 : Bq F q) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hcast : ((Nat.succ n : ℕ) : ℤ) = (n : ℤ) + 1 := by simp
      rw [hcast, add_zsmul, one_zsmul, ih, add_nsmul]
      simp

instance : Ring (Bq F q) where
  toSemiring := inferInstance
  toNeg := inferInstance
  toSub := inferInstance
  toZSMul := inferInstance
  sub_eq_add_neg := sub_eq_add_neg
  zsmul_zero' := fun a => zero_zsmul a
  zsmul_succ' := fun n a => by
    rw [show ((Nat.succ n : ℕ) : ℤ) = (n : ℤ) + 1 from by simp, add_zsmul, one_zsmul]
  zsmul_neg' := fun n a => by
    rw [show Int.negSucc n = -((Nat.succ n : ℕ) : ℤ) from by simp [Int.negSucc_eq], neg_zsmul]
  neg_add_cancel := neg_add_cancel
  toIntCast := inferInstance
  intCast_ofNat := fun n => zsmul_one_eq_nsmul n
  intCast_negSucc := fun n => by
    change Int.negSucc n • (1 : Bq F q) = -((n + 1 : ℕ) • (1 : Bq F q))
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from by simp [Int.negSucc_eq], neg_zsmul,
      zsmul_one_eq_nsmul]

instance : Algebra F (Bq F q) :=
  Algebra.ofModule (fun r x y => mul_smul_left r x y) (fun r x y => mul_smul_right r x y)

instance : IsScalarTower F (Bq F q) (Bq F q) :=
  ⟨fun r x y => by
    change mul (r • x) y = r • mul x y
    exact mul_smul_left r x y⟩

instance : SMulCommClass F (Bq F q) (Bq F q) :=
  ⟨fun r x y => by
    change r • mul x y = mul x (r • y)
    exact (mul_smul_right r x y).symm⟩

end Instances

end Bq

end TruncatedCycle

namespace TruncatedCycle

namespace Bq

section Structure

variable {F : Type*} [Field F] {q : ℕ} [NeZero q]

/-- Linear equivalence with functions on the basis. -/
noncomputable def linEquivFun : Bq F q ≃ₗ[F] (Fin q → Fin (q+1) → F) where
  toFun := Bq.coeff
  invFun := fun f => ⟨f⟩
  left_inv := fun x => by cases x; rfl
  right_inv := fun f => rfl
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; ext i r; simp

noncomputable def linEquivIndex : Bq F q ≃ₗ[F] (Fin q × Fin (q+1) → F) :=
  linEquivFun.trans
    { toFun := fun f => fun p => f p.1 p.2
      invFun := fun g => fun i r => g (i, r)
      left_inv := by intro f; ext i r; rfl
      right_inv := by intro g; ext p; cases p; rfl
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl }

instance : Module.Finite F (Bq F q) :=
  Module.Finite.equiv (Bq.linEquivIndex (F := F) (q := q)).symm

instance : Module.Free F (Bq F q) :=
  Module.Free.of_equiv (Bq.linEquivIndex (F := F) (q := q)).symm

lemma finrank_eq : Module.finrank F (Bq F q) = q * (q + 1) := by
  rw [linEquivIndex.finrank_eq, Module.finrank_pi]
  simp [Fintype.card_prod]

/-- Vertex idempotent `e_i = p_{i,0}`. -/
def e (i : Fin q) : Bq F q := p i 0

@[simp] lemma coeff_e (i j : Fin q) (s : Fin (q+1)) :
    (e i).coeff j s = if j = i ∧ s.val = 0 then (1 : F) else (0 : F) := rfl

@[simp] lemma e_mul_e (i j : Fin q) :
    (e (F := F) i) * (e (F := F) j) = if j = i then e i else 0 := by
  simp only [e, mul_eq, mul_p, shift_zero, Nat.add_zero, zero_add]
  by_cases h : j = i
  · rw [if_pos ⟨h, Nat.zero_le q⟩, if_pos h]
  · rw [if_neg (fun hc => h hc.1), if_neg h]

@[simp] lemma sum_e : (∑ i : Fin q, e (F := F) i) = 1 := by
  simpa [e] using (one_eq_sum_p (F := F) (q := q)).symm

lemma shift_one_ne_self (hq : 2 ≤ q) (i : Fin q) : shift i 1 ≠ i := by
  intro h
  have hval : (i.val + 1) % q = i.val := by simpa [shift] using congrArg Fin.val h
  by_cases hlt : i.val + 1 < q
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have hle : i.val + 1 ≤ q := by omega
    have heq : i.val + 1 = q := by omega
    rw [heq, Nat.mod_self] at hval
    omega

lemma p_mul_zero_of_shift_ne (i : Fin q) (r s : ℕ) (hne : shift i r ≠ i) :
    (p i r : Bq F q) * p i s = 0 := by
  simp only [mul_eq, mul_p]
  rw [if_neg]
  intro hc
  exact hne hc.1.symm

/-- The length filtration subspace `ell r = span {p_{i,s} : r ≤ s ≤ q}`. -/
def ell (r : ℕ) : Submodule F (Bq F q) :=
  Submodule.span F {x | ∃ i : Fin q, ∃ s : ℕ, r ≤ s ∧ s ≤ q ∧ x = p i s}

lemma p_mem_ell (i : Fin q) {r s : ℕ} (hrs : r ≤ s) (hsq : s ≤ q) :
    p i s ∈ ell (F := F) (q := q) r :=
  Submodule.subset_span ⟨i, s, hrs, hsq, rfl⟩

lemma mem_ell_iff (r : ℕ) (x : Bq F q) :
    x ∈ ell (F := F) (q := q) r ↔
      ∀ (i : Fin q) (s : Fin (q+1)), s.val < r → x.coeff i s = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction ?mem ?zero ?add ?smul hx
    · intro y hy i s hs
      rcases hy with ⟨j, t, hrt, htq, rfl⟩
      simp only [coeff_p]
      rw [if_neg]
      intro hc
      have : s.val = t := hc.2
      omega
    · intro i s hs; simp
    · intro x y hx hy ihx ihy i s hs
      rw [coeff_add, ihx i s hs, ihy i s hs, add_zero]
    · intro c x hx ih i s hs
      rw [coeff_smul, ih i s hs, mul_zero]
  · intro hzero
    rw [sum_basis x]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.sum_mem
    intro s hs
    by_cases hlt : s.val < r
    · rw [hzero i s hlt, zero_smul]
      exact Submodule.zero_mem _
    · have hge : r ≤ s.val := by omega
      have hsq : s.val ≤ q := Nat.le_of_lt_succ s.isLt
      exact Submodule.smul_mem _ _ (p_mem_ell i hge hsq)

lemma ell_zero : ell (F := F) (q := q) 0 = ⊤ := by
  apply eq_top_iff.mpr
  intro x hx
  rw [mem_ell_iff]
  intro i s hs
  omega

lemma ell_succ_eq_zero (r : ℕ) (hr : q < r) : ell (F := F) (q := q) r = ⊥ := by
  apply le_antisymm ?_ bot_le
  rw [ell, Submodule.span_le]
  rintro y ⟨i, s, hrs, hsq, rfl⟩
  omega

/-- The radical ideal `J = span {p_{i,r} : 1 ≤ r ≤ q}`. -/
def J : Submodule F (Bq F q) := ell 1

lemma p_mem_J (i : Fin q) {s : ℕ} (hs1 : 1 ≤ s) (hsq : s ≤ q) : p i s ∈ J (F := F) (q := q) :=
  p_mem_ell i hs1 hsq

/-- Product of two submodules of `B_q`. -/
def smulSub (M N : Submodule F (Bq F q)) : Submodule F (Bq F q) :=
  Submodule.span F {x | ∃ m ∈ M, ∃ n ∈ N, x = m * n}

/-- The `r`-th power of an ideal, starting with `J^0 = ⊤`. -/
def Jpow : ℕ → Submodule F (Bq F q)
  | 0 => ⊤
  | k + 1 => smulSub (Jpow k) J

lemma mul_mem_ell {a b : ℕ} {x y : Bq F q}
    (hx : x ∈ ell (F := F) (q := q) a) (hy : y ∈ ell (F := F) (q := q) b) :
    x * y ∈ ell (F := F) (q := q) (a + b) := by
  simp only [mul_eq]
  refine Submodule.span_induction ?mem ?zero ?add ?smul hx
  · intro x hxg
    rcases hxg with ⟨i, r, hra, hrq, rfl⟩
    refine Submodule.span_induction ?mem2 ?zero2 ?add2 ?smul2 hy
    · intro y hyg
      rcases hyg with ⟨j, s, hsb, hsq, rfl⟩
      rw [mul_p]
      split_ifs with hcond
      · apply p_mem_ell i _ ?_
        · omega
        · omega
      · exact Submodule.zero_mem _
    · simp [mul_zero_left]
    · intro y z hy hz ihy ihz
      rw [mul_add_left]
      exact Submodule.add_mem _ ihy ihz
    · intro c y hy ihy
      rw [mul_smul_right]
      exact Submodule.smul_mem _ c ihy
  · simp [mul_zero_right]
  · intro x z hx hz ihx ihz
    rw [add_mul_left]
    exact Submodule.add_mem _ ihx ihz
  · intro c x hx ih
    rw [mul_smul_left]
    exact Submodule.smul_mem _ c ih

lemma ell_mul_ell (a b : ℕ) :
    smulSub (ell (F := F) (q := q) a) (ell (F := F) (q := q) b) =
      ell (F := F) (q := q) (a + b) := by
  apply le_antisymm
  · rw [smulSub, Submodule.span_le]
    rintro z ⟨m, hm, n, hn, rfl⟩
    exact mul_mem_ell hm hn
  · rw [ell, Submodule.span_le]
    rintro z ⟨i, s, hs, hsq, rfl⟩
    apply Submodule.subset_span
    have has : a ≤ s := by omega
    refine ⟨p i a, p_mem_ell i (le_refl a) (by omega),
      p (shift i a) (s - a), p_mem_ell _ (by omega) (by omega), ?_⟩
    rw [mul_eq, mul_p, if_pos]
    · congr 1
      omega
    · exact ⟨rfl, by omega⟩

lemma Jpow_eq_ell : ∀ r : ℕ, Jpow (F := F) (q := q) r = ell r
  | 0 => by rw [Jpow, ell_zero]
  | k + 1 => by
      rw [Jpow, Jpow_eq_ell k]
      change smulSub (ell (F := F) (q := q) k) (ell 1) = ell (k + 1)
      rw [ell_mul_ell, Nat.add_comm]

lemma J_eq_ell_one : J (F := F) (q := q) = ell 1 := rfl

lemma Jpow_zero_eq_top : Jpow (F := F) (q := q) 0 = ⊤ := rfl

lemma Jpow_eq_zero_of_gt (r : ℕ) (hr : q < r) :
    Jpow (F := F) (q := q) r = ⊥ := by
  rw [Jpow_eq_ell, ell_succ_eq_zero r hr]

lemma Jpow_q_succ : Jpow (F := F) (q := q) (q + 1) = ⊥ :=
  Jpow_eq_zero_of_gt (q + 1) (Nat.lt_succ_self q)

lemma J_isIdeal : ∀ x ∈ J (F := F) (q := q), ∀ y : Bq F q,
    x * y ∈ J ∧ y * x ∈ J := by
  intro x hx y
  constructor
  · have hy0 : y ∈ ell (F := F) (q := q) 0 := by rw [ell_zero]; trivial
    have h := mul_mem_ell (a := 1) (b := 0) hx hy0
    simpa [J] using h
  · have hy0 : y ∈ ell (F := F) (q := q) 0 := by rw [ell_zero]; trivial
    have h := mul_mem_ell (a := 0) (b := 1) hy0 hx
    simpa [J] using h

/-- The semisimple diagonal subalgebra `S = span {e_i}`. -/
def S : Submodule F (Bq F q) := Submodule.span F (Set.range (e (F := F) (q := q)))

lemma mem_S_iff (x : Bq F q) :
    x ∈ S (F := F) (q := q) ↔
      ∀ (i : Fin q) (s : Fin (q+1)), s.val ≠ 0 → x.coeff i s = 0 := by
  constructor
  · intro hx
    refine Submodule.span_induction ?mem ?zero ?add ?smul hx
    · rintro y ⟨j, rfl⟩ i s hs
      simp only [coeff_e]
      rw [if_neg]
      intro hc; exact hs hc.2
    · intro i s hs; simp
    · intro x y hx hy ihx ihy i s hs
      rw [coeff_add, ihx i s hs, ihy i s hs, add_zero]
    · intro c x hx ih i s hs
      rw [coeff_smul, ih i s hs, mul_zero]
  · intro hzero
    rw [sum_basis x]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.sum_mem
    intro s hs
    by_cases h0 : s.val = 0
    · have hse : s = ⟨0, by omega⟩ := Fin.ext h0
      have hp : p i s.val = e (F := F) i := by simp [e, h0]
      rw [hp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [hzero i s h0, zero_smul]
      exact Submodule.zero_mem _

lemma mem_J_iff (x : Bq F q) :
    x ∈ J (F := F) (q := q) ↔
      ∀ (i : Fin q), x.coeff i ⟨0, by omega⟩ = 0 := by
  rw [J_eq_ell_one, mem_ell_iff]
  constructor
  · intro h i
    have := h i ⟨0, by omega⟩ (by simp)
    simpa using this
  · intro h i s hs
    have hs0 : s.val = 0 := by omega
    have hs' : s = ⟨0, by omega⟩ := Fin.ext hs0
    rw [hs']
    exact h i

lemma S_sup_J : S (F := F) (q := q) ⊔ J = ⊤ := by
  apply eq_top_iff.mpr
  intro x hx
  rw [sum_basis x]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.sum_mem
  intro s hs
  by_cases h0 : s.val = 0
  · have hp : p i s.val = e (F := F) i := by simp [e, h0]
    rw [hp]
    exact Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
  · have hs1 : 1 ≤ s.val := Nat.one_le_iff_ne_zero.mpr h0
    have hsq : s.val ≤ q := Nat.le_of_lt_succ s.isLt
    have hpJ : p i s.val ∈ J (F := F) (q := q) := p_mem_J i hs1 hsq
    exact Submodule.smul_mem _ _ (Submodule.mem_sup_right hpJ)

lemma S_inf_J : S (F := F) (q := q) ⊓ J = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  rw [Submodule.mem_inf] at hx
  obtain ⟨hxS, hxJ⟩ := hx
  rw [Submodule.mem_bot]
  ext i s
  by_cases h0 : s.val = 0
  · rw [mem_J_iff] at hxJ
    have hs' : s = ⟨0, by omega⟩ := Fin.ext h0
    rw [hs']
    exact hxJ i
  · rw [mem_S_iff] at hxS
    exact hxS i s h0

end Structure

end Bq

end TruncatedCycle

namespace TruncatedCycle

namespace Bq

section PaperFirstHalf

variable {F : Type*} [Field F] {q : ℕ} [NeZero q]

lemma shift_ne_self_of_pos_lt (i : Fin q) {r : ℕ} (hr0 : 0 < r) (hrq : r < q) :
    shift i r ≠ i := by
  intro h
  have hval : (i.val + r) % q = i.val := by simpa [shift] using congrArg Fin.val h
  by_cases hlt : i.val + r < q
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have hge : q ≤ i.val + r := by omega
    have hsub_lt : i.val + r - q < q := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at hval
    omega

/-- `e_i * p_{a,r} * e_i` is either `0` or `p_{i,q}`. -/
lemma e_mul_p_mul_e (i a : Fin q) {r : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    e i * p a r * e i = if a = i ∧ r = q then p i q else (0 : Bq F q) := by
  have h1 : p i 0 * p a r = if a = i then p i r else (0 : Bq F q) := by
    simp only [mul_eq, mul_p, shift_zero, zero_add, hrq, and_true]
  have h2 : p i r * p i 0 = if r = q then p i q else (0 : Bq F q) := by
    rw [mul_eq, mul_p, add_zero]
    by_cases hrqeq : r = q
    · subst r
      rw [if_pos ⟨by simp [shift_q], le_refl q⟩]
      simp
    · have hrlt : r < q := by omega
      have hne := shift_ne_self_of_pos_lt i hr1 hrlt
      rw [if_neg (fun hc => hne hc.1.symm), if_neg hrqeq]
  have h : e i * p a r * e i = (if a = i then p i r else (0 : Bq F q)) * e i := by
    rw [show e i = p i 0 from rfl]
    rw [← h1]
  rw [h]
  change mul (if a = i then p i r else (0 : Bq F q)) (p i 0) =
    (if a = i ∧ r = q then p i q else (0 : Bq F q))
  rw [mul_ite_left]
  have h2' : mul (p i r) (p i 0) = if r = q then p i q else (0 : Bq F q) := by
    simpa only [← mul_eq] using h2
  rw [h2']
  by_cases hai : a = i <;> by_cases hrqeq : r = q <;> simp [hai, hrqeq]

lemma eJe_span (hq : 2 ≤ q) (i : Fin q) :
    Submodule.span F {x : Bq F q | ∃ u ∈ J (F := F) (q := q), x = e i * u * e i} =
      Submodule.span F {p i q} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨u, hu, rfl⟩
    rw [J_eq_ell_one] at hu
    refine Submodule.span_induction ?mem ?zero ?add ?smul hu
    · intro u hu
      rcases hu with ⟨a, r, hr1, hrq, rfl⟩
      rw [e_mul_p_mul_e i a hr1 hrq]
      split_ifs
      · exact Submodule.subset_span (by simp)
      · exact Submodule.zero_mem _
    · simp
    · intro u v hu hv ihu ihv
      have hadd : e i * (u + v) * e i = e i * u * e i + e i * v * e i := by
        rw [mul_add, add_mul]
      rw [hadd]
      exact Submodule.add_mem _ ihu ihv
    · intro c u hu ihu
      have hsm : e i * (c • u) * e i = c • (e i * u * e i) := by
        simp only [mul_eq]
        rw [mul_smul_right, mul_smul_left]
      rw [hsm]
      exact Submodule.smul_mem _ c ihu
  · rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    have hpJ : p i q ∈ J (F := F) (q := q) :=
      p_mem_J (F := F) (q := q) i (by omega) (le_refl q)
    have heq : e (F := F) i * p (F := F) i q * e (F := F) i = p (F := F) i q := by
      rw [e_mul_p_mul_e (F := F) (q := q) i i (by omega) (le_refl q)]
      simp
    exact Submodule.subset_span ⟨p i q, hpJ, heq.symm⟩

lemma e_idem (i : Fin q) : IsIdempotentElem (e (F := F) i) := by
  rw [IsIdempotentElem, e_mul_e]
  simp

lemma e_add_p1_idem (hq : 2 ≤ q) (i : Fin q) :
    IsIdempotentElem (e (F := F) i + p i 1) := by
  rw [IsIdempotentElem]
  have hne := shift_one_ne_self hq i
  have h10 : p i 1 * e (F := F) i = 0 := by
    simpa [e] using p_mul_zero_of_shift_ne (F := F) (q := q) i 1 0 hne
  have h11 : (p i 1 : Bq F q) * p i 1 = 0 := by
    simpa using p_mul_zero_of_shift_ne (F := F) (q := q) i 1 1 hne
  have hep : e (F := F) i * p (F := F) i 1 = p (F := F) i 1 := by
    show (p (F := F) i 0) * (p (F := F) i 1) = p (F := F) i 1
    rw [mul_eq, mul_p]
    have h1q : (1 : ℕ) ≤ q := by omega
    simp [shift_zero, h1q]
  have hee : e (F := F) i * e (F := F) i = e (F := F) i := by
    rw [e_mul_e]
    simp
  calc (e (F := F) i + p i 1) * (e i + p i 1)
      = (e i * e i + e i * p i 1) + (p i 1 * e i + p i 1 * p i 1) := by
          rw [add_mul, mul_add, mul_add]
    _ = (e i + p i 1) + (0 + 0) := by rw [hee, hep, h10, h11]
    _ = e i + p i 1 := by simp

lemma p1_mem_adjoin (hq : 2 ≤ q) (i : Fin q) :
    p i 1 ∈ Algebra.adjoin F {x : Bq F q | IsIdempotentElem x} := by
  let R := Algebra.adjoin F {x : Bq F q | IsIdempotentElem x}
  have he : e (F := F) i ∈ R := Algebra.subset_adjoin (e_idem i)
  have hu : e (F := F) i + p i 1 ∈ R := Algebra.subset_adjoin (e_add_p1_idem hq i)
  have hsub : (e (F := F) i + p i 1) - e i = p i 1 := by
    abel
  have h := Subalgebra.sub_mem R hu he
  simpa [R, hsub] using h

lemma p_mem_adjoin (hq : 2 ≤ q) :
    ∀ (r : ℕ), r ≤ q → ∀ i : Fin q,
      p i r ∈ Algebra.adjoin F {x : Bq F q | IsIdempotentElem x}
  | 0, _, i => by
      have h : p i 0 = e (F := F) i := rfl
      rw [h]
      exact Algebra.subset_adjoin (e_idem i)
  | r + 1, hr, i => by
      have hprev : p i r ∈ Algebra.adjoin F {x : Bq F q | IsIdempotentElem x} :=
        p_mem_adjoin hq r (by omega) i
      have hprod : (p i r : Bq F q) * p (shift i r) 1 = p i (r + 1) := by
        rw [mul_eq, mul_p]
        rw [if_pos ⟨rfl, by omega⟩]
      rw [← hprod]
      exact Subalgebra.mul_mem _ hprev (p1_mem_adjoin hq (shift i r))

lemma idempotent_generated (hq : 2 ≤ q) :
    Zpd.GeneratedByIdempotents (K := F) (A := Bq F q) := by
  unfold Zpd.GeneratedByIdempotents
  apply eq_top_iff.mpr
  intro x hx
  let R := Algebra.adjoin F {x : Bq F q | IsIdempotentElem x}
  change x ∈ R
  rw [sum_basis x]
  apply Subalgebra.sum_mem
  intro i hi
  apply Subalgebra.sum_mem
  intro r hr
  have hpq : r.val ≤ q := Nat.le_of_lt_succ r.isLt
  exact Subalgebra.smul_mem R (p_mem_adjoin hq r.val hpq i) (x.coeff i r)

end PaperFirstHalf

end Bq

theorem prop_recall_zpd_tensor {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    Zpd.IsZPDAlgebra (K := K) (A := A) ↔
      LinearMap.ker (Zpd.mulMap (K := K) (A := A)) =
        Zpd.Z2Algebra (K := K) (A := A) := by
  rw [← Zpd.tensorMul_mulBilin_eq_mulMap]
  exact Zpd.isZPD_iff_ker_eq _

theorem lem_tensor_criterion {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    Zpd.IsTwoSidedZPDAlgebra (K := K) (A := A) ↔
      Zpd.Z2TwoSided (K := K) (A := A) =
        LinearMap.ker (Zpd.twoSidedMulMap (K := K) (A := A)) := by
  rw [Zpd.isTwoSidedZPD_iff_ker_eq, eq_comm]

theorem thm_recall_idempotent_zpd {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (h : Zpd.GeneratedByIdempotents (K := K) (A := A)) :
    Zpd.IsZPDAlgebra (K := K) (A := A) :=
  Zpd.isZPD_of_generatedByIdempotents h

theorem lem_bq_structure {F : Type*} [Field F] {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (∀ x y z : Bq F q, (x * y) * z = x * (y * z)) ∧
    (∀ x : Bq F q, 1 * x = x ∧ x * 1 = x) ∧
    Module.finrank F (Bq F q) = q * (q + 1) ∧
    (∀ i j : Fin q, Bq.e (F := F) i * Bq.e (F := F) j = if i = j then Bq.e (F := F) i else 0) ∧
    (∑ i : Fin q, Bq.e (F := F) i) = 1 ∧
    (∀ x ∈ Bq.J (F := F) (q := q), ∀ y : Bq F q,
      x * y ∈ Bq.J (F := F) (q := q) ∧ y * x ∈ Bq.J) ∧
    (Bq.S (F := F) (q := q) ⊔ Bq.J = ⊤) ∧
    (Bq.S (F := F) (q := q) ⊓ Bq.J = ⊥) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ q → Bq.Jpow (F := F) (q := q) r = Bq.ell r) ∧
    Bq.Jpow (F := F) (q := q) (q + 1) = ⊥ ∧
    (∀ i : Fin q,
      Submodule.span F {x : Bq F q | ∃ u ∈ Bq.J (F := F) (q := q),
        x = Bq.e (F := F) i * u * Bq.e (F := F) i} = Submodule.span F {p i q}) ∧
    (∀ i : Fin q, Submodule.span F {p i q} ≤ Bq.Jpow (F := F) (q := q) 2) := by
  refine ⟨?_, ?_, Bq.finrank_eq, ?_, Bq.sum_e, Bq.J_isIdeal,
    Bq.S_sup_J, Bq.S_inf_J, ?_, Bq.Jpow_q_succ, Bq.eJe_span hq, ?_⟩
  · intro x y z; exact Bq.bq_mul_assoc x y z
  · intro x; exact ⟨Bq.one_mul x, Bq.mul_one x⟩
  · intro i j
    rw [Bq.e_mul_e]
    by_cases h : i = j
    · subst j; simp
    · have hji : j ≠ i := fun hc => h hc.symm
      simp [h, hji]
  · intro r hr1 hrq
    exact Bq.Jpow_eq_ell r
  · intro i
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl
    rw [Bq.Jpow_eq_ell]
    exact Bq.p_mem_ell (F := F) (q := q) i hq (le_refl q)

theorem lem_bq_idempotent_generated {F : Type*} [Field F] {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) :
    Zpd.GeneratedByIdempotents (K := F) (A := Bq F q) :=
  Bq.idempotent_generated hq

theorem thm_bq_zpd {F : Type*} [Field F] {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    Zpd.IsZPDAlgebra (K := F) (A := Bq F q) :=
  Zpd.isZPD_of_generatedByIdempotents (lem_bq_idempotent_generated hq)

end TruncatedCycle
