import Research.Zpd.Dim7GenModels
import Research.Zpd.Dim7Peirce
import Research.Zpd.Dim7Idempotent

/-!
# Generic nonnilpotent Peirce infrastructure

This member-local module ports the natural-table nonnilpotent arguments to
`Alg7Gen`.  The aliases below are only names for the existing intrinsic
`Zpd.Dim7Gen` API; the explicit models are its `ofAlg7` images.
-/

open LinearMap
open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

abbrev A2 (A : Alg7Gen K) := Zpd.Dim7Gen.A2 A
abbrev A3 (A : Alg7Gen K) := Zpd.Dim7Gen.A3 A
abbrev AnnL (A : Alg7Gen K) := Zpd.Dim7Gen.AnnL A
abbrev AnnR (A : Alg7Gen K) := Zpd.Dim7Gen.AnnR A
abbrev AnnA (A : Alg7Gen K) := Zpd.Dim7Gen.AnnA A
abbrev apow (A : Alg7Gen K) (n : ℕ) := Zpd.Dim7Gen.apow A n
abbrev powStep (A : Alg7Gen K) (S : Submodule K (V7 K)) :=
  Zpd.Dim7Gen.powStep A S
abbrev IsNilpotentAlg (A : Alg7Gen K) := Zpd.Dim7Gen.IsNilpotentAlg A
abbrev IsNonNilpotentAlg (A : Alg7Gen K) := Zpd.Dim7Gen.IsNonNilpotentAlg A
abbrev InDecompClass (A : Alg7Gen K) := Zpd.Dim7Gen.InDecompClass A
abbrev IsIso (A B : Alg7Gen K) := Zpd.Dim7Gen.IsIso A B

lemma isIso_refl (A : Alg7Gen K) : IsIso A A := Zpd.Dim7Gen.isIso_refl A
lemma isIso_symm {A B : Alg7Gen K} (h : IsIso A B) : IsIso B A :=
  Zpd.Dim7Gen.isIso_symm h
lemma isIso_trans {A B C : Alg7Gen K} (hAB : IsIso A B) (hBC : IsIso B C) :
    IsIso A C := Zpd.Dim7Gen.isIso_trans hAB hBC

lemma mem_AnnL {A : Alg7Gen K} {a : V7 K} :
    a ∈ AnnL A ↔ ∀ b : V7 K, A.mul a b = 0 := Zpd.Dim7Gen.mem_AnnL
lemma mem_AnnR {A : Alg7Gen K} {a : V7 K} :
    a ∈ AnnR A ↔ ∀ b : V7 K, A.mul b a = 0 := Zpd.Dim7Gen.mem_AnnR
lemma mem_AnnA {A : Alg7Gen K} {a : V7 K} :
    a ∈ AnnA A ↔ (∀ b : V7 K, A.mul a b = 0) ∧ (∀ b : V7 K, A.mul b a = 0) :=
  Zpd.Dim7Gen.mem_AnnA
lemma mul_eq_zero_of_mem_AnnL {A : Alg7Gen K} {a : V7 K}
    (ha : a ∈ AnnL A) (b : V7 K) : A.mul a b = 0 :=
  Zpd.Dim7Gen.mul_eq_zero_of_mem_AnnL ha b
lemma mul_eq_zero_of_mem_AnnR {A : Alg7Gen K} {a : V7 K}
    (ha : a ∈ AnnR A) (b : V7 K) : A.mul b a = 0 :=
  Zpd.Dim7Gen.mul_eq_zero_of_mem_AnnR ha b

abbrev R2 (K : Type*) [Field K] : Alg7Gen K :=
  Alg7Gen.ofAlg7 (Zpd.Dim7.R2 (K := K))
abbrev R3a (K : Type*) [Field K] : Alg7Gen K :=
  Alg7Gen.ofAlg7 (Zpd.Dim7.R3a (K := K))
abbrev R3b (K : Type*) [Field K] : Alg7Gen K :=
  Alg7Gen.ofAlg7 (Zpd.Dim7.R3b (K := K))
abbrev R3c (K : Type*) [Field K] : Alg7Gen K :=
  Alg7Gen.ofAlg7 (Zpd.Dim7.R3c (K := K))
abbrev R3d (K : Type*) [Field K] : Alg7Gen K :=
  Alg7Gen.ofAlg7 (Zpd.Dim7.R3d (K := K))
abbrev R4i (K : Type*) [Field K] : Alg7Gen K :=
  Alg7Gen.ofAlg7 (Zpd.Dim7.R4i (K := K))
abbrev R4p (K : Type*) [Field K] : Alg7Gen K :=
  Alg7Gen.ofAlg7 (Zpd.Dim7.R4p (K := K))
abbrev R6 (K : Type*) [Field K] : Alg7Gen K :=
  Alg7Gen.ofAlg7 (Zpd.Dim7.R6 (K := K))

end ZpdGenNonnil


/-!
# Peirce reduction for seven-dimensional `Alg7Gen` algebras

This file instantiates `ZpdPeirce` (the Peirce decomposition layer) on the
structure-constant model `Zpd.Dim7.Alg7Gen`, and derives the dimension bounds
(3.2), (3.5), (3.6) of the paper.
-/

open LinearMap
open Zpd.Dim7

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ZpdGenNonnil

variable {K : Type*} [Field K]

/-! ## The carrier type and its algebra structure -/

/-- Type synonym for the underlying space of `A` carrying `A`'s multiplication. -/
def AlgCarrier (A : Alg7Gen K) : Type _ := V7 K

/-- Forget the carrier synonym. -/
def toV (A : Alg7Gen K) (x : AlgCarrier A) : V7 K := x

/-- View a vector of `K⁷` in the carrier synonym. -/
def ofV (A : Alg7Gen K) (x : V7 K) : AlgCarrier A := x

@[simp] lemma toV_ofV (A : Alg7Gen K) (x : V7 K) : toV A (ofV A x) = x := rfl
@[simp] lemma ofV_toV (A : Alg7Gen K) (x : AlgCarrier A) : ofV A (toV A x) = x := rfl

instance instAddCommGroupCarrier (A : Alg7Gen K) : AddCommGroup (AlgCarrier A) :=
  inferInstanceAs (AddCommGroup (V7 K))

instance instModuleCarrier (A : Alg7Gen K) : Module K (AlgCarrier A) :=
  inferInstanceAs (Module K (V7 K))

instance instMulCarrier (A : Alg7Gen K) : Mul (AlgCarrier A) := ⟨A.mul⟩

noncomputable instance instNonUnitalRingCarrier (A : Alg7Gen K) :
    NonUnitalRing (AlgCarrier A) where
  mul_assoc := by
    intro x y z
    change A.mul (A.mul x y) z = A.mul x (A.mul y z)
    exact A.mul_assoc x y z
  left_distrib := by
    intro x y z
    change A.mul x (y + z) = A.mul x y + A.mul x z
    exact A.mul_add_right x y z
  right_distrib := by
    intro x y z
    change A.mul (x + y) z = A.mul x z + A.mul y z
    exact A.mul_add_left x y z
  zero_mul := by
    intro y
    change A.mul 0 y = 0
    exact A.mul_zero_left y
  mul_zero := by
    intro x
    change A.mul x 0 = 0
    exact A.mul_zero_right x

noncomputable instance instIsScalarTowerCarrier (A : Alg7Gen K) :
    IsScalarTower K (AlgCarrier A) (AlgCarrier A) where
  smul_assoc := by
    intro c x y
    change A.mul (c • x) y = c • A.mul x y
    exact A.mul_smul_left c x y

noncomputable instance instSMulCommClassCarrier (A : Alg7Gen K) :
    SMulCommClass K (AlgCarrier A) (AlgCarrier A) where
  smul_comm := by
    intro c x y
    change c • A.mul x y = A.mul x (c • y)
    exact (A.mul_smul_right c x y).symm

/-- The identity linear equivalence between `AlgCarrier A` and `V7 K`. -/
@[simp] lemma toV_zero (A : Alg7Gen K) : toV A 0 = 0 := rfl
@[simp] lemma toV_add (A : Alg7Gen K) (x y : AlgCarrier A) : toV A (x + y) = toV A x + toV A y := rfl
@[simp] lemma toV_smul (A : Alg7Gen K) (c : K) (x : AlgCarrier A) :
    toV A (c • x) = c • toV A x := rfl
@[simp] lemma toV_neg (A : Alg7Gen K) (x : AlgCarrier A) : toV A (-x) = -toV A x := rfl
@[simp] lemma toV_sub (A : Alg7Gen K) (x y : AlgCarrier A) : toV A (x - y) = toV A x - toV A y := rfl
@[simp] lemma ofV_zero (A : Alg7Gen K) : ofV A 0 = 0 := rfl
@[simp] lemma ofV_add (A : Alg7Gen K) (x y : V7 K) : ofV A (x + y) = ofV A x + ofV A y := rfl
@[simp] lemma ofV_smul (A : Alg7Gen K) (c : K) (x : V7 K) : ofV A (c • x) = c • ofV A x := rfl

noncomputable def carrierEquiv (A : Alg7Gen K) : AlgCarrier A ≃ₗ[K] V7 K where
  toFun x := toV A x
  invFun x := ofV A x
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := rfl
  right_inv x := rfl

@[simp] lemma carrierEquiv_apply (A : Alg7Gen K) (x : AlgCarrier A) :
    carrierEquiv A x = toV A x := rfl

@[simp] lemma carrierEquiv_symm_apply (A : Alg7Gen K) (x : V7 K) :
    (carrierEquiv A).symm x = ofV A x := rfl

@[simp] lemma toV_mul (A : Alg7Gen K) (x y : AlgCarrier A) :
    toV A (x * y) = A.mul (toV A x) (toV A y) := rfl

/-- Image of a submodule of `AlgCarrier A` back in `V7 K`. -/
noncomputable def toVSub (A : Alg7Gen K) (U : Submodule K (AlgCarrier A)) : Submodule K (V7 K) where
  carrier := {x : V7 K | ofV A x ∈ U}
  zero_mem' := by
    change ofV A (0 : V7 K) ∈ U
    exact U.zero_mem
  add_mem' := by
    intro x y hx hy
    change ofV A (x + y) ∈ U
    change ofV A x + ofV A y ∈ U
    exact U.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change ofV A (c • x) ∈ U
    change c • ofV A x ∈ U
    exact U.smul_mem c hx

lemma mem_toVSub {A : Alg7Gen K} {U : Submodule K (AlgCarrier A)} {x : V7 K} :
    x ∈ toVSub A U ↔ ofV A x ∈ U := Iff.rfl

lemma finrank_toVSub (A : Alg7Gen K) (U : Submodule K (AlgCarrier A)) :
    Module.finrank K (toVSub A U) = Module.finrank K U := by
  apply LinearEquiv.finrank_eq
  exact
    { toFun := fun x : {x // x ∈ toVSub A U} => ⟨ofV A x.1, x.2⟩
      invFun := fun y : {y // y ∈ U} => ⟨toV A y.1, y.2⟩
      map_add' := by
        intro x y; ext; rfl
      map_smul' := by
        intro c x; ext; rfl
      left_inv := by
        intro x; ext; simp
      right_inv := by
        intro y; ext; simp }

lemma toVSub_annL (A : Alg7Gen K) :
    toVSub A (Zpd.AnnL K (AlgCarrier A)) = AnnL A := by
  ext x
  rw [mem_toVSub]
  constructor
  · intro hx
    rw [mem_AnnL]
    intro y
    have h := hx (ofV A y)
    have h' := congrArg (toV A) h
    simpa using h'
  · intro hx y
    have h := hx (toV A y)
    change toV A (ofV A x * y) = toV A 0
    rw [toV_mul, toV_ofV, toV_zero]
    exact h

lemma toVSub_annR (A : Alg7Gen K) :
    toVSub A (Zpd.AnnR K (AlgCarrier A)) = AnnR A := by
  ext x
  rw [mem_toVSub]
  constructor
  · intro hx
    rw [mem_AnnR]
    intro y
    have h := hx (ofV A y)
    have h' := congrArg (toV A) h
    simpa using h'
  · intro hx y
    have h := hx (toV A y)
    change toV A (y * ofV A x) = toV A 0
    rw [toV_mul, toV_ofV, toV_zero]
    exact h

lemma image_mul_generators (A : Alg7Gen K) :
    (carrierEquiv A) ''
        {w : AlgCarrier A | ∃ u ∈ (⊤ : Submodule K (AlgCarrier A)),
          ∃ v ∈ (⊤ : Submodule K (AlgCarrier A)), w = u * v} =
      {w : V7 K | ∃ x ∈ (⊤ : Submodule K (V7 K)), ∃ y : V7 K, w = A.mul x y} := by
  ext w
  constructor
  · rintro ⟨w0, ⟨u, -, v, -, rfl⟩, rfl⟩
    exact ⟨toV A u, trivial, toV A v, rfl⟩
  · rintro ⟨x, -, y, rfl⟩
    refine ⟨ofV A x * ofV A y, ⟨ofV A x, trivial, ofV A y, trivial, rfl⟩, ?_⟩
    change toV A (ofV A x * ofV A y) = A.mul x y
    rw [toV_mul, toV_ofV, toV_ofV]

lemma toVSub_eq_map (A : Alg7Gen K) (U : Submodule K (AlgCarrier A)) :
    toVSub A U = U.map (carrierEquiv A).toLinearMap := by
  ext x
  rw [mem_toVSub, Submodule.mem_map]
  constructor
  · intro hx
    refine ⟨ofV A x, hx, ?_⟩
    change toV A (ofV A x) = x
    rfl
  · rintro ⟨u, hu, rfl⟩
    change ofV A (toV A u) ∈ U
    rwa [ofV_toV]

lemma toVSub_sqSubmodule (A : Alg7Gen K) :
    toVSub A (ZpdPeirce.sqSubmodule (K := K) (A := AlgCarrier A)) = A2 A := by
  rw [toVSub_eq_map]
  change (ZpdPeirce.mulSpan (⊤ : Submodule K (AlgCarrier A)) ⊤).map
      (carrierEquiv A).toLinearMap = A2 A
  rw [show ZpdPeirce.mulSpan (⊤ : Submodule K (AlgCarrier A)) ⊤ =
      Submodule.span K {w : AlgCarrier A | ∃ u ∈ (⊤ : Submodule K (AlgCarrier A)),
        ∃ v ∈ (⊤ : Submodule K (AlgCarrier A)), w = u * v} from rfl]
  rw [Submodule.map_span]
  have hset : (carrierEquiv A).toLinearMap ''
        {w : AlgCarrier A | ∃ u ∈ (⊤ : Submodule K (AlgCarrier A)),
          ∃ v ∈ (⊤ : Submodule K (AlgCarrier A)), w = u * v} =
      {w : V7 K | ∃ x ∈ (⊤ : Submodule K (V7 K)), ∃ y : V7 K, w = A.mul x y} := by
    simpa using image_mul_generators A
  rw [hset]
  rfl

lemma finrank_annL_carrier (A : Alg7Gen K) :
    Module.finrank K (Zpd.AnnL K (AlgCarrier A)) = Module.finrank K (AnnL A) := by
  rw [← finrank_toVSub A (Zpd.AnnL K (AlgCarrier A)), toVSub_annL]

lemma finrank_annR_carrier (A : Alg7Gen K) :
    Module.finrank K (Zpd.AnnR K (AlgCarrier A)) = Module.finrank K (AnnR A) := by
  rw [← finrank_toVSub A (Zpd.AnnR K (AlgCarrier A)), toVSub_annR]

lemma finrank_sqSubmodule_carrier (A : Alg7Gen K) :
    Module.finrank K (ZpdPeirce.sqSubmodule (K := K) (A := AlgCarrier A)) =
      Module.finrank K (A2 A) := by
  rw [← finrank_toVSub A (ZpdPeirce.sqSubmodule (K := K) (A := AlgCarrier A)),
    toVSub_sqSubmodule]

lemma finrank_carrier (A : Alg7Gen K) :
    Module.finrank K (AlgCarrier A) = 7 := by
  rw [LinearEquiv.finrank_eq (carrierEquiv A), finrank_V7]

noncomputable instance instFiniteDimensionalCarrier (A : Alg7Gen K) :
    FiniteDimensional K (AlgCarrier A) :=
  Module.Finite.equiv (carrierEquiv A).symm

/-! ## Dimension bounds from the Peirce decomposition -/

section Dimensions

variable (A : Alg7Gen K) (e : AlgCarrier A) (he : e * e = e)

include he in
lemma finrank_peirce_eq_seven :
    Module.finrank K (ZpdPeirce.S (K := K) e) +
      Module.finrank K (ZpdPeirce.X (K := K) e) +
      Module.finrank K (ZpdPeirce.Y (K := K) e) +
      Module.finrank K (ZpdPeirce.C (K := K) e) = 7 := by
  rw [← ZpdPeirce.finrank_peirce e he, finrank_carrier]

include he in
lemma finrank_C2_sup_YX_add_two (hdim : Module.finrank K (AlgCarrier A) = 7)
    (hsq : Module.finrank K (A2 A) = 5) :
    Module.finrank K ↥(ZpdPeirce.C2 (K := K) e ⊔ ZpdPeirce.YX (K := K) e) + 2 =
      Module.finrank K (ZpdPeirce.C (K := K) e) := by
  have hsq' : Module.finrank K (ZpdPeirce.sqSubmodule (K := K) (A := AlgCarrier A)) = 5 := by
    rw [finrank_sqSubmodule_carrier]
    exact hsq
  exact ZpdPeirce.finrank_C2_sup_YX_add_two e he hdim hsq'

include he in
lemma finrank_annL_le_LC :
    Module.finrank K (Zpd.AnnL K (AlgCarrier A)) ≤
      Module.finrank K (ZpdPeirce.X (K := K) e) +
        Module.finrank K (ZpdPeirce.LC (K := K) e) :=
  ZpdPeirce.finrank_annL_le e he

include he in
lemma finrank_annR_le_RC :
    Module.finrank K (Zpd.AnnR K (AlgCarrier A)) ≤
      Module.finrank K (ZpdPeirce.Y (K := K) e) +
        Module.finrank K (ZpdPeirce.RC (K := K) e) :=
  ZpdPeirce.finrank_annR_le e he

include he in
lemma finrank_LC_ge (hL : 4 ≤ Module.finrank K (AnnL A)) :
    4 - Module.finrank K (ZpdPeirce.X (K := K) e) ≤
      Module.finrank K (ZpdPeirce.LC (K := K) e) := by
  have h1 : 4 ≤ Module.finrank K (Zpd.AnnL K (AlgCarrier A)) := by
    rw [finrank_annL_carrier A]; exact hL
  have h2 := finrank_annL_le_LC A e he
  have h3 : 4 ≤ Module.finrank K (ZpdPeirce.X (K := K) e) +
      Module.finrank K (ZpdPeirce.LC (K := K) e) := le_trans h1 h2
  rw [Nat.sub_le_iff_le_add']
  exact h3

include he in
lemma finrank_RC_ge (hR : 4 ≤ Module.finrank K (AnnR A)) :
    4 - Module.finrank K (ZpdPeirce.Y (K := K) e) ≤
      Module.finrank K (ZpdPeirce.RC (K := K) e) := by
  have h1 : 4 ≤ Module.finrank K (Zpd.AnnR K (AlgCarrier A)) := by
    rw [finrank_annR_carrier A]; exact hR
  have h2 := finrank_annR_le_RC A e he
  have h3 : 4 ≤ Module.finrank K (ZpdPeirce.Y (K := K) e) +
      Module.finrank K (ZpdPeirce.RC (K := K) e) := le_trans h1 h2
  rw [Nat.sub_le_iff_le_add']
  exact h3

end Dimensions

end ZpdGenNonnil
