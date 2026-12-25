import Research.Zpd.BalancedTensorAux
import Research.Zpd.BalancedTensorPrimary
import Research.Zpd.BalancedTensorGpk

/-!
# The P48 §4 families `T_{s,r,c}` and `U_p` (items `thm:Tsrc-ranks` and `prop:Up-coupled`)**

# The reduced `p`-primary families `T_{s,r,c}` and `U_p` (P48 Section 4)

This file constructs, for a reduced abelian `p`-group `G` with a distinguished
element `x0` of exact order `p` such that `K(G) = <x0>`:

* the coupled rings `U_p` (P48 Proposition 4.2), whose square is
  `(Z/p)^2` while the commutator ideal is `Z/p`;
* the family `T_{s,r,c}` (P48 Theorem 4.3), whose first Ulm subgroup,
  square and commutator ideal are `(Z/p)^s`, `(Z/p)^r` and `(Z/p)^c`.

All rings are built inside the namespace `Zpd.BalancedTensorRing` and reuse
`ulmSubgroup`, `prodAddSubgroup`, `commutatorIdeal`, `lem_tensor_null` from the
shared modules.
-/

open scoped TensorProduct

namespace Zpd.BalancedTensorRing

universe u

/-! ## Elementary additive helpers -/

section AddHelpers

lemma prod_nsmul_mk {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (n : ℕ) (a : A) (b : B) : n • (a, b) = (n • a, n • b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [succ_nsmul, ih, succ_nsmul, succ_nsmul]
      rfl

lemma fun_nsmul_apply {I G : Type*} [AddCommGroup G] (n : ℕ) (f : I → G) (i : I) :
    (n • f) i = n • f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [succ_nsmul, succ_nsmul, Pi.add_apply, ih]

end AddHelpers

/-! ## The first Ulm subgroup in products and function groups -/

section UlmBasic

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

lemma ulmSubgroup_prod_mem (x : A × B) :
    x ∈ ulmSubgroup (A × B) ↔ x.1 ∈ ulmSubgroup A ∧ x.2 ∈ ulmSubgroup B := by
  constructor
  · intro hx
    constructor
    · intro n hn
      obtain ⟨w, hw⟩ := (mem_ulmSubgroup.mp hx) n hn
      refine ⟨w.1, ?_⟩
      have h := congrArg Prod.fst hw
      rw [prod_nsmul_mk] at h
      exact h
    · intro n hn
      obtain ⟨w, hw⟩ := (mem_ulmSubgroup.mp hx) n hn
      refine ⟨w.2, ?_⟩
      have h := congrArg Prod.snd hw
      rw [prod_nsmul_mk] at h
      exact h
  · rintro ⟨h1, h2⟩ n hn
    obtain ⟨w1, hw1⟩ := h1 n hn
    obtain ⟨w2, hw2⟩ := h2 n hn
    refine ⟨(w1, w2), ?_⟩
    rw [prod_nsmul_mk, hw1, hw2]

lemma ulmSubgroup_fun_mem {I G : Type*} [AddCommGroup G] (f : I → G) :
    f ∈ ulmSubgroup (I → G) ↔ ∀ i, f i ∈ ulmSubgroup G := by
  constructor
  · intro hf i n hn
    obtain ⟨w, hw⟩ := (mem_ulmSubgroup.mp hf) n hn
    refine ⟨w i, ?_⟩
    have h := congrFun hw i
    rw [fun_nsmul_apply] at h
    exact h
  · intro h n hn
    refine ⟨fun i => Classical.choose (mem_ulmSubgroup.mp (h i) n hn), ?_⟩
    funext i
    rw [fun_nsmul_apply]
    exact Classical.choose_spec (mem_ulmSubgroup.mp (h i) n hn)

lemma ulmSubgroup_eq_bot_of_nsmul_eq_zero {V : Type*} [AddCommGroup V]
    {p : ℕ} (hp : 1 ≤ p) (hV : ∀ v : V, p • v = 0) :
    ulmSubgroup V = ⊥ := by
  ext v
  simp only [AddSubgroup.mem_bot]
  constructor
  · intro hv
    obtain ⟨w, hw⟩ := (mem_ulmSubgroup.mp hv) p hp
    rw [← hw]
    exact hV w
  · intro h
    subst h
    exact (ulmSubgroup V).zero_mem

end UlmBasic

/-! ## Lifting `ZMod p` into an abelian group and coefficients in `K(G)` -/

section ZModLift

variable {G : Type*} [AddCommGroup G]

/-- The additive homomorphism `ZMod p →+ G` sending `1` to `x0`, when
`p • x0 = 0`. -/
noncomputable def zmodToG1 (p : ℕ) (x0 : G) (hpx : p • x0 = 0) : ZMod p →+ G :=
  ZMod.lift p ⟨zmultiplesHom G x0, by
    change (zmultiplesHom G x0) ((p : ℕ) : ℤ) = 0
    rw [zmultiplesHom_apply, natCast_zsmul, hpx]⟩

lemma zmodToG1_one (p : ℕ) (x0 : G) (hpx : p • x0 = 0) :
    zmodToG1 p x0 hpx 1 = x0 := by
  have h := ZMod.lift_coe p
    (⟨zmultiplesHom G x0, by
      change (zmultiplesHom G x0) ((p : ℕ) : ℤ) = 0
      rw [zmultiplesHom_apply, natCast_zsmul, hpx]⟩ :
      { f : ℤ →+ G // f ((p : ℕ) : ℤ) = 0 }) (1 : ℤ)
  rw [Int.cast_one] at h
  change (ZMod.lift p
    ⟨zmultiplesHom G x0, by
      change (zmultiplesHom G x0) ((p : ℕ) : ℤ) = 0
      rw [zmultiplesHom_apply, natCast_zsmul, hpx]⟩ :
      ZMod p →+ G) 1 = x0
  rw [h, zmultiplesHom_apply]
  simp only [one_zsmul]

lemma zmodToG1_natCast (p : ℕ) (x0 : G) (hpx : p • x0 = 0) (m : ℕ) :
    zmodToG1 p x0 hpx (m : ZMod p) = m • x0 := by
  have h1 : (m : ZMod p) = m • (1 : ZMod p) := by
    rw [nsmul_eq_mul, mul_one]
  rw [h1, map_nsmul, zmodToG1_one]

lemma zmodToG1_intCast (p : ℕ) (x0 : G) (hpx : p • x0 = 0) (z : ℤ) :
    zmodToG1 p x0 hpx (z : ZMod p) = z • x0 := by
  have h := ZMod.lift_coe p
    (⟨zmultiplesHom G x0, by
      change (zmultiplesHom G x0) ((p : ℕ) : ℤ) = 0
      rw [zmultiplesHom_apply, natCast_zsmul, hpx]⟩ :
      { f : ℤ →+ G // f ((p : ℕ) : ℤ) = 0 }) z
  change (ZMod.lift p
    ⟨zmultiplesHom G x0, by
      change (zmultiplesHom G x0) ((p : ℕ) : ℤ) = 0
      rw [zmultiplesHom_apply, natCast_zsmul, hpx]⟩ :
      ZMod p →+ G) (z : ZMod p) = z • x0
  rw [h, zmultiplesHom_apply]

lemma zmodToG_mem_zmultiples (p : ℕ) (hp : Nat.Prime p) (x0 : G)
    (hpx : p • x0 = 0) (z : ZMod p) :
    zmodToG1 p x0 hpx z ∈ AddSubgroup.zmultiples x0 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hz : ((z.val : ℕ) : ZMod p) = z := ZMod.natCast_zmod_val z
  rw [← hz, zmodToG1_natCast]
  have hzval : ((z.val : ℤ) • x0) = (z.val • x0) := by rw [natCast_zsmul]
  rw [← hzval]
  exact AddSubgroup.zsmul_mem_zmultiples x0 (z.val : ℤ)

lemma zmodToG_eq_zero_iff (p : ℕ) (hp : Nat.Prime p) (x0 : G)
    (hpx : p • x0 = 0) (hx0 : x0 ≠ 0) (z : ZMod p) :
    zmodToG1 p x0 hpx z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    haveI : Fact p.Prime := ⟨hp⟩
    haveI : NeZero p := ⟨hp.ne_zero⟩
    have hord : addOrderOf x0 = p := addOrderOf_eq_prime hpx hx0
    have hzval : ((z.val : ℕ) : ZMod p) = z := ZMod.natCast_zmod_val z
    have hkill : z.val • x0 = 0 := by
      rw [← hzval, zmodToG1_natCast] at hz
      exact hz
    have hdvd0 : addOrderOf x0 ∣ z.val :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill
    obtain ⟨c, hc⟩ := hdvd0
    have hdvd : p ∣ z.val := ⟨c, by rw [hc, hord]⟩
    have hlt : z.val < p := ZMod.val_lt z
    have hzero : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    rw [← hzval, hzero]
    simp only [Nat.cast_zero]
  · intro h
    rw [h, map_zero]

lemma zmodToG1_injective (p : ℕ) (hp : Nat.Prime p) (x0 : G)
    (hpx : p • x0 = 0) (hx0 : x0 ≠ 0) :
    Function.Injective (zmodToG1 p x0 hpx) := by
  intro a b hab
  have hzero : zmodToG1 p x0 hpx (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  have h : a - b = 0 :=
    (zmodToG_eq_zero_iff p hp x0 hpx hx0 (a - b)).mp hzero
  exact sub_eq_zero.mp h

/-- The subgroup of functions `Fin s → G` taking values in `⟨x0⟩`. -/
def KFun (s : ℕ) (G : Type*) [AddCommGroup G] (x0 : G) : AddSubgroup (Fin s → G) where
  carrier := { a | ∀ i, a i ∈ AddSubgroup.zmultiples x0 }
  zero_mem' := by
    intro i
    simp only [Pi.zero_apply]
    exact (AddSubgroup.zmultiples x0).zero_mem
  add_mem' := by
    intro a b ha hb i
    simp only [Pi.add_apply]
    exact (AddSubgroup.zmultiples x0).add_mem (ha i) (hb i)
  neg_mem' := by
    intro a ha i
    simp only [Pi.neg_apply]
    exact (AddSubgroup.zmultiples x0).neg_mem (ha i)

lemma ulmSubgroup_fun_eq {G : Type*} [AddCommGroup G] (s : ℕ) (x0 : G)
    (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    ulmSubgroup (Fin s → G) = KFun s G x0 := by
  ext a
  rw [ulmSubgroup_fun_mem]
  constructor
  · intro h i
    have hi := h i
    rwa [hK] at hi
  · intro h i
    rw [hK]
    exact h i

/-- Coordinatewise map `(Fin s → ZMod p) →+ (Fin s → G)` induced by
`zmodToG1`. -/
noncomputable def zmodPiToG (s : ℕ) (p : ℕ) (x0 : G) (hpx : p • x0 = 0) :
    (Fin s → ZMod p) →+ (Fin s → G) where
  toFun c := fun i => zmodToG1 p x0 hpx (c i)
  map_zero' := by
    funext i
    simp only [Pi.zero_apply, map_zero]
  map_add' c d := by
    funext i
    simp only [Pi.add_apply, map_add]

/-- The additive isomorphism `(Z/p)^s ≅ K(G)^s` when `K(G) = ⟨x0⟩` and `x0`
has exact order `p`. -/
noncomputable def KFunEquiv (s : ℕ) (p : ℕ) (hp : Nat.Prime p) (x0 : G)
    (hpx : p • x0 = 0) (hx0 : x0 ≠ 0) :
    (Fin s → ZMod p) ≃+ KFun s G x0 := by
  let φ : (Fin s → ZMod p) →+ KFun s G x0 :=
    (zmodPiToG s p x0 hpx).codRestrict (KFun s G x0)
      (fun c i => zmodToG_mem_zmultiples p hp x0 hpx (c i))
  refine AddEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro c d hcd
    funext i
    have hi := congrFun (congrArg Subtype.val hcd) i
    exact zmodToG1_injective p hp x0 hpx hx0 hi
  · intro k
    have hmem : ∀ i, ∃ n : ℤ, n • x0 = k.1 i :=
      fun i => AddSubgroup.mem_zmultiples_iff.mp (k.2 i)
    refine ⟨fun i => ((Classical.choose (hmem i) : ℤ) : ZMod p), ?_⟩
    apply Subtype.ext
    funext i
    change zmodToG1 p x0 hpx ((Classical.choose (hmem i) : ℤ) : ZMod p) = k.1 i
    rw [zmodToG1_intCast]
    exact Classical.choose_spec (hmem i)

end ZModLift

/-! ## Coupled rings `A × V` with multiplication `(a,v)(b,w) = (β v w, 0)` -/

section CoupledRing

variable {A V : Type*} [AddCommGroup A] [AddCommGroup V]

/-- The multiplication map underlying a coupled ring. -/
def coupledMul (K : AddSubgroup A) (β : V →+ V →+ K) (x y : A × V) : A × V :=
  (((β x.2 y.2 : K) : A), 0)

lemma coupledMul_snd (K : AddSubgroup A) (β : V →+ V →+ K) (x y : A × V) :
    (coupledMul K β x y).2 = 0 := rfl

lemma coupledMul_fst (K : AddSubgroup A) (β : V →+ V →+ K) (x y : A × V) :
    (coupledMul K β x y).1 = ((β x.2 y.2 : K) : A) := rfl

lemma coupledMul_assoc (K : AddSubgroup A) (β : V →+ V →+ K) (x y z : A × V) :
    coupledMul K β (coupledMul K β x y) z =
      coupledMul K β x (coupledMul K β y z) := by
  apply Prod.ext
  · change ((β (coupledMul K β x y).2 z.2 : K) : A) =
      ((β x.2 (coupledMul K β y z).2 : K) : A)
    rw [coupledMul_snd, coupledMul_snd]
    have h1 : β (0 : V) z.2 = 0 := by
      rw [map_zero]
      rfl
    have h2 : β x.2 0 = 0 := map_zero (β x.2)
    rw [h1, h2]
  · rfl

lemma coupledMul_zero_left (K : AddSubgroup A) (β : V →+ V →+ K) (x : A × V) :
    coupledMul K β 0 x = 0 := by
  apply Prod.ext
  · change ((β (0 : V) x.2 : K) : A) = (0 : A × V).1
    rw [map_zero]
    rfl
  · rfl

lemma coupledMul_zero_right (K : AddSubgroup A) (β : V →+ V →+ K) (x : A × V) :
    coupledMul K β x 0 = 0 := by
  apply Prod.ext
  · change ((β x.2 (0 : V) : K) : A) = (0 : A × V).1
    rw [map_zero]
    rfl
  · rfl

lemma coupledMul_add_left (K : AddSubgroup A) (β : V →+ V →+ K) (x y z : A × V) :
    coupledMul K β x (y + z) = coupledMul K β x y + coupledMul K β x z := by
  apply Prod.ext
  · change ((β x.2 (y.2 + z.2) : K) : A) =
      ((β x.2 y.2 : K) : A) + ((β x.2 z.2 : K) : A)
    rw [map_add]
    rfl
  · change (0 : V) = (0 : V) + (0 : V)
    rw [add_zero]

lemma coupledMul_add_right (K : AddSubgroup A) (β : V →+ V →+ K) (x y z : A × V) :
    coupledMul K β (x + y) z = coupledMul K β x z + coupledMul K β y z := by
  apply Prod.ext
  · change ((β (x.2 + y.2) z.2 : K) : A) =
      ((β x.2 z.2 : K) : A) + ((β y.2 z.2 : K) : A)
    rw [map_add]
    rfl
  · change (0 : V) = (0 : V) + (0 : V)
    rw [add_zero]

/-- The nonunital ring structure on `A × V` with multiplication
`(a,v) * (b,w) = (β v w, 0)`. -/
noncomputable def coupledRing (K : AddSubgroup A) (β : V →+ V →+ K) : NonUnitalRing (A × V) where
  mul := coupledMul K β
  mul_assoc := coupledMul_assoc K β
  zero_mul := coupledMul_zero_left K β
  mul_zero := coupledMul_zero_right K β
  left_distrib := coupledMul_add_left K β
  right_distrib := coupledMul_add_right K β

end CoupledRing

/-! ## General consequences for coupled rings -/

section CoupledProperties

variable {A V : Type*} [AddCommGroup A] [AddCommGroup V]

/-- A coupled ring is additively torsion when both factors are. -/
lemma coupled_isTorsionRing (K : AddSubgroup A) (β : V →+ V →+ K)
    (hA : ∀ a : A, ∃ m : ℕ, 1 ≤ m ∧ m • a = 0)
    (hV : ∀ v : V, ∃ m : ℕ, 1 ≤ m ∧ m • v = 0) :
    @IsTorsionRing (A × V) (coupledRing K β) := by
  rintro ⟨a, v⟩
  obtain ⟨ma, hma1, hma⟩ := hA a
  obtain ⟨mv, hmv1, hmv⟩ := hV v
  refine ⟨ma * mv, ?_, ?_⟩
  · simpa only [one_mul] using Nat.mul_le_mul hma1 hmv1
  · have h1 : (ma * mv) • a = 0 := by
      calc
        (ma * mv) • a = (mv * ma) • a := by rw [mul_comm]
        _ = mv • (ma • a) := mul_nsmul' a mv ma
        _ = 0 := by rw [hma, smul_zero]
    have h2 : (ma * mv) • v = 0 := by
      calc
        (ma * mv) • v = ma • (mv • v) := mul_nsmul' v ma mv
        _ = 0 := by rw [hmv, smul_zero]
    calc
      (ma * mv) • (a, v) = ((ma * mv) • a, (ma * mv) • v) :=
        prod_nsmul_mk (ma * mv) a v
      _ = (0, 0) := by rw [h1, h2]
      _ = 0 := rfl

/-- The first Ulm subgroup of a coupled ring is `K × 0` when `K = K(A)` and
`K(V) = 0`. -/
lemma ulmSubgroup_coupled_mem (K : AddSubgroup A) (β : V →+ V →+ K)
    (hA : ulmSubgroup A = K) (hV : ulmSubgroup V = ⊥) (x : A × V) :
    x ∈ ulmSubgroup (A × V) ↔ x.1 ∈ K ∧ x.2 = 0 := by
  rw [ulmSubgroup_prod_mem, hA, hV]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa only [AddSubgroup.mem_bot] using h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa only [AddSubgroup.mem_bot] using h2

/-- An element of the first Ulm subgroup annihilates a torsion ring on the
left. -/
lemma ulm_mul_eq_zero_tsrc {R : Type*} [NonUnitalRing R] (hR : IsTorsionRing R)
    {u : R} (hu : u ∈ ulmSubgroup R) (r : R) : u * r = 0 := by
  obtain ⟨m, hm1, hmr⟩ := hR r
  obtain ⟨s, hs⟩ := (mem_ulmSubgroup.mp hu) m hm1
  calc
    u * r = (m • s) * r := by rw [hs]
    _ = m • (s * r) := (nsmul_mul_right_eq m s r).symm
    _ = s * (m • r) := nsmul_mul_left_eq m s r
    _ = s * 0 := by rw [hmr]
    _ = 0 := mul_zero s

/-- An element of the first Ulm subgroup annihilates a torsion ring on the
right. -/
lemma ulm_mul_eq_zero_right_tsrc {R : Type*} [NonUnitalRing R] (hR : IsTorsionRing R)
    {u : R} (hu : u ∈ ulmSubgroup R) (r : R) : r * u = 0 := by
  obtain ⟨m, hm1, hmr⟩ := hR r
  obtain ⟨s, hs⟩ := (mem_ulmSubgroup.mp hu) m hm1
  calc
    r * u = r * (m • s) := by rw [hs]
    _ = m • (r * s) := (nsmul_mul_left_eq m r s).symm
    _ = (m • r) * s := nsmul_mul_right_eq m r s
    _ = 0 * s := by rw [hmr]
    _ = 0 := zero_mul s

/-- If the additive commutator subgroup lies in the first Ulm subgroup of a
torsion ring, then the two-sided commutator ideal equals the additive
commutator subgroup. -/
lemma commutatorIdeal_eq_commutatorSubgroup_of_le_ulm {R : Type*} [NonUnitalRing R]
    (hR : IsTorsionRing R) (hle : commutatorSubgroup R ≤ ulmSubgroup R) :
    ∀ x : R, x ∈ commutatorIdeal R ↔ x ∈ commutatorSubgroup R := by
  intro x
  constructor
  · intro hx
    change x ∈ TwoSidedIdeal.span (commutatorSet R) at hx
    refine TwoSidedIdeal.span_induction
      (p := fun y _ => y ∈ commutatorSubgroup R) ?_ ?_ ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact AddSubgroup.subset_closure hy
    · exact (commutatorSubgroup R).zero_mem
    · intro y z hy hz ihy ihz
      exact (commutatorSubgroup R).add_mem ihy ihz
    · intro y hy ihy
      exact (commutatorSubgroup R).neg_mem ihy
    · intro a y hy ihy
      have hulm : y ∈ ulmSubgroup R := hle ihy
      rw [ulm_mul_eq_zero_right_tsrc hR hulm a]
      exact (commutatorSubgroup R).zero_mem
    · intro b y hy ihy
      have hulm : y ∈ ulmSubgroup R := hle ihy
      rw [ulm_mul_eq_zero_tsrc hR hulm b]
      exact (commutatorSubgroup R).zero_mem
  · intro hx
    exact mem_commutatorIdeal_of_mem_commutatorSubgroup hx

/-- A torsion ring whose products all lie in the first Ulm subgroup satisfies
the balanced tensor identity. -/
lemma balanced_of_products_mem_ulm_tsrc {R : Type*} [NonUnitalRing R]
    (hR : IsTorsionRing R) (hsq : ∀ a b : R, a * b ∈ ulmSubgroup R) :
    BalancedTensorIdentity R := by
  intro a b c
  have h1 : (a * b) ⊗ₜ[ℤ] c = 0 := (lem_tensor_null hR (hsq a b) c).1
  have h2 : a ⊗ₜ[ℤ] (b * c) = 0 := (lem_tensor_null hR (hsq b c) a).2
  rw [h1, h2]

/-- Every product of a coupled ring lies in the first Ulm subgroup `K × 0`
when `K = K(A)`. -/
lemma coupledMul_mem_ulm (K : AddSubgroup A) (β : V →+ V →+ K)
    (hA : ulmSubgroup A = K) (hV : ulmSubgroup V = ⊥) (x y : A × V) :
    coupledMul K β x y ∈ ulmSubgroup (A × V) := by
  rw [ulmSubgroup_coupled_mem K β hA hV]
  exact ⟨(β x.2 y.2).2, rfl⟩

end CoupledProperties

/-! ## The family `T_{s,r,c}` -/

section TsrcDefs

variable {G : Type*} [AddCommGroup G]

/-- The additive group underlying `T_{s,r,c}`:
`(K(G))^s × (Z/p)^{2r}` in coordinates. -/
abbrev Tsrc (G : Type*) [AddCommGroup G] (p s r : ℕ) : Type _ :=
  (Fin s → G) × ((Fin r → ZMod p) × (Fin r → ZMod p))

/-- The coefficient function of the bilinear map defining `T_{s,r,c}` at
coordinate `i : Fin s`. -/
def TsrcCoeff (p s r c : ℕ) (v w : (Fin r → ZMod p) × (Fin r → ZMod p)) (i : Fin s) :
    ZMod p :=
  if h : (i : ℕ) < r then
    if (i : ℕ) < c then
      v.1 ⟨i, h⟩ * w.2 ⟨i, h⟩
    else
      v.1 ⟨i, h⟩ * w.2 ⟨i, h⟩ + v.2 ⟨i, h⟩ * w.1 ⟨i, h⟩
  else 0

lemma TsrcCoeff_add_left (p s r c : ℕ) (v₁ v₂ w : (Fin r → ZMod p) × (Fin r → ZMod p))
    (i : Fin s) :
    TsrcCoeff p s r c (v₁ + v₂) w i =
      TsrcCoeff p s r c v₁ w i + TsrcCoeff p s r c v₂ w i := by
  unfold TsrcCoeff
  by_cases h : (i : ℕ) < r
  · rw [dif_pos h, dif_pos h, dif_pos h]
    by_cases hc : (i : ℕ) < c
    · rw [if_pos hc, if_pos hc, if_pos hc]
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
    · rw [if_neg hc, if_neg hc, if_neg hc]
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
  · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]

lemma TsrcCoeff_add_right (p s r c : ℕ) (v w₁ w₂ : (Fin r → ZMod p) × (Fin r → ZMod p))
    (i : Fin s) :
    TsrcCoeff p s r c v (w₁ + w₂) i =
      TsrcCoeff p s r c v w₁ i + TsrcCoeff p s r c v w₂ i := by
  unfold TsrcCoeff
  by_cases h : (i : ℕ) < r
  · rw [dif_pos h, dif_pos h, dif_pos h]
    by_cases hc : (i : ℕ) < c
    · rw [if_pos hc, if_pos hc, if_pos hc]
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
    · rw [if_neg hc, if_neg hc, if_neg hc]
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
  · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]

lemma TsrcCoeff_zero_left (p s r c : ℕ) (w : (Fin r → ZMod p) × (Fin r → ZMod p))
    (i : Fin s) : TsrcCoeff p s r c 0 w i = 0 := by
  unfold TsrcCoeff
  by_cases h : (i : ℕ) < r
  · rw [dif_pos h]
    by_cases hc : (i : ℕ) < c
    · rw [if_pos hc]
      simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul]
    · rw [if_neg hc]
      simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul, add_zero]
  · rw [dif_neg h]

lemma TsrcCoeff_zero_right (p s r c : ℕ) (v : (Fin r → ZMod p) × (Fin r → ZMod p))
    (i : Fin s) : TsrcCoeff p s r c v 0 i = 0 := by
  unfold TsrcCoeff
  by_cases h : (i : ℕ) < r
  · rw [dif_pos h]
    by_cases hc : (i : ℕ) < c
    · rw [if_pos hc]
      simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero]
    · rw [if_neg hc]
      simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, add_zero]
  · rw [dif_neg h]

/-- The bilinear map defining `T_{s,r,c}`, valued in `K(G)^s`. -/
noncomputable def TsrcBetaFun (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (v w : (Fin r → ZMod p) × (Fin r → ZMod p)) : KFun s G x0 :=
  ⟨fun i => zmodToG1 p x0 hpx (TsrcCoeff p s r c v w i),
   fun i => zmodToG_mem_zmultiples p hp x0 hpx _⟩

/-- The biadditive map `V × V →+ K(G)^s` defining `T_{s,r,c}`. -/
noncomputable def TsrcBeta (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) :
    ((Fin r → ZMod p) × (Fin r → ZMod p)) →+
      (((Fin r → ZMod p) × (Fin r → ZMod p)) →+ KFun s G x0) where
  toFun v :=
    { toFun := fun w => TsrcBetaFun p hp s r c x0 hpx v w
      map_zero' := by
        apply Subtype.ext
        funext i
        change zmodToG1 p x0 hpx (TsrcCoeff p s r c v 0 i) = 0
        rw [TsrcCoeff_zero_right, map_zero]
      map_add' := by
        intro w₁ w₂
        apply Subtype.ext
        funext i
        change zmodToG1 p x0 hpx (TsrcCoeff p s r c v (w₁ + w₂) i) =
          zmodToG1 p x0 hpx (TsrcCoeff p s r c v w₁ i) +
            zmodToG1 p x0 hpx (TsrcCoeff p s r c v w₂ i)
        rw [TsrcCoeff_add_right, map_add] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro w
    apply Subtype.ext
    funext i
    change zmodToG1 p x0 hpx (TsrcCoeff p s r c 0 w i) = 0
    rw [TsrcCoeff_zero_left, map_zero]
  map_add' := by
    intro v₁ v₂
    apply AddMonoidHom.ext
    intro w
    apply Subtype.ext
    funext i
    change zmodToG1 p x0 hpx (TsrcCoeff p s r c (v₁ + v₂) w i) =
      zmodToG1 p x0 hpx (TsrcCoeff p s r c v₁ w i) +
        zmodToG1 p x0 hpx (TsrcCoeff p s r c v₂ w i)
    rw [TsrcCoeff_add_left, map_add]

/-- The nonunital ring structure on `T_{s,r,c}`. -/
noncomputable def TsrcRing (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) : NonUnitalRing (Tsrc G p s r) :=
  coupledRing (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)

end TsrcDefs

/-! ## Coefficient extraction in `K(G)` -/

section ZModCoeff

variable {G : Type*} [AddCommGroup G] {ι : Type*}

/-- Extract a `ZMod p` coefficient from an element of `⟨x0⟩`. -/
noncomputable def zmodCoeff (p : ℕ) (x0 : G) (hpx : p • x0 = 0) (f : ι → G)
    (hf : ∀ i, f i ∈ AddSubgroup.zmultiples x0) (i : ι) : ZMod p :=
  ((Classical.choose (AddSubgroup.mem_zmultiples_iff.mp (hf i)) : ℤ) : ZMod p)

lemma zmodCoeff_spec (p : ℕ) (x0 : G) (hpx : p • x0 = 0) (f : ι → G)
    (hf : ∀ i, f i ∈ AddSubgroup.zmultiples x0) (i : ι) :
    zmodToG1 p x0 hpx (zmodCoeff p x0 hpx f hf i) = f i := by
  unfold zmodCoeff
  rw [zmodToG1_intCast]
  exact Classical.choose_spec (AddSubgroup.mem_zmultiples_iff.mp (hf i))

lemma zmodCoeff_add (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (hx0 : x0 ≠ 0) (f g : ι → G)
    (hf : ∀ i, f i ∈ AddSubgroup.zmultiples x0)
    (hg : ∀ i, g i ∈ AddSubgroup.zmultiples x0) (i : ι) :
    zmodCoeff p x0 hpx (f + g)
        (fun j => (AddSubgroup.zmultiples x0).add_mem (hf j) (hg j)) i =
      zmodCoeff p x0 hpx f hf i + zmodCoeff p x0 hpx g hg i := by
  apply zmodToG1_injective p hp x0 hpx hx0
  rw [map_add, zmodCoeff_spec, zmodCoeff_spec, zmodCoeff_spec]
  exact Pi.add_apply f g i

lemma zmodCoeff_eq (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (hx0 : x0 ≠ 0) (f : ι → G) (hf : ∀ i, f i ∈ AddSubgroup.zmultiples x0)
    (c : ι → ZMod p) (hc : ∀ i, zmodToG1 p x0 hpx (c i) = f i) (i : ι) :
    zmodCoeff p x0 hpx f hf i = c i := by
  apply zmodToG1_injective p hp x0 hpx hx0
  rw [zmodCoeff_spec]
  exact (hc i).symm

end ZModCoeff

/-! ## The Ulm subgroup of a coupled ring as a coefficient group -/

section CoupledUlmEquiv

variable {A V : Type*} [AddCommGroup A] [AddCommGroup V]

/-- An additive isomorphism between the first Ulm subgroup of a coupled ring
and any coefficient group isomorphic to `K`. -/
noncomputable def ulmSubgroup_coupledEquiv (K : AddSubgroup A) (β : V →+ V →+ K)
    (hA : ulmSubgroup A = K) (hV : ulmSubgroup V = ⊥)
    {C : Type*} [AddCommGroup C] (e : C ≃+ K) :
    ulmSubgroup (A × V) ≃+ C := by
  let f : ulmSubgroup (A × V) →+ C :=
    { toFun := fun u =>
        e.symm ⟨u.1.1, ((ulmSubgroup_coupled_mem K β hA hV u.1).mp u.2).1⟩
      map_zero' := by
        rw [← map_zero e.symm]
        exact congrArg e.symm (Subtype.ext rfl)
      map_add' := by
        intro u w
        rw [← map_add e.symm]
        exact congrArg e.symm (Subtype.ext rfl) }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro u w huw
    have h1 : (⟨u.1.1, ((ulmSubgroup_coupled_mem K β hA hV u.1).mp u.2).1⟩ : K) =
        ⟨w.1.1, ((ulmSubgroup_coupled_mem K β hA hV w.1).mp w.2).1⟩ :=
      e.symm.injective huw
    have h2 : u.1.1 = w.1.1 := congrArg Subtype.val h1
    have hu2 : u.1.2 = 0 := ((ulmSubgroup_coupled_mem K β hA hV u.1).mp u.2).2
    have hw2 : w.1.2 = 0 := ((ulmSubgroup_coupled_mem K β hA hV w.1).mp w.2).2
    apply Subtype.ext
    exact Prod.ext h2 (by rw [hu2, hw2])
  · intro c
    let u0 : A × V := ((e c : K).1, 0)
    have hu0 : u0 ∈ ulmSubgroup (A × V) := by
      rw [ulmSubgroup_coupled_mem K β hA hV]
      exact ⟨(e c).2, rfl⟩
    refine ⟨⟨u0, hu0⟩, ?_⟩
    change e.symm ⟨u0.1, ((ulmSubgroup_coupled_mem K β hA hV u0).mp hu0).1⟩ = c
    have hsub : (⟨u0.1, ((ulmSubgroup_coupled_mem K β hA hV u0).mp hu0).1⟩ : K) = e c := by
      apply Subtype.ext
      rfl
    rw [hsub]
    exact e.symm_apply_apply c

end CoupledUlmEquiv

/-! ## A basis expansion in `(Z/p)^r` -/

section BasisExpansion

lemma fun_eq_sum_nsmul_single {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) [NeZero p]
    (f : ι → ZMod p) :
    f = ∑ i : ι, (f i).val • (Pi.single i (1 : ZMod p) : ι → ZMod p) := by
  funext j
  rw [Finset.sum_apply]
  have hterm : ∀ i : ι, ((f i).val • (Pi.single i (1 : ZMod p) : ι → ZMod p)) j =
      if i = j then f i else 0 := by
    intro i
    rw [fun_nsmul_apply, Pi.single_apply]
    by_cases hij : j = i
    · rw [if_pos hij, if_pos hij.symm, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · rw [if_neg hij, if_neg (fun h => hij h.symm), smul_zero]
  rw [Finset.sum_eq_single j]
  · rw [hterm j, if_pos rfl]
  · intro i hi hij
    rw [hterm i, if_neg hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end BasisExpansion

/-! ## The square of `T_{s,r,c}` as a range of supported coefficient maps -/

section TsrcSupport

variable {G : Type*} [AddCommGroup G]

/-- The map sending a coefficient vector supported on the first `n` coordinates
into `T_{s,r,c}`. -/
noncomputable def TsrcSupportHom (p : ℕ) (hp : Nat.Prime p) (s r : ℕ) (n : ℕ) (hn : n ≤ s)
    (x0 : G) (hpx : p • x0 = 0) :
    (Fin n → ZMod p) →+ Tsrc G p s r where
  toFun cv :=
    ((fun i : Fin s => if h : (i : ℕ) < n then zmodToG1 p x0 hpx (cv ⟨i, h⟩) else 0),
      (0, 0))
  map_zero' := by
    apply Prod.ext
    · funext i
      change (if h : (i : ℕ) < n then zmodToG1 p x0 hpx ((0 : Fin n → ZMod p) ⟨i, h⟩) else 0) = 0
      by_cases h : (i : ℕ) < n
      · rw [dif_pos h]
        change zmodToG1 p x0 hpx (0 : ZMod p) = 0
        rw [map_zero]
      · rw [dif_neg h]
    · change (0 : (Fin r → ZMod p) × (Fin r → ZMod p)) = 0
      rfl
  map_add' := by
    intro cv dw
    apply Prod.ext
    · funext i
      change (if h : (i : ℕ) < n then
          zmodToG1 p x0 hpx ((cv + dw) ⟨i, h⟩) else 0) =
        (if h : (i : ℕ) < n then zmodToG1 p x0 hpx (cv ⟨i, h⟩) else 0) +
          (if h : (i : ℕ) < n then zmodToG1 p x0 hpx (dw ⟨i, h⟩) else 0)
      by_cases h : (i : ℕ) < n
      · rw [dif_pos h, dif_pos h, dif_pos h]
        exact map_add (zmodToG1 p x0 hpx) (cv ⟨i, h⟩) (dw ⟨i, h⟩)
      · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
    · change (0 : (Fin r → ZMod p) × (Fin r → ZMod p)) = 0 + 0
      rw [add_zero]

noncomputable def TsrcSqSubgroup (p : ℕ) (hp : Nat.Prime p) (s r : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hrs : r ≤ s) : AddSubgroup (Tsrc G p s r) :=
  (TsrcSupportHom p hp s r r hrs x0 hpx).range

lemma mem_TsrcSqSubgroup_iff (p : ℕ) (hp : Nat.Prime p) (s r : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hrs : r ≤ s) (z : Tsrc G p s r) :
    z ∈ TsrcSqSubgroup p hp s r x0 hpx hrs ↔
      z.2 = 0 ∧ (∀ i : Fin s, (i : ℕ) < r → z.1 i ∈ AddSubgroup.zmultiples x0) ∧
        (∀ i : Fin s, r ≤ (i : ℕ) → z.1 i = 0) := by
  constructor
  · intro hz
    rw [TsrcSqSubgroup, AddMonoidHom.mem_range] at hz
    obtain ⟨cv, rfl⟩ := hz
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi
      change (if h : (i : ℕ) < r then zmodToG1 p x0 hpx (cv ⟨i, h⟩) else 0) ∈
        AddSubgroup.zmultiples x0
      rw [dif_pos hi]
      exact zmodToG_mem_zmultiples p hp x0 hpx _
    · intro i hi
      change (if h : (i : ℕ) < r then zmodToG1 p x0 hpx (cv ⟨i, h⟩) else 0) = 0
      rw [dif_neg (Nat.not_lt.mpr hi)]
  · rintro ⟨hz2, h1, h0⟩
    rw [TsrcSqSubgroup, AddMonoidHom.mem_range]
    let jfun : Fin r → G := fun j => z.1 (Fin.castLE hrs j)
    have hjmem : ∀ j : Fin r, jfun j ∈ AddSubgroup.zmultiples x0 := by
      intro j
      apply h1 (Fin.castLE hrs j)
      rw [Fin.val_castLE]
      exact j.2
    let cv : Fin r → ZMod p := zmodCoeff p x0 hpx jfun hjmem
    refine ⟨cv, ?_⟩
    apply Prod.ext
    · funext i
      change (if h : (i : ℕ) < r then zmodToG1 p x0 hpx (cv ⟨i, h⟩) else 0) = z.1 i
      by_cases hi : (i : ℕ) < r
      · let j : Fin r := ⟨i, hi⟩
        have hcast : Fin.castLE hrs j = i := Fin.ext (by rw [Fin.val_castLE])
        rw [dif_pos hi]
        change zmodToG1 p x0 hpx (cv j) = z.1 i
        rw [zmodCoeff_spec]
        change z.1 (Fin.castLE hrs j) = z.1 i
        rw [hcast]
      · rw [dif_neg hi]
        change (0 : G) = z.1 i
        rw [h0 i (Nat.le_of_not_lt hi)]
    · rw [hz2]
      rfl

end TsrcSupport

section TsrcSquare

variable {G : Type*} [AddCommGroup G]

/-- The `j`-th `e`-basis vector of `T_{s,r,c}`. -/
def TsrcE (p s r : ℕ) (j : Fin r) : Tsrc G p s r :=
  (0, ((Pi.single j (1 : ZMod p) : Fin r → ZMod p), 0))

/-- The `j`-th `f`-basis vector of `T_{s,r,c}`. -/
def TsrcF (p s r : ℕ) (j : Fin r) : Tsrc G p s r :=
  (0, (0, (Pi.single j (1 : ZMod p) : Fin r → ZMod p)))

lemma Tsrc_coupledMul_E_F (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hrs : r ≤ s) (j : Fin r) :
    coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
        (TsrcE (G := G) p s r j) (TsrcF (G := G) p s r j) =
      TsrcSupportHom p hp s r r hrs x0 hpx
        (Pi.single j (1 : ZMod p) : Fin r → ZMod p) := by
  apply Prod.ext
  · funext i
    change zmodToG1 p x0 hpx
        (TsrcCoeff p s r c (TsrcE (G := G) p s r j).2 (TsrcF (G := G) p s r j).2 i) =
      (if h : (i : ℕ) < r then
        zmodToG1 p x0 hpx ((Pi.single j (1 : ZMod p) : Fin r → ZMod p) ⟨i, h⟩) else 0)
    by_cases hi : (i : ℕ) < r
    · rw [dif_pos hi]
      unfold TsrcCoeff
      rw [dif_pos hi]
      have h1 : (TsrcE (G := G) p s r j).2 =
          ((Pi.single j (1 : ZMod p) : Fin r → ZMod p), 0) := rfl
      have h2 : (TsrcF (G := G) p s r j).2 =
          (0, (Pi.single j (1 : ZMod p) : Fin r → ZMod p)) := rfl
      rw [h1, h2]
      by_cases hc : (i : ℕ) < c
      · rw [if_pos hc]
        change zmodToG1 p x0 hpx
            ((Pi.single j (1 : ZMod p) : Fin r → ZMod p) ⟨i, hi⟩ *
             (Pi.single j (1 : ZMod p) : Fin r → ZMod p) ⟨i, hi⟩) =
          zmodToG1 p x0 hpx ((Pi.single j (1 : ZMod p) : Fin r → ZMod p) ⟨i, hi⟩)
        by_cases hkj : (⟨i, hi⟩ : Fin r) = j
        · rw [hkj]
          simp only [Pi.single_apply, if_pos rfl, if_true, one_mul]
        · simp only [Pi.single_apply, if_neg hkj, zero_mul]
      · rw [if_neg hc]
        change zmodToG1 p x0 hpx
            ((Pi.single j (1 : ZMod p) : Fin r → ZMod p) ⟨i, hi⟩ *
               (Pi.single j (1 : ZMod p) : Fin r → ZMod p) ⟨i, hi⟩ +
               (0 : ZMod p) * 0) =
          zmodToG1 p x0 hpx ((Pi.single j (1 : ZMod p) : Fin r → ZMod p) ⟨i, hi⟩)
        by_cases hkj : (⟨i, hi⟩ : Fin r) = j
        · rw [hkj]
          simp only [Pi.single_apply, if_pos rfl, if_true, one_mul, zero_mul, add_zero]
        · simp only [Pi.single_apply, if_neg hkj, zero_mul, add_zero]
    · rw [dif_neg hi]
      change zmodToG1 p x0 hpx
          (TsrcCoeff p s r c (TsrcE (G := G) p s r j).2 (TsrcF (G := G) p s r j).2 i) = 0
      unfold TsrcCoeff
      rw [dif_neg hi, map_zero]
  · rfl

lemma Tsrc_single_mem_prod (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hrs : r ≤ s) (j : Fin r) :
    TsrcSupportHom p hp s r r hrs x0 hpx
        (Pi.single j (1 : ZMod p) : Fin r → ZMod p) ∈
      @prodAddSubgroup (Tsrc G p s r) (TsrcRing p hp s r c x0 hpx) := by
  rw [← Tsrc_coupledMul_E_F p hp s r c x0 hpx hrs j]
  letI : NonUnitalRing (Tsrc G p s r) := TsrcRing p hp s r c x0 hpx
  have h := mul_mem_prodAddSubgroup (TsrcE (G := G) p s r j) (TsrcF (G := G) p s r j)
  change coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
    (TsrcE (G := G) p s r j) (TsrcF (G := G) p s r j) ∈
    @prodAddSubgroup (Tsrc G p s r) (TsrcRing p hp s r c x0 hpx)
  exact h

lemma Tsrc_prod_le_sq (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hrs : r ≤ s) :
    @prodAddSubgroup (Tsrc G p s r) (TsrcRing p hp s r c x0 hpx) ≤
      TsrcSqSubgroup p hp s r x0 hpx hrs := by
  intro z hz
  letI : NonUnitalRing (Tsrc G p s r) := TsrcRing p hp s r c x0 hpx
  refine AddSubgroup.closure_induction
    (k := Set.range (fun p : Tsrc G p s r × Tsrc G p s r => p.1 * p.2))
    (p := fun y _ => y ∈ TsrcSqSubgroup p hp s r x0 hpx hrs) ?_ ?_ ?_ ?_ hz
  · intro y hy
    rcases hy with ⟨⟨x, y'⟩, rfl⟩
    change coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx) x y' ∈
      TsrcSqSubgroup p hp s r x0 hpx hrs
    rw [mem_TsrcSqSubgroup_iff]
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi
      change zmodToG1 p x0 hpx (TsrcCoeff p s r c x.2 y'.2 i) ∈ AddSubgroup.zmultiples x0
      exact zmodToG_mem_zmultiples p hp x0 hpx _
    · intro i hi
      change zmodToG1 p x0 hpx (TsrcCoeff p s r c x.2 y'.2 i) = 0
      rw [TsrcCoeff, dif_neg (Nat.not_lt.mpr hi), map_zero]
  · rw [mem_TsrcSqSubgroup_iff]
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi
      change (0 : G) ∈ AddSubgroup.zmultiples x0
      exact (AddSubgroup.zmultiples x0).zero_mem
    · intro i hi
      rfl
  · intro y y' hy hy' ihy ihy'
    rw [mem_TsrcSqSubgroup_iff] at ihy ihy' ⊢
    refine ⟨?_, ?_, ?_⟩
    · change y.2 + y'.2 = 0
      rw [ihy.1, ihy'.1, add_zero]
    · intro i hi
      change y.1 i + y'.1 i ∈ AddSubgroup.zmultiples x0
      exact (AddSubgroup.zmultiples x0).add_mem (ihy.2.1 i hi) (ihy'.2.1 i hi)
    · intro i hi
      change y.1 i + y'.1 i = 0
      rw [ihy.2.2 i hi, ihy'.2.2 i hi, add_zero]
  · intro y hy ihy
    rw [mem_TsrcSqSubgroup_iff] at ihy ⊢
    refine ⟨?_, ?_, ?_⟩
    · change -y.2 = 0
      rw [ihy.1, neg_zero]
    · intro i hi
      change -y.1 i ∈ AddSubgroup.zmultiples x0
      exact (AddSubgroup.zmultiples x0).neg_mem (ihy.2.1 i hi)
    · intro i hi
      change -y.1 i = 0
      rw [ihy.2.2 i hi, neg_zero]

lemma Tsrc_sq_le_prod (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hrs : r ≤ s) :
    TsrcSqSubgroup p hp s r x0 hpx hrs ≤
      @prodAddSubgroup (Tsrc G p s r) (TsrcRing p hp s r c x0 hpx) := by
  intro z hz
  rw [TsrcSqSubgroup, AddMonoidHom.mem_range] at hz
  obtain ⟨cv, rfl⟩ := hz
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [fun_eq_sum_nsmul_single p cv]
  rw [map_sum]
  apply sum_mem
  intro i _
  rw [map_nsmul]
  exact nsmul_mem (Tsrc_single_mem_prod p hp s r c x0 hpx hrs i) (cv i).val

lemma Tsrc_prodAddSubgroup_eq_sq (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hrs : r ≤ s) :
    @prodAddSubgroup (Tsrc G p s r) (TsrcRing p hp s r c x0 hpx) =
      TsrcSqSubgroup p hp s r x0 hpx hrs :=
  le_antisymm (Tsrc_prod_le_sq p hp s r c x0 hpx hrs)
    (Tsrc_sq_le_prod p hp s r c x0 hpx hrs)

lemma TsrcSupportHom_injective (p : ℕ) (hp : Nat.Prime p) (s r n : ℕ) (hn : n ≤ s)
    (x0 : G) (hpx : p • x0 = 0) (hx0 : x0 ≠ 0) :
    Function.Injective (TsrcSupportHom p hp s r n hn x0 hpx) := by
  intro cv dw hcd
  funext j
  have hfun := congrArg (fun z : Tsrc G p s r => z.1) hcd
  have happ := congrFun hfun (Fin.castLE hn j)
  change (if h : ((Fin.castLE hn j : Fin s) : ℕ) < n then
      zmodToG1 p x0 hpx (cv ⟨Fin.castLE hn j, h⟩) else 0) =
    (if h : ((Fin.castLE hn j : Fin s) : ℕ) < n then
      zmodToG1 p x0 hpx (dw ⟨Fin.castLE hn j, h⟩) else 0) at happ
  have hlt : ((Fin.castLE hn j : Fin s) : ℕ) < n := by
    rw [Fin.val_castLE]
    exact j.2
  rw [dif_pos hlt, dif_pos hlt] at happ
  have hinj := zmodToG1_injective p hp x0 hpx hx0 happ
  have hidx : (⟨Fin.castLE hn j, hlt⟩ : Fin n) = j := by
    apply Fin.ext
    rw [Fin.val_castLE]
  rw [hidx] at hinj
  exact hinj

noncomputable def TsrcSqEquiv (p : ℕ) (hp : Nat.Prime p) (s r : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hx0 : x0 ≠ 0) (hrs : r ≤ s) :
    TsrcSqSubgroup p hp s r x0 hpx hrs ≃+ (Fin r → ZMod p) := by
  have hinj : Function.Injective (TsrcSupportHom p hp s r r hrs x0 hpx) :=
    TsrcSupportHom_injective p hp s r r hrs x0 hpx hx0
  refine (AddEquiv.ofBijective (TsrcSupportHom p hp s r r hrs x0 hpx).rangeRestrict ⟨?_, ?_⟩).symm
  · intro cv dw h
    exact hinj (congrArg Subtype.val h)
  · intro z
    have hz : z.1 ∈ (TsrcSupportHom p hp s r r hrs x0 hpx).range := z.2
    rw [AddMonoidHom.mem_range] at hz
    obtain ⟨cv, hcv⟩ := hz
    exact ⟨cv, Subtype.ext hcv⟩

/-- Transport an additive isomorphism between subgroups along an equality of
subgroups. -/
def addEquivOfSubgroupEq {T : Type*} [AddCommGroup T] {S S' : AddSubgroup T} (h : S = S') :
    S ≃+ S' where
  toFun x := ⟨x.1, by rw [← h]; exact x.2⟩
  invFun x := ⟨x.1, by rw [h]; exact x.2⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl
  map_add' x y := Subtype.ext rfl

noncomputable def TsrcProdEquiv (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hx0 : x0 ≠ 0) (hrs : r ≤ s) :
    @prodAddSubgroup (Tsrc G p s r) (TsrcRing p hp s r c x0 hpx) ≃+ (Fin r → ZMod p) :=
  (addEquivOfSubgroupEq (Tsrc_prodAddSubgroup_eq_sq p hp s r c x0 hpx hrs)).trans
    (TsrcSqEquiv p hp s r x0 hpx hx0 hrs)

end TsrcSquare

/-! ## The first Ulm subgroup of `T_{s,r,c}` -/

section TsrcUlm

variable {G : Type*} [AddCommGroup G]

lemma zmod_fun_nsmul_self (p r : ℕ) (f : Fin r → ZMod p) : p • f = 0 := by
  funext i
  rw [fun_nsmul_apply]
  exact zmod_nsmul_self p (f i)

lemma ulmSubgroup_zmod_fun_bot (p : ℕ) (hp : Nat.Prime p) (r : ℕ) :
    ulmSubgroup (Fin r → ZMod p) = ⊥ :=
  ulmSubgroup_eq_bot_of_nsmul_eq_zero (le_of_lt hp.one_lt) (zmod_fun_nsmul_self p r)

lemma ulmSubgroup_zmod_pair_bot (p : ℕ) (hp : Nat.Prime p) (r : ℕ) :
    ulmSubgroup ((Fin r → ZMod p) × (Fin r → ZMod p)) = ⊥ := by
  apply ulmSubgroup_eq_bot_of_nsmul_eq_zero (le_of_lt hp.one_lt)
  rintro ⟨v1, v2⟩
  calc
    p • (v1, v2) = (p • v1, p • v2) := prod_nsmul_mk p v1 v2
    _ = (0, 0) := by rw [zmod_fun_nsmul_self p r v1, zmod_fun_nsmul_self p r v2]
    _ = 0 := rfl

lemma Tsrc_ulmSubgroup_mem (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hK : ulmSubgroup G = AddSubgroup.zmultiples x0)
    (z : Tsrc G p s r) :
    z ∈ ulmSubgroup (Tsrc G p s r) ↔ z.1 ∈ KFun s G x0 ∧ z.2 = 0 :=
  ulmSubgroup_coupled_mem (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
    (ulmSubgroup_fun_eq s x0 hK) (ulmSubgroup_zmod_pair_bot p hp r) z

noncomputable def TsrcKEquiv (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hx0 : x0 ≠ 0)
    (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    ulmSubgroup (Tsrc G p s r) ≃+ (Fin s → ZMod p) :=
  ulmSubgroup_coupledEquiv (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
    (ulmSubgroup_fun_eq s x0 hK) (ulmSubgroup_zmod_pair_bot p hp r)
    (KFunEquiv s p hp x0 hpx hx0)

end TsrcUlm

/-! ## The commutator subgroup and commutator ideal of `T_{s,r,c}` -/

section TsrcCommutator

variable {G : Type*} [AddCommGroup G]

/-- Candidate commutator subgroup of `T_{s,r,c}`: coefficients supported on the
first `c` coordinates. -/
noncomputable def TsrcCommSubgroup (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hcs : c ≤ s) : AddSubgroup (Tsrc G p s r) :=
  (TsrcSupportHom p hp s r c hcs x0 hpx).range

lemma Tsrc_commutator_le (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hcr : c ≤ r) (hrs : r ≤ s) :
    @commutatorSubgroup (Tsrc G p s r) (TsrcRing p hp s r c x0 hpx) ≤
      TsrcCommSubgroup p hp s r c x0 hpx (le_trans hcr hrs) := by
  intro z hz
  letI : NonUnitalRing (Tsrc G p s r) := TsrcRing p hp s r c x0 hpx
  have hcs : c ≤ s := le_trans hcr hrs
  refine AddSubgroup.closure_induction
    (k := Set.range (fun p : Tsrc G p s r × Tsrc G p s r => p.1 * p.2 - p.2 * p.1))
    (p := fun y _ => y ∈ TsrcCommSubgroup p hp s r c x0 hpx hcs) ?_ ?_ ?_ ?_ hz
  · rintro y ⟨⟨x, y'⟩, rfl⟩
    rw [TsrcCommSubgroup, AddMonoidHom.mem_range]
    let cv : Fin c → ZMod p := fun j =>
      TsrcCoeff p s r c x.2 y'.2 (Fin.castLE hcs j) -
        TsrcCoeff p s r c y'.2 x.2 (Fin.castLE hcs j)
    refine ⟨cv, ?_⟩
    apply Prod.ext
    · funext i
      change (if h : (i : ℕ) < c then zmodToG1 p x0 hpx (cv ⟨i, h⟩) else 0) =
        ((coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx) x y').1 -
         (coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx) y' x).1) i
      rw [Pi.sub_apply]
      change (if h : (i : ℕ) < c then zmodToG1 p x0 hpx (cv ⟨i, h⟩) else 0) =
        zmodToG1 p x0 hpx (TsrcCoeff p s r c x.2 y'.2 i) -
          zmodToG1 p x0 hpx (TsrcCoeff p s r c y'.2 x.2 i)
      by_cases hi : (i : ℕ) < c
      · let j : Fin c := ⟨i, hi⟩
        have hcast : Fin.castLE hcs j = i := Fin.ext (by rw [Fin.val_castLE])
        rw [dif_pos hi]
        change zmodToG1 p x0 hpx (cv j) =
          zmodToG1 p x0 hpx (TsrcCoeff p s r c x.2 y'.2 i) -
            zmodToG1 p x0 hpx (TsrcCoeff p s r c y'.2 x.2 i)
        rw [show cv j = TsrcCoeff p s r c x.2 y'.2 (Fin.castLE hcs j) -
            TsrcCoeff p s r c y'.2 x.2 (Fin.castLE hcs j) from rfl]
        rw [hcast, map_sub]
      · rw [dif_neg hi]
        by_cases hir : (i : ℕ) < r
        · have hcoeff : TsrcCoeff p s r c x.2 y'.2 i =
              TsrcCoeff p s r c y'.2 x.2 i := by
            unfold TsrcCoeff
            rw [dif_pos hir, dif_pos hir]
            rw [if_neg hi, if_neg hi]
            change x.2.1 ⟨i, hir⟩ * y'.2.2 ⟨i, hir⟩ +
                x.2.2 ⟨i, hir⟩ * y'.2.1 ⟨i, hir⟩ =
              y'.2.1 ⟨i, hir⟩ * x.2.2 ⟨i, hir⟩ +
                y'.2.2 ⟨i, hir⟩ * x.2.1 ⟨i, hir⟩
            ring
          rw [← map_sub, hcoeff, sub_self, map_zero]
        · have hcoeff : TsrcCoeff p s r c x.2 y'.2 i = 0 := by
            unfold TsrcCoeff
            rw [dif_neg hir]
          have hcoeff2 : TsrcCoeff p s r c y'.2 x.2 i = 0 := by
            unfold TsrcCoeff
            rw [dif_neg hir]
          rw [hcoeff, hcoeff2, map_zero]
          exact (sub_self (0 : G)).symm
    · change (0 : (Fin r → ZMod p) × (Fin r → ZMod p)) = 0 - 0
      exact (sub_self (0 : (Fin r → ZMod p) × (Fin r → ZMod p))).symm
  · rw [TsrcCommSubgroup, AddMonoidHom.mem_range]
    exact ⟨0, map_zero _⟩
  · intro y y' hy hy' ihy ihy'
    rw [TsrcCommSubgroup, AddMonoidHom.mem_range] at ihy ihy' ⊢
    obtain ⟨a, ha⟩ := ihy
    obtain ⟨b, hb⟩ := ihy'
    refine ⟨a + b, ?_⟩
    rw [map_add, ha, hb]
  · intro y hy ihy
    rw [TsrcCommSubgroup, AddMonoidHom.mem_range] at ihy ⊢
    obtain ⟨a, ha⟩ := ihy
    refine ⟨-a, ?_⟩
    rw [map_neg, ha]

end TsrcCommutator

section TsrcCommutator2

variable {G : Type*} [AddCommGroup G]

lemma Tsrc_coupledMul_F_E_zero (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (j : Fin r) (hj : (j : ℕ) < c) :
    coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
      (TsrcF (G := G) p s r j) (TsrcE (G := G) p s r j) = 0 := by
  apply Prod.ext
  · funext i
    change zmodToG1 p x0 hpx
      (TsrcCoeff p s r c (TsrcF (G := G) p s r j).2 (TsrcE (G := G) p s r j).2 i) = 0
    have h1 : (TsrcF (G := G) p s r j).2 =
        (0, (Pi.single j (1 : ZMod p) : Fin r → ZMod p)) := rfl
    have h2 : (TsrcE (G := G) p s r j).2 =
        ((Pi.single j (1 : ZMod p) : Fin r → ZMod p), 0) := rfl
    rw [h1, h2]
    by_cases hi : (i : ℕ) < r
    · unfold TsrcCoeff
      rw [dif_pos hi]
      by_cases hc : (i : ℕ) < c
      · rw [if_pos hc]
        change zmodToG1 p x0 hpx ((0 : ZMod p) * 0) = 0
        rw [mul_zero, map_zero]
      · rw [if_neg hc]
        have hkj : (⟨i, hi⟩ : Fin r) ≠ j := by
          intro h
          have hv := congrArg Fin.val h
          change (i : ℕ) = (j : ℕ) at hv
          exact hc (hv ▸ hj)
        change zmodToG1 p x0 hpx
            ((0 : ZMod p) * 0 +
              (Pi.single j (1 : ZMod p) : Fin r → ZMod p) ⟨i, hi⟩ *
                (Pi.single j (1 : ZMod p) : Fin r → ZMod p) ⟨i, hi⟩) = 0
        simp only [Pi.single_apply, if_neg hkj, zero_mul, add_zero, map_zero]
    · unfold TsrcCoeff
      rw [dif_neg hi, map_zero]
  · rfl

lemma Tsrc_single_mem_comm (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hcr : c ≤ r) (hrs : r ≤ s) (j : Fin c) :
    TsrcSupportHom p hp s r c (le_trans hcr hrs) x0 hpx
        (Pi.single j (1 : ZMod p) : Fin c → ZMod p) ∈
      @commutatorSubgroup (Tsrc G p s r) (TsrcRing p hp s r c x0 hpx) := by
  let j' : Fin r := Fin.castLE hcr j
  have hj' : (j' : ℕ) < c := by
    rw [show (j' : ℕ) = (j : ℕ) from Fin.val_castLE hcr j]
    exact j.2
  have hEF : TsrcSupportHom p hp s r c (le_trans hcr hrs) x0 hpx
      (Pi.single j (1 : ZMod p) : Fin c → ZMod p) =
      TsrcSupportHom p hp s r r hrs x0 hpx
        (Pi.single j' (1 : ZMod p) : Fin r → ZMod p) := by
    apply Prod.ext
    · funext i
      change (if h : (i : ℕ) < c then
          zmodToG1 p x0 hpx ((Pi.single j (1 : ZMod p) : Fin c → ZMod p) ⟨i, h⟩) else 0) =
        (if h : (i : ℕ) < r then
          zmodToG1 p x0 hpx ((Pi.single j' (1 : ZMod p) : Fin r → ZMod p) ⟨i, h⟩) else 0)
      by_cases hc : (i : ℕ) < c
      · have hr : (i : ℕ) < r := lt_of_lt_of_le hc hcr
        rw [dif_pos hc, dif_pos hr]
        by_cases hci : (⟨i, hc⟩ : Fin c) = j
        · have hri : (⟨i, hr⟩ : Fin r) = j' := by
            apply Fin.ext
            have hv := congrArg Fin.val hci
            change (i : ℕ) = (j : ℕ) at hv
            rw [hv]
            exact (Fin.val_castLE hcr j).symm
          simp only [Pi.single_apply, if_pos hci, if_pos hri]
        · have hri : (⟨i, hr⟩ : Fin r) ≠ j' := by
            intro h
            apply hci
            apply Fin.ext
            have hv := congrArg Fin.val h
            change (i : ℕ) = (j' : ℕ) at hv
            rw [show (j' : ℕ) = (j : ℕ) from Fin.val_castLE hcr j] at hv
            exact hv
          simp only [Pi.single_apply, if_neg hci, if_neg hri]
      · by_cases hr : (i : ℕ) < r
        · rw [dif_neg hc, dif_pos hr]
          have hri : (⟨i, hr⟩ : Fin r) ≠ j' := by
            intro h
            have hv := congrArg Fin.val h
            change (i : ℕ) = (j' : ℕ) at hv
            rw [show (j' : ℕ) = (j : ℕ) from Fin.val_castLE hcr j] at hv
            exact hc (hv ▸ j.2)
          simp only [Pi.single_apply, if_neg hri, map_zero]
        · rw [dif_neg hc, dif_neg hr]
    · rfl
  rw [hEF, ← Tsrc_coupledMul_E_F p hp s r c x0 hpx hrs j']
  letI : NonUnitalRing (Tsrc G p s r) := TsrcRing p hp s r c x0 hpx
  have hFE : coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
      (TsrcF (G := G) p s r j') (TsrcE (G := G) p s r j') = 0 :=
    Tsrc_coupledMul_F_E_zero p hp s r c x0 hpx j' hj'
  have hcomm := commutator_sub_mem (R := Tsrc G p s r)
    (TsrcE (G := G) p s r j') (TsrcF (G := G) p s r j')
  have heq : TsrcE (G := G) p s r j' * TsrcF (G := G) p s r j' -
      TsrcF (G := G) p s r j' * TsrcE (G := G) p s r j' =
      coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
        (TsrcE (G := G) p s r j') (TsrcF (G := G) p s r j') := by
    change coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
        (TsrcE (G := G) p s r j') (TsrcF (G := G) p s r j') -
      coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
        (TsrcF (G := G) p s r j') (TsrcE (G := G) p s r j') =
      coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
        (TsrcE (G := G) p s r j') (TsrcF (G := G) p s r j')
    rw [hFE, sub_zero]
  exact heq ▸ hcomm

lemma Tsrc_comm_le_commutator (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hcr : c ≤ r) (hrs : r ≤ s) :
    TsrcCommSubgroup p hp s r c x0 hpx (le_trans hcr hrs) ≤
      @commutatorSubgroup (Tsrc G p s r) (TsrcRing p hp s r c x0 hpx) := by
  intro z hz
  rw [TsrcCommSubgroup, AddMonoidHom.mem_range] at hz
  obtain ⟨cv, rfl⟩ := hz
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [fun_eq_sum_nsmul_single p cv]
  rw [map_sum]
  apply sum_mem
  intro j _
  rw [map_nsmul]
  exact nsmul_mem (Tsrc_single_mem_comm p hp s r c x0 hpx hcr hrs j) (cv j).val


section TsrcTorsion

variable {G : Type*} [AddCommGroup G]

lemma Tsrc_commutatorSubgroup_le_ulm (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hcr : c ≤ r) (hrs : r ≤ s)
    (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    @commutatorSubgroup (Tsrc G p s r) (TsrcRing p hp s r c x0 hpx) ≤
      ulmSubgroup (Tsrc G p s r) := by
  intro z hz
  have hz' : z ∈ TsrcCommSubgroup p hp s r c x0 hpx (le_trans hcr hrs) :=
    Tsrc_commutator_le p hp s r c x0 hpx hcr hrs hz
  change z ∈ (TsrcSupportHom p hp s r c (le_trans hcr hrs) x0 hpx).range at hz'
  rw [AddMonoidHom.mem_range] at hz'
  obtain ⟨cv, rfl⟩ := hz'
  change (TsrcSupportHom p hp s r c (le_trans hcr hrs) x0 hpx cv) ∈
    @ulmSubgroup (Tsrc G p s r) Prod.instAddCommGroup
  rw [Tsrc_ulmSubgroup_mem p hp s r c x0 hpx hK]
  constructor
  · intro i
    change (if h : (i : ℕ) < c then zmodToG1 p x0 hpx (cv ⟨i, h⟩) else 0) ∈
      AddSubgroup.zmultiples x0
    by_cases h : (i : ℕ) < c
    · rw [dif_pos h]
      exact zmodToG_mem_zmultiples p hp x0 hpx _
    · rw [dif_neg h]
      exact (AddSubgroup.zmultiples x0).zero_mem
  · rfl

lemma Tsrc_isTorsionRing (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (htorG : PPrimary p G) :
    @IsTorsionRing (Tsrc G p s r) (TsrcRing p hp s r c x0 hpx) := by
  have hA : ∀ a : Fin s → G, ∃ m : ℕ, 1 ≤ m ∧ m • a = 0 := by
    intro a
    have hbound : ∀ t : Finset (Fin s), ∃ E : ℕ, ∀ i ∈ t, p ^ E • a i = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
          exact ⟨0, by intro i hi; exact absurd hi (Finset.notMem_empty i)⟩
      | insert i t hi ih =>
          obtain ⟨E, hE⟩ := ih
          obtain ⟨e, he⟩ := htorG (a i)
          refine ⟨E + e, ?_⟩
          intro j hj
          rw [Finset.mem_insert] at hj
          rcases hj with rfl | hj
          · calc
              p ^ (E + e) • a j = (p ^ E * p ^ e) • a j := by rw [pow_add]
              _ = p ^ E • (p ^ e • a j) := mul_nsmul' (a j) (p ^ E) (p ^ e)
              _ = 0 := by rw [he, smul_zero]
          · calc
              p ^ (E + e) • a j = (p ^ e * p ^ E) • a j := by
                rw [pow_add, mul_comm]
              _ = p ^ e • (p ^ E • a j) := mul_nsmul' (a j) (p ^ e) (p ^ E)
              _ = 0 := by rw [hE j hj, smul_zero]
    obtain ⟨E, hE⟩ := hbound Finset.univ
    refine ⟨p ^ E, ?_, ?_⟩
    · exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero E hp.ne_zero)
    · funext i
      rw [fun_nsmul_apply]
      exact hE i (Finset.mem_univ i)
  have hV : ∀ v : (Fin r → ZMod p) × (Fin r → ZMod p), ∃ m : ℕ, 1 ≤ m ∧ m • v = 0 := by
    rintro ⟨v1, v2⟩
    refine ⟨p, le_of_lt hp.one_lt, ?_⟩
    calc
      p • (v1, v2) = (p • v1, p • v2) := prod_nsmul_mk p v1 v2
      _ = (0, 0) := by rw [zmod_fun_nsmul_self p r v1, zmod_fun_nsmul_self p r v2]
      _ = 0 := rfl
  exact coupled_isTorsionRing (KFun s G x0) (TsrcBeta p hp s r c x0 hpx) hA hV

lemma Tsrc_balanced (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (htorG : PPrimary p G)
    (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    @BalancedTensorIdentity (Tsrc G p s r) (TsrcRing p hp s r c x0 hpx) := by
  letI : NonUnitalRing (Tsrc G p s r) := TsrcRing p hp s r c x0 hpx
  have hR : IsTorsionRing (Tsrc G p s r) := Tsrc_isTorsionRing p hp s r c x0 hpx htorG
  refine balanced_of_products_mem_ulm_tsrc hR ?_
  intro a b
  change coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx) a b ∈
    ulmSubgroup (Tsrc G p s r)
  exact coupledMul_mem_ulm (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
    (ulmSubgroup_fun_eq s x0 hK) (ulmSubgroup_zmod_pair_bot p hp r) a b

lemma Tsrc_commutatorIdeal_eq (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hcr : c ≤ r) (hrs : r ≤ s)
    (htorG : PPrimary p G) (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    ∀ x : Tsrc G p s r,
      x ∈ @commutatorIdeal (Tsrc G p s r) (TsrcRing p hp s r c x0 hpx) ↔
        x ∈ TsrcCommSubgroup p hp s r c x0 hpx (le_trans hcr hrs) := by
  intro x
  letI : NonUnitalRing (Tsrc G p s r) := TsrcRing p hp s r c x0 hpx
  have hR : IsTorsionRing (Tsrc G p s r) := Tsrc_isTorsionRing p hp s r c x0 hpx htorG
  have hle : commutatorSubgroup (Tsrc G p s r) ≤ ulmSubgroup (Tsrc G p s r) :=
    Tsrc_commutatorSubgroup_le_ulm p hp s r c x0 hpx hcr hrs hK
  refine (commutatorIdeal_eq_commutatorSubgroup_of_le_ulm hR hle x).trans ?_
  constructor
  · intro h
    exact Tsrc_commutator_le p hp s r c x0 hpx hcr hrs h
  · intro h
    exact Tsrc_comm_le_commutator p hp s r c x0 hpx hcr hrs h

noncomputable def TsrcCommEquiv (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hx0 : x0 ≠ 0) (hcr : c ≤ r) (hrs : r ≤ s) :
    TsrcCommSubgroup p hp s r c x0 hpx (le_trans hcr hrs) ≃+ (Fin c → ZMod p) := by
  have hinj : Function.Injective
      (TsrcSupportHom p hp s r c (le_trans hcr hrs) x0 hpx) :=
    TsrcSupportHom_injective p hp s r c (le_trans hcr hrs) x0 hpx hx0
  refine (AddEquiv.ofBijective
    (TsrcSupportHom p hp s r c (le_trans hcr hrs) x0 hpx).rangeRestrict ⟨?_, ?_⟩).symm
  · intro cv dw h
    exact hinj (congrArg Subtype.val h)
  · intro z
    have hz : z.1 ∈ (TsrcSupportHom p hp s r c (le_trans hcr hrs) x0 hpx).range := z.2
    rw [AddMonoidHom.mem_range] at hz
    obtain ⟨cv, hcv⟩ := hz
    exact ⟨cv, Subtype.ext hcv⟩

noncomputable def TsrcIdealEquiv (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hx0 : x0 ≠ 0) (hcr : c ≤ r) (hrs : r ≤ s)
    (htorG : PPrimary p G) (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    @commutatorSubmodule (Tsrc G p s r) (TsrcRing p hp s r c x0 hpx) ≃+
      (Fin c → ZMod p) := by
  letI : NonUnitalRing (Tsrc G p s r) := TsrcRing p hp s r c x0 hpx
  let e1 : commutatorSubmodule (Tsrc G p s r) ≃+
      TsrcCommSubgroup p hp s r c x0 hpx (le_trans hcr hrs) :=
    { toFun := fun x => ⟨x.1, by
        have hx : x.1 ∈ commutatorIdeal (Tsrc G p s r) := x.2
        exact (Tsrc_commutatorIdeal_eq p hp s r c x0 hpx hcr hrs htorG hK x.1).mp hx⟩
      invFun := fun x => ⟨x.1, by
        have hx : x.1 ∈ TsrcCommSubgroup p hp s r c x0 hpx (le_trans hcr hrs) := x.2
        exact (Tsrc_commutatorIdeal_eq p hp s r c x0 hpx hcr hrs htorG hK x.1).mpr hx⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl
      map_add' := fun x y => Subtype.ext rfl }
  exact e1.trans (TsrcCommEquiv p hp s r c x0 hpx hx0 hcr hrs)

end TsrcTorsion


section TsrcMain

variable {G : Type*} [AddCommGroup G]

lemma Tsrc_noncommutative (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hx0 : x0 ≠ 0) (hcr : c ≤ r) (hrs : r ≤ s) (hc : 1 ≤ c) :
    letI : NonUnitalRing (Tsrc G p s r) := TsrcRing p hp s r c x0 hpx
    ∃ a b : Tsrc G p s r, a * b ≠ b * a := by
  letI : NonUnitalRing (Tsrc G p s r) := TsrcRing p hp s r c x0 hpx
  have hpos : 0 < c := Nat.lt_of_lt_of_le Nat.zero_lt_one hc
  let j0 : Fin c := ⟨0, hpos⟩
  let j' : Fin r := Fin.castLE hcr j0
  have hj' : (j' : ℕ) < c := by
    rw [show (j' : ℕ) = (j0 : ℕ) from Fin.val_castLE hcr j0]
    exact j0.2
  refine ⟨TsrcE (G := G) p s r j', TsrcF (G := G) p s r j', ?_⟩
  intro heq
  have hFE0 : coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
      (TsrcF (G := G) p s r j') (TsrcE (G := G) p s r j') = 0 :=
    Tsrc_coupledMul_F_E_zero p hp s r c x0 hpx j' hj'
  have hEF0 : coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
      (TsrcE (G := G) p s r j') (TsrcF (G := G) p s r j') = 0 := by
    change coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
        (TsrcE (G := G) p s r j') (TsrcF (G := G) p s r j') =
      coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
        (TsrcF (G := G) p s r j') (TsrcE (G := G) p s r j') at heq
    rw [heq, hFE0]
  rw [Tsrc_coupledMul_E_F p hp s r c x0 hpx hrs j'] at hEF0
  have hfun := congrArg (fun z : Tsrc G p s r => z.1) hEF0
  have hcoord := congrFun hfun (Fin.castLE hrs j')
  have hlt : ((Fin.castLE hrs j' : Fin s) : ℕ) < r := by
    rw [Fin.val_castLE]
    exact j'.2
  change (if h : ((Fin.castLE hrs j' : Fin s) : ℕ) < r then
      zmodToG1 p x0 hpx ((Pi.single j' (1 : ZMod p) : Fin r → ZMod p)
        ⟨Fin.castLE hrs j', h⟩) else 0) =
    (0 : Tsrc G p s r).1 (Fin.castLE hrs j') at hcoord
  rw [dif_pos hlt] at hcoord
  have hidx : (⟨Fin.castLE hrs j', hlt⟩ : Fin r) = j' :=
    Fin.ext (by rw [Fin.val_castLE])
  rw [hidx, Pi.single_apply, if_pos rfl, zmodToG1_one] at hcoord
  exact hx0 hcoord

theorem thm_Tsrc_ranks (p : ℕ) (hp : Nat.Prime p) (G : Type*) [AddCommGroup G] (s r c : ℕ)
    (x0 : G) (hpx : p • x0 = 0) (hx0 : x0 ≠ 0) (htorG : PPrimary p G)
    (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) (hcr : c ≤ r) (hrs : r ≤ s) :
    letI : NonUnitalRing (Tsrc G p s r) := TsrcRing p hp s r c x0 hpx
    BalancedTensorIdentity (Tsrc G p s r) ∧
    IsTorsionRing (Tsrc G p s r) ∧
    Nonempty (ulmSubgroup (Tsrc G p s r) ≃+ (Fin s → ZMod p)) ∧
    Nonempty (prodAddSubgroup (Tsrc G p s r) ≃+ (Fin r → ZMod p)) ∧
    Nonempty (commutatorSubmodule (Tsrc G p s r) ≃+ (Fin c → ZMod p)) ∧
    (∀ x y z : Tsrc G p s r, (x * y) * z = 0) ∧
    (∀ e : Tsrc G p s r, e * e = e → e = 0) ∧
    (1 ≤ c → ∃ x y : Tsrc G p s r, x * y ≠ y * x) := by
  letI : NonUnitalRing (Tsrc G p s r) := TsrcRing p hp s r c x0 hpx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Tsrc_balanced p hp s r c x0 hpx htorG hK
  · exact Tsrc_isTorsionRing p hp s r c x0 hpx htorG
  · exact ⟨TsrcKEquiv p hp s r c x0 hpx hx0 hK⟩
  · exact ⟨TsrcProdEquiv p hp s r c x0 hpx hx0 hrs⟩
  · exact ⟨TsrcIdealEquiv p hp s r c x0 hpx hx0 hcr hrs htorG hK⟩
  · intro x y z
    change coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx)
      (coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx) x y) z = 0
    apply Prod.ext
    · change ((TsrcBeta p hp s r c x0 hpx
          (coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx) x y).2 z.2 :
            KFun s G x0) : Fin s → G) = 0
      rw [coupledMul_snd, map_zero]
      rfl
    · rfl
  · intro e he
    change coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx) e e = e at he
    have h2 : e.2 = 0 := by
      have h := congrArg Prod.snd he
      change (coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx) e e).2 = e.2 at h
      rw [coupledMul_snd] at h
      exact h.symm
    have hzero : coupledMul (KFun s G x0) (TsrcBeta p hp s r c x0 hpx) e e = 0 := by
      apply Prod.ext
      · change ((TsrcBeta p hp s r c x0 hpx e.2 e.2 : KFun s G x0) : Fin s → G) = 0
        rw [h2, map_zero]
        rfl
      · rfl
    exact he.symm.trans hzero
  · intro hc
    exact Tsrc_noncommutative p hp s r c x0 hpx hx0 hcr hrs hc

end TsrcMain


/-! ## The coupled ring `U_p` -/

section UpDefs

variable {G : Type*} [AddCommGroup G]

/-- The additive group underlying `U_p`: `G^2 × (Z/p)^2`. -/
abbrev Up (G : Type*) [AddCommGroup G] (p : ℕ) : Type _ :=
  (Fin 2 → G) × (Fin 2 → ZMod p)

/-- Coefficient function of the bilinear map defining `U_p`. -/
def UpCoeff (p : ℕ) (v w : Fin 2 → ZMod p) (i : Fin 2) : ZMod p :=
  if (i : ℕ) = 0 then v 0 * w 1 else v 1 * w 0

lemma UpCoeff_add_left (p : ℕ) (v₁ v₂ w : Fin 2 → ZMod p) (i : Fin 2) :
    UpCoeff p (v₁ + v₂) w i = UpCoeff p v₁ w i + UpCoeff p v₂ w i := by
  unfold UpCoeff
  by_cases h : (i : ℕ) = 0
  · rw [if_pos h, if_pos h, if_pos h]
    simp only [Pi.add_apply]
    ring
  · rw [if_neg h, if_neg h, if_neg h]
    simp only [Pi.add_apply]
    ring

lemma UpCoeff_add_right (p : ℕ) (v w₁ w₂ : Fin 2 → ZMod p) (i : Fin 2) :
    UpCoeff p v (w₁ + w₂) i = UpCoeff p v w₁ i + UpCoeff p v w₂ i := by
  unfold UpCoeff
  by_cases h : (i : ℕ) = 0
  · rw [if_pos h, if_pos h, if_pos h]
    simp only [Pi.add_apply]
    ring
  · rw [if_neg h, if_neg h, if_neg h]
    simp only [Pi.add_apply]
    ring

lemma UpCoeff_zero_left (p : ℕ) (w : Fin 2 → ZMod p) (i : Fin 2) :
    UpCoeff p 0 w i = 0 := by
  unfold UpCoeff
  by_cases h : (i : ℕ) = 0
  · rw [if_pos h]
    simp only [Pi.zero_apply, zero_mul]
  · rw [if_neg h]
    simp only [Pi.zero_apply, zero_mul]

lemma UpCoeff_zero_right (p : ℕ) (v : Fin 2 → ZMod p) (i : Fin 2) :
    UpCoeff p v 0 i = 0 := by
  unfold UpCoeff
  by_cases h : (i : ℕ) = 0
  · rw [if_pos h]
    simp only [Pi.zero_apply, mul_zero]
  · rw [if_neg h]
    simp only [Pi.zero_apply, mul_zero]

/-- The bilinear map defining `U_p`, valued in `K(G)^2`. -/
noncomputable def UpBetaFun (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (v w : Fin 2 → ZMod p) : KFun 2 G x0 :=
  ⟨fun i => zmodToG1 p x0 hpx (UpCoeff p v w i),
   fun i => zmodToG_mem_zmultiples p hp x0 hpx _⟩

/-- The biadditive map `(Z/p)^2 × (Z/p)^2 →+ K(G)^2` defining `U_p`. -/
noncomputable def UpBeta (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    (Fin 2 → ZMod p) →+ ((Fin 2 → ZMod p) →+ KFun 2 G x0) where
  toFun v :=
    { toFun := fun w => UpBetaFun p hp x0 hpx v w
      map_zero' := by
        apply Subtype.ext
        funext i
        change zmodToG1 p x0 hpx (UpCoeff p v 0 i) = 0
        rw [UpCoeff_zero_right, map_zero]
      map_add' := by
        intro w₁ w₂
        apply Subtype.ext
        funext i
        change zmodToG1 p x0 hpx (UpCoeff p v (w₁ + w₂) i) =
          zmodToG1 p x0 hpx (UpCoeff p v w₁ i) +
            zmodToG1 p x0 hpx (UpCoeff p v w₂ i)
        rw [UpCoeff_add_right, map_add] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro w
    apply Subtype.ext
    funext i
    change zmodToG1 p x0 hpx (UpCoeff p 0 w i) = 0
    rw [UpCoeff_zero_left, map_zero]
  map_add' := by
    intro v₁ v₂
    apply AddMonoidHom.ext
    intro w
    apply Subtype.ext
    funext i
    change zmodToG1 p x0 hpx (UpCoeff p (v₁ + v₂) w i) =
      zmodToG1 p x0 hpx (UpCoeff p v₁ w i) +
        zmodToG1 p x0 hpx (UpCoeff p v₂ w i)
    rw [UpCoeff_add_left, map_add]

/-- The nonunital ring structure on `U_p`. -/
noncomputable def UpRing (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    NonUnitalRing (Up G p) :=
  coupledRing (KFun 2 G x0) (UpBeta p hp x0 hpx)

end UpDefs


section UpBasics

variable {G : Type*} [AddCommGroup G]

lemma pprimary_fun_torsion {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} (hp : Nat.Prime p) (htorG : PPrimary p G) (a : I → G) :
    ∃ m : ℕ, 1 ≤ m ∧ m • a = 0 := by
  have hbound : ∀ t : Finset I, ∃ E : ℕ, ∀ i ∈ t, p ^ E • a i = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        exact ⟨0, by intro i hi; exact absurd hi (Finset.notMem_empty i)⟩
    | insert i t hi ih =>
        obtain ⟨E, hE⟩ := ih
        obtain ⟨e, he⟩ := htorG (a i)
        refine ⟨E + e, ?_⟩
        intro j hj
        rw [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · calc
            p ^ (E + e) • a j = (p ^ E * p ^ e) • a j := by rw [pow_add]
            _ = p ^ E • (p ^ e • a j) := mul_nsmul' (a j) (p ^ E) (p ^ e)
            _ = 0 := by rw [he, smul_zero]
        · calc
            p ^ (E + e) • a j = (p ^ e * p ^ E) • a j := by
              rw [pow_add, mul_comm]
            _ = p ^ e • (p ^ E • a j) := mul_nsmul' (a j) (p ^ e) (p ^ E)
            _ = 0 := by rw [hE j hj, smul_zero]
  obtain ⟨E, hE⟩ := hbound Finset.univ
  refine ⟨p ^ E, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero E hp.ne_zero)
  · funext i
    rw [fun_nsmul_apply]
    exact hE i (Finset.mem_univ i)

lemma Up_isTorsionRing (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (htorG : PPrimary p G) :
    @IsTorsionRing (Up G p) (UpRing p hp x0 hpx) := by
  have hA : ∀ a : Fin 2 → G, ∃ m : ℕ, 1 ≤ m ∧ m • a = 0 :=
    fun a => pprimary_fun_torsion hp htorG a
  have hV : ∀ v : Fin 2 → ZMod p, ∃ m : ℕ, 1 ≤ m ∧ m • v = 0 := by
    intro v
    exact ⟨p, le_of_lt hp.one_lt, zmod_fun_nsmul_self p 2 v⟩
  exact coupled_isTorsionRing (KFun 2 G x0) (UpBeta p hp x0 hpx) hA hV

lemma Up_ulmSubgroup_mem (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) (z : Up G p) :
    z ∈ ulmSubgroup (Up G p) ↔ z.1 ∈ KFun 2 G x0 ∧ z.2 = 0 :=
  ulmSubgroup_coupled_mem (KFun 2 G x0) (UpBeta p hp x0 hpx)
    (ulmSubgroup_fun_eq 2 x0 hK) (ulmSubgroup_zmod_fun_bot p hp 2) z

noncomputable def UpKEquiv (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (hx0 : x0 ≠ 0) (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    ulmSubgroup (Up G p) ≃+ (Fin 2 → ZMod p) :=
  ulmSubgroup_coupledEquiv (KFun 2 G x0) (UpBeta p hp x0 hpx)
    (ulmSubgroup_fun_eq 2 x0 hK) (ulmSubgroup_zmod_fun_bot p hp 2)
    (KFunEquiv 2 p hp x0 hpx hx0)

lemma Up_balanced (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (htorG : PPrimary p G) (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    @BalancedTensorIdentity (Up G p) (UpRing p hp x0 hpx) := by
  letI : NonUnitalRing (Up G p) := UpRing p hp x0 hpx
  have hR : IsTorsionRing (Up G p) := Up_isTorsionRing p hp x0 hpx htorG
  refine balanced_of_products_mem_ulm_tsrc hR ?_
  intro a b
  change coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) a b ∈ ulmSubgroup (Up G p)
  exact coupledMul_mem_ulm (KFun 2 G x0) (UpBeta p hp x0 hpx)
    (ulmSubgroup_fun_eq 2 x0 hK) (ulmSubgroup_zmod_fun_bot p hp 2) a b

end UpBasics


section UpSquare

variable {G : Type*} [AddCommGroup G]

/-- The map `(Z/p)^2 →+ U_p` sending coefficients to multiples of `x0` in the
first factor. -/
noncomputable def UpSupportHom (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    (Fin 2 → ZMod p) →+ Up G p where
  toFun cv := ((fun i => zmodToG1 p x0 hpx (cv i)), 0)
  map_zero' := by
    apply Prod.ext
    · funext i
      change zmodToG1 p x0 hpx ((0 : Fin 2 → ZMod p) i) = (0 : Fin 2 → G) i
      rw [Pi.zero_apply, map_zero]
      rfl
    · change (0 : Fin 2 → ZMod p) = 0
      rfl
  map_add' := by
    intro cv dw
    apply Prod.ext
    · funext i
      change zmodToG1 p x0 hpx ((cv + dw) i) =
        zmodToG1 p x0 hpx (cv i) + zmodToG1 p x0 hpx (dw i)
      rw [Pi.add_apply, map_add]
    · change (0 : Fin 2 → ZMod p) = 0 + 0
      rw [add_zero]

noncomputable def UpSqSubgroup (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    AddSubgroup (Up G p) :=
  (UpSupportHom p hp x0 hpx).range

lemma mem_UpSqSubgroup_iff (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (z : Up G p) :
    z ∈ UpSqSubgroup p hp x0 hpx ↔
      z.2 = 0 ∧ ∀ i : Fin 2, z.1 i ∈ AddSubgroup.zmultiples x0 := by
  constructor
  · intro hz
    rw [UpSqSubgroup, AddMonoidHom.mem_range] at hz
    obtain ⟨cv, rfl⟩ := hz
    refine ⟨rfl, ?_⟩
    intro i
    change zmodToG1 p x0 hpx (cv i) ∈ AddSubgroup.zmultiples x0
    exact zmodToG_mem_zmultiples p hp x0 hpx _
  · rintro ⟨hz2, h1⟩
    rw [UpSqSubgroup, AddMonoidHom.mem_range]
    let cv : Fin 2 → ZMod p := zmodCoeff p x0 hpx z.1 h1
    refine ⟨cv, ?_⟩
    apply Prod.ext
    · funext i
      change zmodToG1 p x0 hpx (cv i) = z.1 i
      rw [zmodCoeff_spec]
    · change (0 : Fin 2 → ZMod p) = z.2
      rw [hz2]

/-- The two basis vectors of the `V`-part of `U_p`. -/
def UpE (G : Type*) [AddCommGroup G] (p : ℕ) : Up G p :=
  (0, (Pi.single (0 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p))

def UpF (G : Type*) [AddCommGroup G] (p : ℕ) : Up G p :=
  (0, (Pi.single (1 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p))

lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  norm_num at hv

lemma fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := fun h => fin2_one_ne_zero h.symm

lemma UpE_snd_zero (G : Type*) [AddCommGroup G] (p : ℕ) : (UpE G p).2 0 = 1 := by
  unfold UpE
  change (Pi.single (0 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) 0 = 1
  rw [Pi.single_apply, if_pos rfl]

lemma UpE_snd_one (G : Type*) [AddCommGroup G] (p : ℕ) : (UpE G p).2 1 = 0 := by
  unfold UpE
  change (Pi.single (0 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) 1 = 0
  rw [Pi.single_apply, if_neg fin2_one_ne_zero]

lemma UpF_snd_zero (G : Type*) [AddCommGroup G] (p : ℕ) : (UpF G p).2 0 = 0 := by
  unfold UpF
  change (Pi.single (1 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) 0 = 0
  rw [Pi.single_apply, if_neg fin2_zero_ne_one]

lemma UpF_snd_one (G : Type*) [AddCommGroup G] (p : ℕ) : (UpF G p).2 1 = 1 := by
  unfold UpF
  change (Pi.single (1 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) 1 = 1
  rw [Pi.single_apply, if_pos rfl]

lemma Up_coupledMul_E_F (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) (UpE G p) (UpF G p) =
      UpSupportHom p hp x0 hpx
        (Pi.single (0 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) := by
  apply Prod.ext
  · funext i
    change zmodToG1 p x0 hpx (UpCoeff p (UpE G p).2 (UpF G p).2 i) =
      zmodToG1 p x0 hpx
        ((Pi.single (0 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) i)
    fin_cases i
    · change zmodToG1 p x0 hpx (UpCoeff p (UpE G p).2 (UpF G p).2 0) =
        zmodToG1 p x0 hpx
          ((Pi.single (0 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) 0)
      unfold UpCoeff
      have h0val : ((0 : Fin 2) : ℕ) = 0 := by norm_num
      rw [if_pos h0val, Pi.single_apply, if_pos rfl, UpE_snd_zero, UpF_snd_one]
      change zmodToG1 p x0 hpx (1 * 1) = zmodToG1 p x0 hpx 1
      simp only [mul_one]
    · change zmodToG1 p x0 hpx (UpCoeff p (UpE G p).2 (UpF G p).2 1) =
        zmodToG1 p x0 hpx
          ((Pi.single (0 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) 1)
      unfold UpCoeff
      have hcond : ¬ ((1 : Fin 2) : ℕ) = 0 := by
        intro h
        have hv : (1 : ℕ) = 0 := h
        norm_num at hv
      rw [if_neg hcond, Pi.single_apply, if_neg fin2_one_ne_zero,
        UpE_snd_one, UpF_snd_zero]
      rw [zero_mul, map_zero]
  · rfl

lemma Up_coupledMul_F_E (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) (UpF G p) (UpE G p) =
      UpSupportHom p hp x0 hpx
        (Pi.single (1 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) := by
  apply Prod.ext
  · funext i
    change zmodToG1 p x0 hpx (UpCoeff p (UpF G p).2 (UpE G p).2 i) =
      zmodToG1 p x0 hpx
        ((Pi.single (1 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) i)
    fin_cases i
    · change zmodToG1 p x0 hpx (UpCoeff p (UpF G p).2 (UpE G p).2 0) =
        zmodToG1 p x0 hpx
          ((Pi.single (1 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) 0)
      unfold UpCoeff
      have h0val : ((0 : Fin 2) : ℕ) = 0 := by norm_num
      rw [if_pos h0val, Pi.single_apply, if_neg fin2_zero_ne_one,
        UpF_snd_zero, UpE_snd_one]
      rw [zero_mul, map_zero]
    · change zmodToG1 p x0 hpx (UpCoeff p (UpF G p).2 (UpE G p).2 1) =
        zmodToG1 p x0 hpx
          ((Pi.single (1 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) 1)
      unfold UpCoeff
      have hcond : ¬ ((1 : Fin 2) : ℕ) = 0 := by
        intro h
        have hv : (1 : ℕ) = 0 := h
        norm_num at hv
      rw [if_neg hcond, Pi.single_apply, if_pos rfl,
        UpF_snd_one, UpE_snd_zero]
      change zmodToG1 p x0 hpx (1 * 1) = zmodToG1 p x0 hpx 1
      simp only [mul_one]
  · rfl

lemma Up_single_mem_prod (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (j : Fin 2) :
    UpSupportHom p hp x0 hpx (Pi.single j (1 : ZMod p) : Fin 2 → ZMod p) ∈
      @prodAddSubgroup (Up G p) (UpRing p hp x0 hpx) := by
  letI : NonUnitalRing (Up G p) := UpRing p hp x0 hpx
  have hj : j = 0 ∨ j = 1 := by
    fin_cases j
    · left; rfl
    · right; rfl
  rcases hj with hj | hj
  · subst hj
    rw [← Up_coupledMul_E_F p hp x0 hpx]
    have h := mul_mem_prodAddSubgroup (UpE G p) (UpF G p)
    change coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) (UpE G p) (UpF G p) ∈
      @prodAddSubgroup (Up G p) (UpRing p hp x0 hpx)
    exact h
  · subst hj
    rw [← Up_coupledMul_F_E p hp x0 hpx]
    have h := mul_mem_prodAddSubgroup (UpF G p) (UpE G p)
    change coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) (UpF G p) (UpE G p) ∈
      @prodAddSubgroup (Up G p) (UpRing p hp x0 hpx)
    exact h

lemma Up_prod_le_sq (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    @prodAddSubgroup (Up G p) (UpRing p hp x0 hpx) ≤ UpSqSubgroup p hp x0 hpx := by
  intro z hz
  letI : NonUnitalRing (Up G p) := UpRing p hp x0 hpx
  refine AddSubgroup.closure_induction
    (k := Set.range (fun p : Up G p × Up G p => p.1 * p.2))
    (p := fun y _ => y ∈ UpSqSubgroup p hp x0 hpx) ?_ ?_ ?_ ?_ hz
  · intro y hy
    rcases hy with ⟨⟨x, y'⟩, rfl⟩
    change coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) x y' ∈
      UpSqSubgroup p hp x0 hpx
    rw [mem_UpSqSubgroup_iff]
    refine ⟨rfl, ?_⟩
    intro i
    change zmodToG1 p x0 hpx (UpCoeff p x.2 y'.2 i) ∈ AddSubgroup.zmultiples x0
    exact zmodToG_mem_zmultiples p hp x0 hpx _
  · rw [mem_UpSqSubgroup_iff]
    refine ⟨rfl, ?_⟩
    intro i
    change (0 : G) ∈ AddSubgroup.zmultiples x0
    exact (AddSubgroup.zmultiples x0).zero_mem
  · intro y y' hy hy' ihy ihy'
    rw [mem_UpSqSubgroup_iff] at ihy ihy' ⊢
    refine ⟨?_, ?_⟩
    · change y.2 + y'.2 = 0
      rw [ihy.1, ihy'.1, add_zero]
    · intro i
      change y.1 i + y'.1 i ∈ AddSubgroup.zmultiples x0
      exact (AddSubgroup.zmultiples x0).add_mem (ihy.2 i) (ihy'.2 i)
  · intro y hy ihy
    rw [mem_UpSqSubgroup_iff] at ihy ⊢
    refine ⟨?_, ?_⟩
    · change -y.2 = 0
      rw [ihy.1, neg_zero]
    · intro i
      change -y.1 i ∈ AddSubgroup.zmultiples x0
      exact (AddSubgroup.zmultiples x0).neg_mem (ihy.2 i)

lemma Up_sq_le_prod (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    UpSqSubgroup p hp x0 hpx ≤
      @prodAddSubgroup (Up G p) (UpRing p hp x0 hpx) := by
  intro z hz
  rw [UpSqSubgroup, AddMonoidHom.mem_range] at hz
  obtain ⟨cv, rfl⟩ := hz
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [fun_eq_sum_nsmul_single p cv]
  rw [map_sum]
  apply sum_mem
  intro j _
  rw [map_nsmul]
  exact nsmul_mem (Up_single_mem_prod p hp x0 hpx j) (cv j).val

lemma Up_prodAddSubgroup_eq_sq (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    @prodAddSubgroup (Up G p) (UpRing p hp x0 hpx) = UpSqSubgroup p hp x0 hpx :=
  le_antisymm (Up_prod_le_sq p hp x0 hpx) (Up_sq_le_prod p hp x0 hpx)

lemma UpSupportHom_injective (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (hx0 : x0 ≠ 0) : Function.Injective (UpSupportHom p hp x0 hpx) := by
  intro cv dw hcd
  funext j
  have hfun := congrArg (fun z : Up G p => z.1) hcd
  have happ := congrFun hfun j
  change zmodToG1 p x0 hpx (cv j) = zmodToG1 p x0 hpx (dw j) at happ
  exact zmodToG1_injective p hp x0 hpx hx0 happ

noncomputable def UpSqEquiv (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (hx0 : x0 ≠ 0) :
    UpSqSubgroup p hp x0 hpx ≃+ (Fin 2 → ZMod p) := by
  have hinj : Function.Injective (UpSupportHom p hp x0 hpx) :=
    UpSupportHom_injective p hp x0 hpx hx0
  refine (AddEquiv.ofBijective (UpSupportHom p hp x0 hpx).rangeRestrict ⟨?_, ?_⟩).symm
  · intro cv dw h
    exact hinj (congrArg Subtype.val h)
  · intro z
    have hz : z.1 ∈ (UpSupportHom p hp x0 hpx).range := z.2
    rw [AddMonoidHom.mem_range] at hz
    obtain ⟨cv, hcv⟩ := hz
    exact ⟨cv, Subtype.ext hcv⟩

noncomputable def UpProdEquiv (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (hx0 : x0 ≠ 0) :
    @prodAddSubgroup (Up G p) (UpRing p hp x0 hpx) ≃+ (Fin 2 → ZMod p) :=
  (addEquivOfSubgroupEq (Up_prodAddSubgroup_eq_sq p hp x0 hpx)).trans
    (UpSqEquiv p hp x0 hpx hx0)

lemma Up_ulmSubgroup_eq_sq (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    ulmSubgroup (Up G p) = UpSqSubgroup p hp x0 hpx := by
  apply le_antisymm
  · intro z hz
    rw [Up_ulmSubgroup_mem p hp x0 hpx hK] at hz
    rw [mem_UpSqSubgroup_iff]
    exact ⟨hz.2, fun i => hz.1 i⟩
  · intro z hz
    rw [mem_UpSqSubgroup_iff] at hz
    change z ∈ @ulmSubgroup (Up G p) Prod.instAddCommGroup
    rw [Up_ulmSubgroup_mem p hp x0 hpx hK]
    exact ⟨fun i => hz.2 i, hz.1⟩

end UpSquare


section UpCommutator

variable {G : Type*} [AddCommGroup G]

/-- The generator of the commutator subgroup of `U_p`: the pair of functions
`(x0, -x0)` multiplied by `t`. -/
noncomputable def UpCommHom (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    ZMod p →+ Up G p where
  toFun t :=
    ((fun i : Fin 2 => if (i : ℕ) = 0 then zmodToG1 p x0 hpx t
        else - zmodToG1 p x0 hpx t), 0)
  map_zero' := by
    apply Prod.ext
    · funext i
      change (if (i : ℕ) = 0 then zmodToG1 p x0 hpx 0 else - zmodToG1 p x0 hpx 0) = 0
      by_cases h : (i : ℕ) = 0
      · rw [if_pos h, map_zero]
      · rw [if_neg h, map_zero, neg_zero]
    · change (0 : Fin 2 → ZMod p) = 0
      rfl
  map_add' := by
    intro t₁ t₂
    apply Prod.ext
    · funext i
      change (if (i : ℕ) = 0 then zmodToG1 p x0 hpx (t₁ + t₂)
          else - zmodToG1 p x0 hpx (t₁ + t₂)) =
        (if (i : ℕ) = 0 then zmodToG1 p x0 hpx t₁ else - zmodToG1 p x0 hpx t₁) +
          (if (i : ℕ) = 0 then zmodToG1 p x0 hpx t₂ else - zmodToG1 p x0 hpx t₂)
      by_cases h : (i : ℕ) = 0
      · rw [if_pos h, if_pos h, if_pos h, map_add]
      · rw [if_neg h, if_neg h, if_neg h, map_add, neg_add]
    · change (0 : Fin 2 → ZMod p) = 0 + 0
      rw [add_zero]

noncomputable def UpCommSubgroup (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    AddSubgroup (Up G p) :=
  (UpCommHom p hp x0 hpx).range

lemma UpCoeff_antisym_one (p : ℕ) (v w : Fin 2 → ZMod p) :
    UpCoeff p v w 1 - UpCoeff p w v 1 =
      -(UpCoeff p v w 0 - UpCoeff p w v 0) := by
  unfold UpCoeff
  have h0 : ((0 : Fin 2) : ℕ) = 0 := by norm_num
  have h1 : ¬ ((1 : Fin 2) : ℕ) = 0 := by
    intro h
    have hv : (1 : ℕ) = 0 := h
    norm_num at hv
  rw [if_neg h1, if_neg h1, if_pos h0, if_pos h0]
  ring

lemma Up_commutator_le (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    @commutatorSubgroup (Up G p) (UpRing p hp x0 hpx) ≤ UpCommSubgroup p hp x0 hpx := by
  intro z hz
  letI : NonUnitalRing (Up G p) := UpRing p hp x0 hpx
  refine AddSubgroup.closure_induction
    (k := Set.range (fun p : Up G p × Up G p => p.1 * p.2 - p.2 * p.1))
    (p := fun y _ => y ∈ UpCommSubgroup p hp x0 hpx) ?_ ?_ ?_ ?_ hz
  · intro y hy
    rcases hy with ⟨⟨x, y'⟩, rfl⟩
    rw [UpCommSubgroup, AddMonoidHom.mem_range]
    let t : ZMod p := UpCoeff p x.2 y'.2 0 - UpCoeff p y'.2 x.2 0
    refine ⟨t, ?_⟩
    apply Prod.ext
    · funext i
      change (if (i : ℕ) = 0 then zmodToG1 p x0 hpx t
          else - zmodToG1 p x0 hpx t) =
        ((coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) x y').1 -
         (coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) y' x).1) i
      rw [Pi.sub_apply]
      change (if (i : ℕ) = 0 then zmodToG1 p x0 hpx t
          else - zmodToG1 p x0 hpx t) =
        zmodToG1 p x0 hpx (UpCoeff p x.2 y'.2 i) -
          zmodToG1 p x0 hpx (UpCoeff p y'.2 x.2 i)
      fin_cases i
      · change (if ((0 : Fin 2) : ℕ) = 0 then zmodToG1 p x0 hpx t
            else - zmodToG1 p x0 hpx t) =
          zmodToG1 p x0 hpx (UpCoeff p x.2 y'.2 0) -
            zmodToG1 p x0 hpx (UpCoeff p y'.2 x.2 0)
        have h0 : ((0 : Fin 2) : ℕ) = 0 := by norm_num
        rw [if_pos h0, ← map_sub]
      · change (if ((1 : Fin 2) : ℕ) = 0 then zmodToG1 p x0 hpx t
            else - zmodToG1 p x0 hpx t) =
          zmodToG1 p x0 hpx (UpCoeff p x.2 y'.2 1) -
            zmodToG1 p x0 hpx (UpCoeff p y'.2 x.2 1)
        have h1 : ¬ ((1 : Fin 2) : ℕ) = 0 := by
          intro h
          have hv : (1 : ℕ) = 0 := h
          norm_num at hv
        rw [if_neg h1, ← map_sub, UpCoeff_antisym_one p x.2 y'.2]
        unfold t
        rw [map_neg]
    · change (0 : Fin 2 → ZMod p) =
        (coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) x y').2 -
          (coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) y' x).2
      change (0 : Fin 2 → ZMod p) = 0 - 0
      exact (sub_self (0 : Fin 2 → ZMod p)).symm
  · rw [UpCommSubgroup, AddMonoidHom.mem_range]
    exact ⟨0, map_zero _⟩
  · intro y y' hy hy' ihy ihy'
    rw [UpCommSubgroup, AddMonoidHom.mem_range] at ihy ihy' ⊢
    obtain ⟨a, ha⟩ := ihy
    obtain ⟨b, hb⟩ := ihy'
    refine ⟨a + b, ?_⟩
    rw [map_add, ha, hb]
  · intro y hy ihy
    rw [UpCommSubgroup, AddMonoidHom.mem_range] at ihy ⊢
    obtain ⟨a, ha⟩ := ihy
    refine ⟨-a, ?_⟩
    rw [map_neg, ha]

end UpCommutator


section UpCommutator2

variable {G : Type*} [AddCommGroup G]

lemma UpCommHom_one_eq (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    UpCommHom p hp x0 hpx 1 =
      UpSupportHom p hp x0 hpx (Pi.single (0 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) -
        UpSupportHom p hp x0 hpx
          (Pi.single (1 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) := by
  apply Prod.ext
  · funext i
    change (if (i : ℕ) = 0 then zmodToG1 p x0 hpx 1 else - zmodToG1 p x0 hpx 1) =
      ((fun j => zmodToG1 p x0 hpx
          ((Pi.single (0 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) j)) -
        (fun j => zmodToG1 p x0 hpx
          ((Pi.single (1 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) j))) i
    rw [Pi.sub_apply]
    fin_cases i
    · change (if ((0 : Fin 2) : ℕ) = 0 then zmodToG1 p x0 hpx 1
          else - zmodToG1 p x0 hpx 1) =
        zmodToG1 p x0 hpx
            ((Pi.single (0 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) 0) -
          zmodToG1 p x0 hpx
            ((Pi.single (1 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) 0)
      have h0 : ((0 : Fin 2) : ℕ) = 0 := by norm_num
      rw [if_pos h0, Pi.single_apply, if_pos rfl,
        Pi.single_apply, if_neg fin2_zero_ne_one, map_zero, sub_zero]
    · change (if ((1 : Fin 2) : ℕ) = 0 then zmodToG1 p x0 hpx 1
          else - zmodToG1 p x0 hpx 1) =
        zmodToG1 p x0 hpx
            ((Pi.single (0 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) 1) -
          zmodToG1 p x0 hpx
            ((Pi.single (1 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) 1)
      have h1 : ¬ ((1 : Fin 2) : ℕ) = 0 := by
        intro h
        have hv : (1 : ℕ) = 0 := h
        norm_num at hv
      rw [if_neg h1, Pi.single_apply, if_neg fin2_one_ne_zero,
        Pi.single_apply, if_pos rfl, map_zero, zero_sub]
  · change (0 : Fin 2 → ZMod p) = (0 : Fin 2 → ZMod p) - 0
    exact (sub_self (0 : Fin 2 → ZMod p)).symm

lemma UpCommHom_one_mem (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    UpCommHom p hp x0 hpx 1 ∈
      @commutatorSubgroup (Up G p) (UpRing p hp x0 hpx) := by
  letI : NonUnitalRing (Up G p) := UpRing p hp x0 hpx
  have hcomm := commutator_sub_mem (R := Up G p) (UpE G p) (UpF G p)
  have heq : UpCommHom p hp x0 hpx 1 =
      coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) (UpE G p) (UpF G p) -
        coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) (UpF G p) (UpE G p) := by
    rw [UpCommHom_one_eq p hp x0 hpx, Up_coupledMul_E_F p hp x0 hpx,
      Up_coupledMul_F_E p hp x0 hpx]
  change coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) (UpE G p) (UpF G p) -
      coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) (UpF G p) (UpE G p) ∈
    commutatorSubgroup (Up G p) at hcomm
  rw [heq]
  exact hcomm

lemma Up_comm_le_commutator (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0) :
    UpCommSubgroup p hp x0 hpx ≤
      @commutatorSubgroup (Up G p) (UpRing p hp x0 hpx) := by
  intro z hz
  rw [UpCommSubgroup, AddMonoidHom.mem_range] at hz
  obtain ⟨t, rfl⟩ := hz
  letI : NonUnitalRing (Up G p) := UpRing p hp x0 hpx
  have h1 : UpCommHom p hp x0 hpx 1 ∈ commutatorSubgroup (Up G p) :=
    UpCommHom_one_mem p hp x0 hpx
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have ht : t = t.val • (1 : ZMod p) := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have h1eq : UpCommHom p hp x0 hpx t =
      UpCommHom p hp x0 hpx (t.val • (1 : ZMod p)) :=
    congrArg (UpCommHom p hp x0 hpx) ht
  rw [h1eq, map_nsmul]
  exact nsmul_mem h1 t.val

lemma Up_commutatorIdeal_eq (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (htorG : PPrimary p G) (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    ∀ x : Up G p,
      x ∈ @commutatorIdeal (Up G p) (UpRing p hp x0 hpx) ↔
        x ∈ UpCommSubgroup p hp x0 hpx := by
  intro x
  letI : NonUnitalRing (Up G p) := UpRing p hp x0 hpx
  have hR : IsTorsionRing (Up G p) := Up_isTorsionRing p hp x0 hpx htorG
  have hle : commutatorSubgroup (Up G p) ≤ ulmSubgroup (Up G p) := by
    intro z hz
    have hz' : z ∈ UpCommSubgroup p hp x0 hpx := Up_commutator_le p hp x0 hpx hz
    change z ∈ (UpCommHom p hp x0 hpx).range at hz'
    rw [AddMonoidHom.mem_range] at hz'
    obtain ⟨t, rfl⟩ := hz'
    change (UpCommHom p hp x0 hpx t) ∈
      @ulmSubgroup (Up G p) Prod.instAddCommGroup
    rw [Up_ulmSubgroup_mem p hp x0 hpx hK]
    constructor
    · intro i
      change (if (i : ℕ) = 0 then zmodToG1 p x0 hpx t
          else - zmodToG1 p x0 hpx t) ∈ AddSubgroup.zmultiples x0
      by_cases hi : (i : ℕ) = 0
      · rw [if_pos hi]
        exact zmodToG_mem_zmultiples p hp x0 hpx _
      · rw [if_neg hi]
        exact (AddSubgroup.zmultiples x0).neg_mem
          (zmodToG_mem_zmultiples p hp x0 hpx _)
    · rfl
  refine (commutatorIdeal_eq_commutatorSubgroup_of_le_ulm hR hle x).trans ?_
  constructor
  · intro h
    exact Up_commutator_le p hp x0 hpx h
  · intro h
    exact Up_comm_le_commutator p hp x0 hpx h

noncomputable def UpCommEquiv (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (hx0 : x0 ≠ 0) :
    UpCommSubgroup p hp x0 hpx ≃+ ZMod p := by
  have hinj : Function.Injective (UpCommHom p hp x0 hpx) := by
    intro t₁ t₂ h12
    have hfun := congrArg (fun z : Up G p => z.1) h12
    have hcoord := congrFun hfun 0
    change (if ((0 : Fin 2) : ℕ) = 0 then zmodToG1 p x0 hpx t₁
        else - zmodToG1 p x0 hpx t₁) =
      (if ((0 : Fin 2) : ℕ) = 0 then zmodToG1 p x0 hpx t₂
        else - zmodToG1 p x0 hpx t₂) at hcoord
    have h0 : ((0 : Fin 2) : ℕ) = 0 := by norm_num
    rw [if_pos h0, if_pos h0] at hcoord
    exact zmodToG1_injective p hp x0 hpx hx0 hcoord
  refine (AddEquiv.ofBijective (UpCommHom p hp x0 hpx).rangeRestrict ⟨?_, ?_⟩).symm
  · intro a b h
    exact hinj (congrArg Subtype.val h)
  · intro z
    have hz : z.1 ∈ (UpCommHom p hp x0 hpx).range := z.2
    rw [AddMonoidHom.mem_range] at hz
    obtain ⟨t, ht⟩ := hz
    exact ⟨t, Subtype.ext ht⟩

noncomputable def UpIdealEquiv (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (hx0 : x0 ≠ 0) (htorG : PPrimary p G)
    (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    @commutatorSubmodule (Up G p) (UpRing p hp x0 hpx) ≃+ ZMod p := by
  letI : NonUnitalRing (Up G p) := UpRing p hp x0 hpx
  let e1 : commutatorSubmodule (Up G p) ≃+ UpCommSubgroup p hp x0 hpx :=
    { toFun := fun x => ⟨x.1, by
        have hx : x.1 ∈ commutatorIdeal (Up G p) := x.2
        exact (Up_commutatorIdeal_eq p hp x0 hpx htorG hK x.1).mp hx⟩
      invFun := fun x => ⟨x.1, by
        have hx : x.1 ∈ UpCommSubgroup p hp x0 hpx := x.2
        exact (Up_commutatorIdeal_eq p hp x0 hpx htorG hK x.1).mpr hx⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl
      map_add' := fun x y => Subtype.ext rfl }
  exact e1.trans (UpCommEquiv p hp x0 hpx hx0)

end UpCommutator2


section UpMain

variable {G : Type*} [AddCommGroup G]

lemma Up_noncommutative (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (hx0 : x0 ≠ 0) :
    letI : NonUnitalRing (Up G p) := UpRing p hp x0 hpx
    ∃ x y : Up G p, x * y ≠ y * x := by
  letI : NonUnitalRing (Up G p) := UpRing p hp x0 hpx
  refine ⟨UpE G p, UpF G p, ?_⟩
  intro heq
  have hEF : coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) (UpE G p) (UpF G p) =
      coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) (UpF G p) (UpE G p) := heq
  rw [Up_coupledMul_E_F p hp x0 hpx, Up_coupledMul_F_E p hp x0 hpx] at hEF
  have hcoord := congrFun (congrArg (fun z : Up G p => z.1) hEF) 0
  change zmodToG1 p x0 hpx
      ((Pi.single (0 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) 0) =
    zmodToG1 p x0 hpx
      ((Pi.single (1 : Fin 2) (1 : ZMod p) : Fin 2 → ZMod p) 0) at hcoord
  rw [Pi.single_apply, if_pos rfl] at hcoord
  rw [Pi.single_apply, if_neg fin2_zero_ne_one, map_zero] at hcoord
  rw [zmodToG1_one] at hcoord
  exact hx0 hcoord

lemma Up_sq_eq_ulm (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    @prodAddSubgroup (Up G p) (UpRing p hp x0 hpx) = ulmSubgroup (Up G p) := by
  rw [Up_prodAddSubgroup_eq_sq]
  exact (Up_ulmSubgroup_eq_sq p hp x0 hpx hK).symm

theorem prop_Up_coupled (p : ℕ) (hp : Nat.Prime p) (G : Type*) [AddCommGroup G]
    (x0 : G) (hpx : p • x0 = 0) (hx0 : x0 ≠ 0) (htorG : PPrimary p G)
    (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    letI : NonUnitalRing (Up G p) := UpRing p hp x0 hpx
    BalancedTensorIdentity (Up G p) ∧
    IsTorsionRing (Up G p) ∧
    Nonempty (ulmSubgroup (Up G p) ≃+ (Fin 2 → ZMod p)) ∧
    Nonempty (prodAddSubgroup (Up G p) ≃+ (Fin 2 → ZMod p)) ∧
    Nonempty (commutatorSubmodule (Up G p) ≃+ ZMod p) ∧
    (∀ x y z : Up G p, (x * y) * z = 0) ∧
    (∀ e : Up G p, e * e = e → e = 0) ∧
    (∃ x y : Up G p, x * y ≠ y * x) := by
  letI : NonUnitalRing (Up G p) := UpRing p hp x0 hpx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Up_balanced p hp x0 hpx htorG hK
  · exact Up_isTorsionRing p hp x0 hpx htorG
  · exact ⟨UpKEquiv p hp x0 hpx hx0 hK⟩
  · exact ⟨UpProdEquiv p hp x0 hpx hx0⟩
  · exact ⟨UpIdealEquiv p hp x0 hpx hx0 htorG hK⟩
  · intro x y z
    change coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx)
      (coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) x y) z = 0
    apply Prod.ext
    · change ((UpBeta p hp x0 hpx
          (coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) x y).2 z.2 :
            KFun 2 G x0) : Fin 2 → G) = 0
      rw [coupledMul_snd, map_zero]
      rfl
    · rfl
  · intro e he
    change coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) e e = e at he
    have h2 : e.2 = 0 := by
      have h := congrArg Prod.snd he
      change (coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) e e).2 = e.2 at h
      rw [coupledMul_snd] at h
      exact h.symm
    have hzero : coupledMul (KFun 2 G x0) (UpBeta p hp x0 hpx) e e = 0 := by
      apply Prod.ext
      · change ((UpBeta p hp x0 hpx e.2 e.2 : KFun 2 G x0) : Fin 2 → G) = 0
        rw [h2, map_zero]
        rfl
      · rfl
    exact he.symm.trans hzero
  · exact Up_noncommutative p hp x0 hpx hx0

end UpMain


section ConcreteGpk

/-! ## Instantiation at `G_{p,1}` from `BalancedTensorGpk` -/

lemma GpkX_one_smul (p : ℕ) (hp : Nat.Prime p) : p • GpkX p 1 = 0 := by
  have h := (GpkX_exact_order p 1 hp).1
  simpa only [pow_one] using h

lemma GpkX_one_ne_zero (p : ℕ) (hp : Nat.Prime p) : GpkX p 1 ≠ 0 := by
  have h := (GpkX_exact_order p 1 hp).2 1 (by norm_num)
    (by simpa only [pow_one] using hp.one_lt)
  simpa only [one_smul] using h

lemma GpkX_one_ulm (p : ℕ) (hp : Nat.Prime p) :
    ulmSubgroup (Gpk p 1) = AddSubgroup.zmultiples (GpkX p 1) :=
  Gpk_ulm_eq p 1 hp

theorem thm_Tsrc_ranks_Gpk (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ)
    (hcr : c ≤ r) (hrs : r ≤ s) :
    letI : NonUnitalRing (Tsrc (Gpk p 1) p s r) :=
      TsrcRing p hp s r c (GpkX p 1) (GpkX_one_smul p hp)
    BalancedTensorIdentity (Tsrc (Gpk p 1) p s r) ∧
    IsTorsionRing (Tsrc (Gpk p 1) p s r) ∧
    Nonempty (ulmSubgroup (Tsrc (Gpk p 1) p s r) ≃+ (Fin s → ZMod p)) ∧
    Nonempty (prodAddSubgroup (Tsrc (Gpk p 1) p s r) ≃+ (Fin r → ZMod p)) ∧
    Nonempty (commutatorSubmodule (Tsrc (Gpk p 1) p s r) ≃+ (Fin c → ZMod p)) ∧
    (∀ x y z : Tsrc (Gpk p 1) p s r, (x * y) * z = 0) ∧
    (∀ e : Tsrc (Gpk p 1) p s r, e * e = e → e = 0) ∧
    (1 ≤ c → ∃ x y : Tsrc (Gpk p 1) p s r, x * y ≠ y * x) :=
  thm_Tsrc_ranks p hp (Gpk p 1) s r c (GpkX p 1) (GpkX_one_smul p hp)
    (GpkX_one_ne_zero p hp) (Gpk_isPPrimary p 1) (GpkX_one_ulm p hp) hcr hrs

theorem prop_Up_coupled_Gpk (p : ℕ) (hp : Nat.Prime p) :
    letI : NonUnitalRing (Up (Gpk p 1) p) :=
      UpRing p hp (GpkX p 1) (GpkX_one_smul p hp)
    BalancedTensorIdentity (Up (Gpk p 1) p) ∧
    IsTorsionRing (Up (Gpk p 1) p) ∧
    Nonempty (ulmSubgroup (Up (Gpk p 1) p) ≃+ (Fin 2 → ZMod p)) ∧
    Nonempty (prodAddSubgroup (Up (Gpk p 1) p) ≃+ (Fin 2 → ZMod p)) ∧
    Nonempty (commutatorSubmodule (Up (Gpk p 1) p) ≃+ ZMod p) ∧
    (∀ x y z : Up (Gpk p 1) p, (x * y) * z = 0) ∧
    (∀ e : Up (Gpk p 1) p, e * e = e → e = 0) ∧
    (∃ x y : Up (Gpk p 1) p, x * y ≠ y * x) :=
  prop_Up_coupled p hp (Gpk p 1) (GpkX p 1) (GpkX_one_smul p hp)
    (GpkX_one_ne_zero p hp) (Gpk_isPPrimary p 1) (GpkX_one_ulm p hp)

end ConcreteGpk


section ReducedAndPPrimary

variable {G : Type*} [AddCommGroup G]

lemma pprimary_fun_exists_pow {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
    (hp : Nat.Prime p) (htorG : PPrimary p G) (a : I → G) :
    ∃ E : ℕ, p ^ E • a = 0 := by
  have hbound : ∀ t : Finset I, ∃ E : ℕ, ∀ i ∈ t, p ^ E • a i = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        exact ⟨0, by intro i hi; exact absurd hi (Finset.notMem_empty i)⟩
    | insert i t hi ih =>
        obtain ⟨E, hE⟩ := ih
        obtain ⟨e, he⟩ := htorG (a i)
        refine ⟨E + e, ?_⟩
        intro j hj
        rw [Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · calc
            p ^ (E + e) • a j = (p ^ E * p ^ e) • a j := by rw [pow_add]
            _ = p ^ E • (p ^ e • a j) := mul_nsmul' (a j) (p ^ E) (p ^ e)
            _ = 0 := by rw [he, smul_zero]
        · calc
            p ^ (E + e) • a j = (p ^ e * p ^ E) • a j := by
              rw [pow_add, mul_comm]
            _ = p ^ e • (p ^ E • a j) := mul_nsmul' (a j) (p ^ e) (p ^ E)
            _ = 0 := by rw [hE j hj, smul_zero]
  obtain ⟨E, hE⟩ := hbound Finset.univ
  refine ⟨E, ?_⟩
  funext i
  rw [fun_nsmul_apply]
  exact hE i (Finset.mem_univ i)

lemma pprimary_pi {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ}
    (hp : Nat.Prime p) (hG : PPrimary p G) : PPrimary p (I → G) :=
  fun a => pprimary_fun_exists_pow hp hG a

lemma pprimary_prod {A V : Type*} [AddCommGroup A] [AddCommGroup V] {p : ℕ}
    (hA : PPrimary p A) (hV : PPrimary p V) : PPrimary p (A × V) := by
  rintro ⟨a, v⟩
  obtain ⟨eA, hA'⟩ := hA a
  obtain ⟨eV, hV'⟩ := hV v
  refine ⟨eA + eV, ?_⟩
  have h1 : p ^ (eA + eV) • a = 0 := by
    rw [pow_add, mul_comm, mul_nsmul', hA', smul_zero]
  have h2 : p ^ (eA + eV) • v = 0 := by
    rw [pow_add, mul_nsmul', hV', smul_zero]
  calc
    p ^ (eA + eV) • (a, v) = (p ^ (eA + eV) • a, p ^ (eA + eV) • v) :=
      prod_nsmul_mk (p ^ (eA + eV)) a v
    _ = (0, 0) := by rw [h1, h2]
    _ = 0 := rfl

lemma pprimary_zmod_fun (p r : ℕ) : PPrimary p (Fin r → ZMod p) := by
  intro f
  exact ⟨1, by rw [pow_one]; exact zmod_fun_nsmul_self p r f⟩

lemma Tsrc_pprimary (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (htorG : PPrimary p G) :
    PPrimary p (Tsrc G p s r) :=
  pprimary_prod (pprimary_pi (G := G) hp htorG)
    (pprimary_prod (pprimary_zmod_fun p r) (pprimary_zmod_fun p r))

lemma Up_pprimary (p : ℕ) (hp : Nat.Prime p) (x0 : G)
    (hpx : p • x0 = 0) (htorG : PPrimary p G) :
    PPrimary p (Up G p) :=
  pprimary_prod (pprimary_pi (G := G) (I := Fin 2) hp htorG) (pprimary_zmod_fun p 2)

/-- An abelian group is reduced when it has no nonzero divisible subgroup. -/
def IsReducedAbelianGroup (A : Type*) [AddCommGroup A] : Prop :=
  ∀ E : AddSubgroup A,
    (∀ n : ℕ, 1 ≤ n → ∀ x : A, x ∈ E → ∃ y : A, y ∈ E ∧ n • y = x) → E = ⊥

lemma isReduced_of_ulm_eq_zmultiples {p : ℕ} (hp : Nat.Prime p) {x0 : G}
    (hpx : p • x0 = 0) (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    IsReducedAbelianGroup G := by
  intro E hdiv
  ext x
  simp only [AddSubgroup.mem_bot]
  constructor
  · intro hx
    obtain ⟨y, hyE, hy⟩ := hdiv p (le_of_lt hp.one_lt) x hx
    have hyK : y ∈ ulmSubgroup G := by
      intro n hn
      obtain ⟨z, hzE, hz⟩ := hdiv n hn y hyE
      exact ⟨z, hz⟩
    rw [hK] at hyK
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hyK
    rw [← hy]
    calc
      p • y = p • (k • x0) := by rw [hk]
      _ = (p : ℤ) • (k • x0) := by rw [natCast_zsmul]
      _ = k • ((p : ℤ) • x0) := by rw [smul_comm]
      _ = k • (p • x0) := by rw [natCast_zsmul]
      _ = 0 := by rw [hpx, smul_zero]
  · intro hx0
    rw [hx0]
    exact E.zero_mem

lemma isReduced_of_p_killed {V : Type*} [AddCommGroup V] {p : ℕ} (hp : 1 ≤ p)
    (hV : ∀ v : V, p • v = 0) : IsReducedAbelianGroup V := by
  intro E hdiv
  ext x
  simp only [AddSubgroup.mem_bot]
  constructor
  · intro hx
    obtain ⟨y, hyE, hy⟩ := hdiv p hp x hx
    rw [← hy]
    exact hV y
  · intro hx0
    rw [hx0]
    exact E.zero_mem

lemma isReduced_pi {I : Type*} {A : Type*} [AddCommGroup A]
    (hA : IsReducedAbelianGroup A) : IsReducedAbelianGroup (I → A) := by
  intro E hdiv
  ext f
  simp only [AddSubgroup.mem_bot]
  constructor
  · intro hf
    funext i
    let P : AddSubgroup A :=
      { carrier := {g | ∃ e : I → A, e ∈ E ∧ e i = g}
        zero_mem' := ⟨0, E.zero_mem, rfl⟩
        add_mem' := by
          rintro g₁ g₂ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
          exact ⟨e₁ + e₂, E.add_mem he₁ he₂, Pi.add_apply e₁ e₂ i⟩
        neg_mem' := by
          rintro g ⟨e, he, rfl⟩
          exact ⟨-e, E.neg_mem he, Pi.neg_apply e i⟩ }
    have hdivP : ∀ n : ℕ, 1 ≤ n → ∀ g : A, g ∈ P →
        ∃ h : A, h ∈ P ∧ n • h = g := by
      intro n hn g hg
      obtain ⟨e, heE, rfl⟩ := hg
      obtain ⟨e', he'E, he'⟩ := hdiv n hn e heE
      refine ⟨e' i, ⟨e', he'E, rfl⟩, ?_⟩
      rw [← fun_nsmul_apply n e' i, he']
    have hP : P = ⊥ := hA P hdivP
    have hmem : f i ∈ P := ⟨f, hf, rfl⟩
    rw [hP] at hmem
    simpa only [AddSubgroup.mem_bot, Pi.zero_apply] using hmem
  · intro h0
    rw [h0]
    exact E.zero_mem

lemma isReduced_prod {A V : Type*} [AddCommGroup A] [AddCommGroup V]
    (hA : IsReducedAbelianGroup A) {p : ℕ} (hp : 1 ≤ p) (hV : ∀ v : V, p • v = 0) :
    IsReducedAbelianGroup (A × V) := by
  intro E hdiv
  have hsnd : ∀ z : A × V, z ∈ E → z.2 = 0 := by
    intro z hz
    obtain ⟨w, hwE, hw⟩ := hdiv p hp z hz
    have h := congrArg Prod.snd hw
    rw [prod_nsmul_mk] at h
    rw [← h]
    exact hV w.2
  let P : AddSubgroup A :=
    { carrier := {a | ∃ v : V, (a, v) ∈ E}
      zero_mem' := ⟨0, E.zero_mem⟩
      add_mem' := by
        rintro a₁ a₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
        refine ⟨v₁ + v₂, ?_⟩
        have h : (a₁ + a₂, v₁ + v₂) = (a₁, v₁) + (a₂, v₂) := rfl
        rw [h]
        exact E.add_mem hv₁ hv₂
      neg_mem' := by
        rintro a ⟨v, hv⟩
        refine ⟨-v, ?_⟩
        have h : (-a, -v) = -(a, v) := rfl
        rw [h]
        exact E.neg_mem hv }
  have hdivP : ∀ n : ℕ, 1 ≤ n → ∀ a : A, a ∈ P →
      ∃ b : A, b ∈ P ∧ n • b = a := by
    intro n hn a ha
    obtain ⟨v, hvE⟩ := ha
    obtain ⟨w, hwE, hw⟩ := hdiv n hn (a, v) hvE
    refine ⟨w.1, ⟨w.2, hwE⟩, ?_⟩
    have h := congrArg Prod.fst hw
    rw [prod_nsmul_mk] at h
    exact h
  have hP : P = ⊥ := hA P hdivP
  ext z
  simp only [AddSubgroup.mem_bot]
  constructor
  · intro hz
    have hfst : z.1 ∈ P := ⟨z.2, hz⟩
    rw [hP] at hfst
    have hz1 : z.1 = 0 := by simpa only [AddSubgroup.mem_bot] using hfst
    have hz2 : z.2 = 0 := hsnd z hz
    exact Prod.ext hz1 hz2
  · intro h0
    rw [h0]
    exact E.zero_mem

lemma zmod_pair_fun_nsmul_self (p r : ℕ)
    (v : (Fin r → ZMod p) × (Fin r → ZMod p)) : p • v = 0 := by
  rcases v with ⟨v1, v2⟩
  calc
    p • (v1, v2) = (p • v1, p • v2) := prod_nsmul_mk p v1 v2
    _ = (0, 0) := by rw [zmod_fun_nsmul_self p r v1, zmod_fun_nsmul_self p r v2]
    _ = 0 := rfl

lemma Tsrc_reduced (p : ℕ) (hp : Nat.Prime p) (s r c : ℕ) (x0 : G)
    (hpx : p • x0 = 0) (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    IsReducedAbelianGroup (Tsrc G p s r) := by
  have hGred : IsReducedAbelianGroup G :=
    isReduced_of_ulm_eq_zmultiples hp hpx hK
  have hAred : IsReducedAbelianGroup (Fin s → G) := isReduced_pi hGred
  exact isReduced_prod hAred (le_of_lt hp.one_lt) (zmod_pair_fun_nsmul_self p r)

lemma Up_reduced (p : ℕ) (hp : Nat.Prime p) (x0 : G) (hpx : p • x0 = 0)
    (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    IsReducedAbelianGroup (Up G p) := by
  have hGred : IsReducedAbelianGroup G :=
    isReduced_of_ulm_eq_zmultiples hp hpx hK
  have hAred : IsReducedAbelianGroup (Fin 2 → G) := isReduced_pi hGred
  exact isReduced_prod hAred (le_of_lt hp.one_lt) (zmod_fun_nsmul_self p 2)

end ReducedAndPPrimary

end TsrcCommutator2

end Zpd.BalancedTensorRing

namespace Zpd.BalancedTensorRing

/-- Full paper statement of `prop:Up-coupled` (P48 Proposition 4.2): the
coupled ring `U_p` is a reduced `p`-primary torsion solution, noncommutative,
with `U_p² = K(U_p)` of order `p²` (isomorphic to `(Z/p)²`) and commutator
ideal isomorphic to `Z/p`. -/
theorem prop_Up_coupled_full (p : ℕ) (hp : Nat.Prime p) (G : Type*) [AddCommGroup G]
    (x0 : G) (hpx : p • x0 = 0) (hx0 : x0 ≠ 0) (htorG : PPrimary p G)
    (hK : ulmSubgroup G = AddSubgroup.zmultiples x0) :
    letI : NonUnitalRing (Up G p) := UpRing p hp x0 hpx
    BalancedTensorIdentity (Up G p) ∧
    IsTorsionRing (Up G p) ∧
    PPrimary p (Up G p) ∧
    IsReducedAbelianGroup (Up G p) ∧
    prodAddSubgroup (Up G p) = ulmSubgroup (Up G p) ∧
    Nonempty (ulmSubgroup (Up G p) ≃+ (Fin 2 → ZMod p)) ∧
    Nonempty (prodAddSubgroup (Up G p) ≃+ (Fin 2 → ZMod p)) ∧
    Nonempty (commutatorSubmodule (Up G p) ≃+ ZMod p) ∧
    (∀ x y z : Up G p, (x * y) * z = 0) ∧
    (∀ e : Up G p, e * e = e → e = 0) ∧
    (∃ x y : Up G p, x * y ≠ y * x) := by
  letI : NonUnitalRing (Up G p) := UpRing p hp x0 hpx
  obtain ⟨hbal, htor, hKequiv, hPeq, hIequiv, hcube, hidem, hnc⟩ :=
    prop_Up_coupled p hp G x0 hpx hx0 htorG hK
  exact ⟨hbal, htor, Up_pprimary p hp x0 hpx htorG,
    Up_reduced p hp x0 hpx hK, Up_sq_eq_ulm p hp x0 hpx hK,
    hKequiv, hPeq, hIequiv, hcube, hidem, hnc⟩

end Zpd.BalancedTensorRing
