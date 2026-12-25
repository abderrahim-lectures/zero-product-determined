import Research.Zpd.Dim8BlocksMain

/-!
# Evenness and symmetry of cross Peirce corners for the split `M₂(F)`-block strata

Let `σ : BlockQuot F t →ₐ[F] A` be a split section with matrix unit lifts
`P = E₀₀`, `Q = E₁₁`, `U = E₀₁`, `V = E₁₀` (`liftedM2 σ`).  For any two-sided
ideal `I` and any idempotent `f`, the `(e₀, f)`-corner of `I` (`e₀ = P + Q`)
splits as the direct sum of its `P`-left and `Q`-left subcorners, and left
multiplication by `U` (inverse: left multiplication by `V`) identifies the two
subcorners.  Hence the cross corner has twice the dimension of its `P`-part,
and in particular has even dimension.  Symmetrically, the `(f, e₀)`-corner has
twice the dimension of its `P`-right part, using right multiplication by `V`
and `U`.

For the Peirce corners of the Jacobson radical along the lifted block
idempotents `e o = σ (blockComp o)`, this gives that
`dim (e_none J e_{some i})` and `dim (e_{some i} J e_none)` are even.  In
particular a cross corner can never have dimension three (which rules out the
3-dimensional cross-corner configuration in the `t = 1` stratum).

We also record the four-subcorner decomposition of the `(e₀, e₀)`-corner:
its dimension is four times the dimension of the `(P, P)` subcorner.
-/

open scoped TensorProduct
open LinearMap

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u

namespace Zpd
open Dim8BlocksFwd
namespace Dim8BlocksEven

noncomputable section

variable {F : Type u} [Field F]
variable {A : Type u} [Ring A] [Algebra F A]

/-! ## Scalar compatibility helpers -/

lemma mul_smul_eq_smul_mul (a : A) (c : F) (x : A) :
    a * (c • x) = c • (a * x) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  calc a * (algebraMap F A c * x)
      = (a * algebraMap F A c) * x := (mul_assoc a (algebraMap F A c) x).symm
    _ = (algebraMap F A c * a) * x := by rw [(Algebra.commutes c a).symm]
    _ = algebraMap F A c * (a * x) := mul_assoc (algebraMap F A c) a x

lemma smul_mul_eq_mul_smul (c : F) (x a : A) :
    (c • x) * a = c • (x * a) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact mul_assoc (algebraMap F A c) x a

/-! ## General corners of a two-sided ideal -/

/-- The `(a, b)`-corner `{x ∈ I | a * x * b = x}` of an ideal `I`. -/
def cornerSub (I : Ideal A) (a b : A) : Submodule F A where
  carrier := {x : A | x ∈ I ∧ a * x * b = x}
  add_mem' := by
    intro x y hx hy
    refine ⟨I.add_mem hx.1 hy.1, ?_⟩
    rw [mul_add, add_mul, hx.2, hy.2]
  zero_mem' := by
    refine ⟨I.zero_mem, ?_⟩
    rw [mul_zero, zero_mul]
  smul_mem' := by
    intro c x hx
    refine ⟨?_, ?_⟩
    · rw [Algebra.smul_def]
      exact I.smul_mem (algebraMap F A c) hx.1
    · let r : A := algebraMap F A c
      have hcent : a * r = r * a := (Algebra.commutes c a).symm
      calc a * (c • x) * b = a * (r * x) * b := by rw [Algebra.smul_def]
        _ = (a * r) * x * b := by rw [mul_assoc a r x]
        _ = (r * a) * x * b := by rw [hcent]
        _ = r * (a * x * b) := by noncomm_ring
        _ = r * x := by rw [hx.2]
        _ = c • x := by rw [Algebra.smul_def]

@[simp] lemma mem_cornerSub {I : Ideal A} {a b x : A} :
    x ∈ cornerSub (F := F) I a b ↔ x ∈ I ∧ a * x * b = x := Iff.rfl

lemma cornerSub_eq_peirceSub {κ : Type*} (e : κ → A) (I : Ideal A) (p q : κ) :
    cornerSub (F := F) I (e p) (e q) = peirceSub (F := F) e I p q := rfl

/-! ### Left `P`/`Q` corners -/

lemma cornerSub_P_mul {I : Ideal A} {M : Mat2Units A} {f x : A}
    (hx : x ∈ cornerSub (F := F) I M.P f) : M.P * x = x := by
  have h : M.P * x * f = x := hx.2
  calc M.P * x = M.P * (M.P * x * f) := by rw [h]
    _ = (M.P * M.P) * x * f := by noncomm_ring
    _ = M.P * x * f := by rw [M.PP]
    _ = x := h

lemma cornerSub_Q_mul {I : Ideal A} {M : Mat2Units A} {f x : A}
    (hx : x ∈ cornerSub (F := F) I M.Q f) : M.Q * x = x := by
  have h : M.Q * x * f = x := hx.2
  calc M.Q * x = M.Q * (M.Q * x * f) := by rw [h]
    _ = (M.Q * M.Q) * x * f := by noncomm_ring
    _ = M.Q * x * f := by rw [M.QQ]
    _ = x := h

lemma cornerSub_P_mul_of_Q {I : Ideal A} {M : Mat2Units A} {f x : A}
    (hx : x ∈ cornerSub (F := F) I M.Q f) : M.P * x = 0 := by
  have h : M.Q * x * f = x := hx.2
  calc M.P * x = M.P * (M.Q * x * f) := by rw [h]
    _ = (M.P * M.Q) * x * f := by noncomm_ring
    _ = 0 := by rw [M.PQ, zero_mul, zero_mul]

lemma cornerSub_Q_mul_of_P {I : Ideal A} {M : Mat2Units A} {f x : A}
    (hx : x ∈ cornerSub (F := F) I M.P f) : M.Q * x = 0 := by
  have h : M.P * x * f = x := hx.2
  calc M.Q * x = M.Q * (M.P * x * f) := by rw [h]
    _ = (M.Q * M.P) * x * f := by noncomm_ring
    _ = 0 := by rw [M.QP, zero_mul, zero_mul]

/-! ### Right `P`/`Q` corners -/

lemma cornerSub_mul_P {I : Ideal A} {M : Mat2Units A} {f x : A}
    (hx : x ∈ cornerSub (F := F) I f M.P) : x * M.P = x := by
  have h : f * x * M.P = x := hx.2
  calc x * M.P = (f * x * M.P) * M.P := by rw [h]
    _ = f * x * (M.P * M.P) := by noncomm_ring
    _ = x := by rw [M.PP, h]

lemma cornerSub_mul_Q {I : Ideal A} {M : Mat2Units A} {f x : A}
    (hx : x ∈ cornerSub (F := F) I f M.Q) : x * M.Q = x := by
  have h : f * x * M.Q = x := hx.2
  calc x * M.Q = (f * x * M.Q) * M.Q := by rw [h]
    _ = f * x * (M.Q * M.Q) := by noncomm_ring
    _ = x := by rw [M.QQ, h]

lemma cornerSub_mul_Q_of_P {I : Ideal A} {M : Mat2Units A} {f x : A}
    (hx : x ∈ cornerSub (F := F) I f M.P) : x * M.Q = 0 := by
  have h : f * x * M.P = x := hx.2
  calc x * M.Q = (f * x * M.P) * M.Q := by rw [h]
    _ = f * x * (M.P * M.Q) := by noncomm_ring
    _ = 0 := by rw [M.PQ, mul_zero]

lemma cornerSub_mul_P_of_Q {I : Ideal A} {M : Mat2Units A} {f x : A}
    (hx : x ∈ cornerSub (F := F) I f M.Q) : x * M.P = 0 := by
  have h : f * x * M.Q = x := hx.2
  calc x * M.P = (f * x * M.Q) * M.P := by rw [h]
    _ = f * x * (M.Q * M.P) := by noncomm_ring
    _ = 0 := by rw [M.QP, mul_zero]

/-! ## The matrix-unit equivalences between the `P` and `Q` subcorners -/

/-- Left multiplication by `U = E₀₁`, with inverse left multiplication by
`V = E₁₀`, identifies the `Q`-corner with the `P`-corner. -/
noncomputable def cornerLeftEquiv
    (I : Ideal A) [I.IsTwoSided] (M : Mat2Units A) (f : A) :
    cornerSub (F := F) I M.Q f ≃ₗ[F] cornerSub (F := F) I M.P f where
  toFun := fun x =>
    ⟨M.U * (x : A), by
      refine ⟨I.mul_mem_left M.U x.2.1, ?_⟩
      calc M.P * (M.U * (x : A)) * f
          = (M.P * M.U) * (x : A) * f := by noncomm_ring
        _ = M.U * (x : A) * f := by rw [M.PU]
        _ = (M.U * M.Q) * (x : A) * f := by rw [M.UQ]
        _ = M.U * (M.Q * (x : A) * f) := by noncomm_ring
        _ = M.U * (x : A) := by rw [x.2.2]⟩
  invFun := fun y =>
    ⟨M.V * (y : A), by
      refine ⟨I.mul_mem_left M.V y.2.1, ?_⟩
      calc M.Q * (M.V * (y : A)) * f
          = (M.Q * M.V) * (y : A) * f := by noncomm_ring
        _ = M.V * (y : A) * f := by rw [M.QV]
        _ = (M.V * M.P) * (y : A) * f := by rw [M.VP]
        _ = M.V * (M.P * (y : A) * f) := by noncomm_ring
        _ = M.V * (y : A) := by rw [y.2.2]⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    change M.U * ((x : A) + (y : A)) = M.U * (x : A) + M.U * (y : A)
    rw [mul_add]
  map_smul' := by
    intro c x
    apply Subtype.ext
    change M.U * (c • (x : A)) = c • (M.U * (x : A))
    exact mul_smul_eq_smul_mul (F := F) M.U c (x : A)
  left_inv := by
    intro x
    apply Subtype.ext
    change M.V * (M.U * (x : A)) = (x : A)
    rw [← mul_assoc, M.VU]
    exact cornerSub_Q_mul (F := F) x.2
  right_inv := by
    intro y
    apply Subtype.ext
    change M.U * (M.V * (y : A)) = (y : A)
    rw [← mul_assoc, M.UV]
    exact cornerSub_P_mul (F := F) y.2

/-- Right multiplication by `V = E₁₀`, with inverse right multiplication by
`U = E₀₁`, identifies the `Q`-right corner with the `P`-right corner. -/
noncomputable def cornerRightEquiv
    (I : Ideal A) [I.IsTwoSided] (M : Mat2Units A) (f : A) :
    cornerSub (F := F) I f M.Q ≃ₗ[F] cornerSub (F := F) I f M.P where
  toFun := fun x =>
    ⟨(x : A) * M.V, by
      refine ⟨I.mul_mem_right M.V x.2.1, ?_⟩
      calc f * ((x : A) * M.V) * M.P
          = f * (x : A) * (M.V * M.P) := by noncomm_ring
        _ = f * (x : A) * M.V := by rw [M.VP]
        _ = (f * (x : A) * M.Q) * M.V := by
              calc f * (x : A) * M.V = f * (x : A) * (M.Q * M.V) := by rw [M.QV]
                _ = (f * (x : A) * M.Q) * M.V := by noncomm_ring
        _ = (x : A) * M.V := by rw [x.2.2]⟩
  invFun := fun y =>
    ⟨(y : A) * M.U, by
      refine ⟨I.mul_mem_right M.U y.2.1, ?_⟩
      calc f * ((y : A) * M.U) * M.Q
          = f * (y : A) * (M.U * M.Q) := by noncomm_ring
        _ = f * (y : A) * M.U := by rw [M.UQ]
        _ = (f * (y : A) * M.P) * M.U := by
              calc f * (y : A) * M.U = f * (y : A) * (M.P * M.U) := by rw [M.PU]
                _ = (f * (y : A) * M.P) * M.U := by noncomm_ring
        _ = (y : A) * M.U := by rw [y.2.2]⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    change ((x : A) + (y : A)) * M.V = (x : A) * M.V + (y : A) * M.V
    rw [add_mul]
  map_smul' := by
    intro c x
    apply Subtype.ext
    change (c • (x : A)) * M.V = c • ((x : A) * M.V)
    exact smul_mul_eq_mul_smul (F := F) c (x : A) M.V
  left_inv := by
    intro x
    apply Subtype.ext
    change ((x : A) * M.V) * M.U = (x : A)
    rw [mul_assoc, M.VU]
    exact cornerSub_mul_Q (F := F) x.2
  right_inv := by
    intro y
    apply Subtype.ext
    change ((y : A) * M.U) * M.V = (y : A)
    rw [mul_assoc, M.UV]
    exact cornerSub_mul_P (F := F) y.2

/-! ## Dimension of the cross corners relative to the matrix block -/

lemma finrank_corner_e0_eq_two_mul
    [FiniteDimensional F A]
    (I : Ideal A) [I.IsTwoSided] (M : Mat2Units A) (f : A) :
    Module.finrank F (cornerSub (F := F) I M.e0 f) =
      2 * Module.finrank F (cornerSub (F := F) I M.P f) := by
  classical
  let W : Submodule F A := cornerSub (F := F) I M.e0 f
  let Wp : Submodule F A := cornerSub (F := F) I M.P f
  let Wq : Submodule F A := cornerSub (F := F) I M.Q f
  have hP_mem : ∀ {x : A}, x ∈ W → M.P * x ∈ Wp := by
    intro x hx
    have hxe : M.e0 * x * f = x := hx.2
    have hPx : M.P * x = M.P * x * f := by
      calc M.P * x = M.P * (M.e0 * x * f) := by rw [hxe]
        _ = (M.P * M.e0) * x * f := by noncomm_ring
        _ = M.P * x * f := by rw [M.P_mul_e0]
    refine ⟨I.mul_mem_left M.P hx.1, ?_⟩
    calc M.P * (M.P * x) * f = (M.P * M.P) * x * f := by noncomm_ring
      _ = M.P * x * f := by rw [M.PP]
      _ = M.P * x := hPx.symm
  have hQ_mem : ∀ {x : A}, x ∈ W → M.Q * x ∈ Wq := by
    intro x hx
    have hxe : M.e0 * x * f = x := hx.2
    have hQx : M.Q * x = M.Q * x * f := by
      calc M.Q * x = M.Q * (M.e0 * x * f) := by rw [hxe]
        _ = (M.Q * M.e0) * x * f := by noncomm_ring
        _ = M.Q * x * f := by rw [M.Q_mul_e0]
    refine ⟨I.mul_mem_left M.Q hx.1, ?_⟩
    calc M.Q * (M.Q * x) * f = (M.Q * M.Q) * x * f := by noncomm_ring
      _ = M.Q * x * f := by rw [M.QQ]
      _ = M.Q * x := hQx.symm
  have hsplit : ∀ {x : A}, x ∈ W → x = M.P * x + M.Q * x := by
    intro x hx
    have hxe : M.e0 * x * f = x := hx.2
    have hPx : M.P * x = M.P * x * f := by
      calc M.P * x = M.P * (M.e0 * x * f) := by rw [hxe]
        _ = (M.P * M.e0) * x * f := by noncomm_ring
        _ = M.P * x * f := by rw [M.P_mul_e0]
    have hQx : M.Q * x = M.Q * x * f := by
      calc M.Q * x = M.Q * (M.e0 * x * f) := by rw [hxe]
        _ = (M.Q * M.e0) * x * f := by noncomm_ring
        _ = M.Q * x * f := by rw [M.Q_mul_e0]
    calc x = M.e0 * x * f := hxe.symm
      _ = (M.P + M.Q) * x * f := by rw [M.sum_PQ]
      _ = M.P * x * f + M.Q * x * f := by noncomm_ring
      _ = M.P * x + M.Q * x := by rw [← hPx, ← hQx]
  have hsum_mem : ∀ {u v : A}, u ∈ Wp → v ∈ Wq → u + v ∈ W := by
    intro u v hu hv
    have huP : M.P * u * f = u := hu.2
    have hvQ : M.Q * v * f = v := hv.2
    have hPv : M.P * v * f = 0 := by
      calc M.P * v * f = M.P * (M.Q * v * f) * f := by rw [hv.2]
        _ = (M.P * M.Q) * v * (f * f) := by noncomm_ring
        _ = 0 := by rw [M.PQ, zero_mul, zero_mul]
    have hQu : M.Q * u * f = 0 := by
      calc M.Q * u * f = M.Q * (M.P * u * f) * f := by rw [hu.2]
        _ = (M.Q * M.P) * u * (f * f) := by noncomm_ring
        _ = 0 := by rw [M.QP, zero_mul, zero_mul]
    refine ⟨I.add_mem hu.1 hv.1, ?_⟩
    calc M.e0 * (u + v) * f = (M.P + M.Q) * (u + v) * f := by rw [M.sum_PQ]
      _ = M.P * u * f + M.P * v * f + M.Q * u * f + M.Q * v * f := by
            noncomm_ring
      _ = u + 0 + 0 + v := by rw [huP, hPv, hQu, hvQ]
      _ = u + v := by abel
  let eW : W ≃ₗ[F] Wp × Wq :=
    { toFun := fun x =>
        (⟨M.P * (x : A), hP_mem x.2⟩, ⟨M.Q * (x : A), hQ_mem x.2⟩)
      invFun := fun p => ⟨(p.1 : A) + (p.2 : A), hsum_mem p.1.2 p.2.2⟩
      map_add' := by
        intro x y
        apply Prod.ext
        · apply Subtype.ext
          change M.P * ((x : A) + (y : A)) = M.P * (x : A) + M.P * (y : A)
          rw [mul_add]
        · apply Subtype.ext
          change M.Q * ((x : A) + (y : A)) = M.Q * (x : A) + M.Q * (y : A)
          rw [mul_add]
      map_smul' := by
        intro c x
        apply Prod.ext
        · apply Subtype.ext
          change M.P * (c • (x : A)) = c • (M.P * (x : A))
          exact mul_smul_eq_smul_mul (F := F) M.P c (x : A)
        · apply Subtype.ext
          change M.Q * (c • (x : A)) = c • (M.Q * (x : A))
          exact mul_smul_eq_smul_mul (F := F) M.Q c (x : A)
      left_inv := by
        intro x
        apply Subtype.ext
        change M.P * (x : A) + M.Q * (x : A) = (x : A)
        exact (hsplit x.2).symm
      right_inv := by
        intro p
        rcases p with ⟨u, v⟩
        apply Prod.ext
        · apply Subtype.ext
          change M.P * ((u : A) + (v : A)) = (u : A)
          have hu : M.P * (u : A) = (u : A) := cornerSub_P_mul (F := F) u.2
          have hPv : M.P * (v : A) = 0 := cornerSub_P_mul_of_Q (F := F) v.2
          rw [mul_add, hu, hPv, add_zero]
        · apply Subtype.ext
          change M.Q * ((u : A) + (v : A)) = (v : A)
          have hu : M.Q * (u : A) = 0 := cornerSub_Q_mul_of_P (F := F) u.2
          have hv : M.Q * (v : A) = (v : A) := cornerSub_Q_mul (F := F) v.2
          rw [mul_add, hu, hv, zero_add] }
  calc Module.finrank F W
      = Module.finrank F (Wp × Wq) := eW.finrank_eq
    _ = Module.finrank F Wp + Module.finrank F Wq := by rw [Module.finrank_prod]
    _ = Module.finrank F Wp + Module.finrank F Wp := by
          rw [(cornerLeftEquiv (F := F) I M f).finrank_eq]
    _ = 2 * Module.finrank F Wp := by rw [two_mul]

lemma finrank_corner_e0_right_eq_two_mul
    [FiniteDimensional F A]
    (I : Ideal A) [I.IsTwoSided] (M : Mat2Units A) (f : A)
    (hf : f * f = f) :
    Module.finrank F (cornerSub (F := F) I f M.e0) =
      2 * Module.finrank F (cornerSub (F := F) I f M.P) := by
  classical
  let W : Submodule F A := cornerSub (F := F) I f M.e0
  let Wp : Submodule F A := cornerSub (F := F) I f M.P
  let Wq : Submodule F A := cornerSub (F := F) I f M.Q
  have hP_mem : ∀ {x : A}, x ∈ W → f * x * M.P ∈ Wp := by
    intro x hx
    refine ⟨I.mul_mem_right M.P (I.mul_mem_left f hx.1), ?_⟩
    calc f * (f * x * M.P) * M.P
        = (f * f) * x * (M.P * M.P) := by noncomm_ring
      _ = f * x * M.P := by rw [hf, M.PP]
  have hQ_mem : ∀ {x : A}, x ∈ W → f * x * M.Q ∈ Wq := by
    intro x hx
    refine ⟨I.mul_mem_right M.Q (I.mul_mem_left f hx.1), ?_⟩
    calc f * (f * x * M.Q) * M.Q
        = (f * f) * x * (M.Q * M.Q) := by noncomm_ring
      _ = f * x * M.Q := by rw [hf, M.QQ]
  have hsplit : ∀ {x : A}, x ∈ W → x = f * x * M.P + f * x * M.Q := by
    intro x hx
    have hxe : f * x * M.e0 = x := hx.2
    calc x = f * x * M.e0 := hxe.symm
      _ = f * x * (M.P + M.Q) := by rw [M.sum_PQ]
      _ = f * x * M.P + f * x * M.Q := by noncomm_ring
  have hsum_mem : ∀ {u v : A}, u ∈ Wp → v ∈ Wq → u + v ∈ W := by
    intro u v hu hv
    have huQzero : u * M.Q = 0 := cornerSub_mul_Q_of_P (F := F) hu
    have hvPzero : v * M.P = 0 := cornerSub_mul_P_of_Q (F := F) hv
    have huQ : f * u * M.Q = 0 := by
      calc f * u * M.Q = f * (u * M.Q) := by noncomm_ring
        _ = 0 := by rw [huQzero, mul_zero]
    have hvP : f * v * M.P = 0 := by
      calc f * v * M.P = f * (v * M.P) := by noncomm_ring
        _ = 0 := by rw [hvPzero, mul_zero]
    refine ⟨I.add_mem hu.1 hv.1, ?_⟩
    calc f * (u + v) * M.e0
        = f * (u + v) * (M.P + M.Q) := by rw [M.sum_PQ]
      _ = f * u * M.P + f * u * M.Q + f * v * M.P + f * v * M.Q := by
            noncomm_ring
      _ = u + 0 + 0 + v := by rw [hu.2, huQ, hvP, hv.2]
      _ = u + v := by abel
  let eW : W ≃ₗ[F] Wp × Wq :=
    { toFun := fun x =>
        (⟨f * (x : A) * M.P, hP_mem x.2⟩, ⟨f * (x : A) * M.Q, hQ_mem x.2⟩)
      invFun := fun p => ⟨(p.1 : A) + (p.2 : A), hsum_mem p.1.2 p.2.2⟩
      map_add' := by
        intro x y
        apply Prod.ext
        · apply Subtype.ext
          change f * ((x : A) + (y : A)) * M.P =
            f * (x : A) * M.P + f * (y : A) * M.P
          rw [mul_add, add_mul]
        · apply Subtype.ext
          change f * ((x : A) + (y : A)) * M.Q =
            f * (x : A) * M.Q + f * (y : A) * M.Q
          rw [mul_add, add_mul]
      map_smul' := by
        intro c x
        apply Prod.ext
        · apply Subtype.ext
          change f * (c • (x : A)) * M.P = c • (f * (x : A) * M.P)
          calc f * (c • (x : A)) * M.P = (c • (f * (x : A))) * M.P := by
                rw [mul_smul_eq_smul_mul (F := F) f c (x : A)]
            _ = c • (f * (x : A) * M.P) :=
                smul_mul_eq_mul_smul (F := F) c (f * (x : A)) M.P
        · apply Subtype.ext
          change f * (c • (x : A)) * M.Q = c • (f * (x : A) * M.Q)
          calc f * (c • (x : A)) * M.Q = (c • (f * (x : A))) * M.Q := by
                rw [mul_smul_eq_smul_mul (F := F) f c (x : A)]
            _ = c • (f * (x : A) * M.Q) :=
                smul_mul_eq_mul_smul (F := F) c (f * (x : A)) M.Q
      left_inv := by
        intro x
        apply Subtype.ext
        change f * (x : A) * M.P + f * (x : A) * M.Q = (x : A)
        exact (hsplit x.2).symm
      right_inv := by
        intro p
        rcases p with ⟨u, v⟩
        apply Prod.ext
        · apply Subtype.ext
          change f * ((u : A) + (v : A)) * M.P = (u : A)
          have hvP : f * (v : A) * M.P = 0 := by
            calc f * (v : A) * M.P = f * ((v : A) * M.P) := by noncomm_ring
              _ = 0 := by
                    rw [cornerSub_mul_P_of_Q (F := F) v.2, mul_zero]
          rw [mul_add, add_mul, u.2.2, hvP, add_zero]
        · apply Subtype.ext
          change f * ((u : A) + (v : A)) * M.Q = (v : A)
          have huQ : f * (u : A) * M.Q = 0 := by
            calc f * (u : A) * M.Q = f * ((u : A) * M.Q) := by noncomm_ring
              _ = 0 := by
                    rw [cornerSub_mul_Q_of_P (F := F) u.2, mul_zero]
          rw [mul_add, add_mul, huQ, v.2.2, zero_add] }
  calc Module.finrank F W
      = Module.finrank F (Wp × Wq) := eW.finrank_eq
    _ = Module.finrank F Wp + Module.finrank F Wq := by rw [Module.finrank_prod]
    _ = Module.finrank F Wp + Module.finrank F Wp := by
          rw [(cornerRightEquiv (F := F) I M f).finrank_eq]
    _ = 2 * Module.finrank F Wp := by rw [two_mul]

/-- The `(e₀, e₀)` corner has dimension four times the `(P, P)` subcorner. -/
lemma finrank_corner_e0_e0_eq_four_mul
    [FiniteDimensional F A]
    (I : Ideal A) [I.IsTwoSided] (M : Mat2Units A) :
    Module.finrank F (cornerSub (F := F) I M.e0 M.e0) =
      4 * Module.finrank F (cornerSub (F := F) I M.P M.P) := by
  have h1 := finrank_corner_e0_eq_two_mul (F := F) (A := A) I M M.e0
  have h2 := finrank_corner_e0_right_eq_two_mul (F := F) (A := A) I M M.P M.PP
  calc Module.finrank F (cornerSub (F := F) I M.e0 M.e0)
      = 2 * Module.finrank F (cornerSub (F := F) I M.P M.e0) := h1
    _ = 2 * (2 * Module.finrank F (cornerSub (F := F) I M.P M.P)) := by rw [h2]
    _ = 4 * Module.finrank F (cornerSub (F := F) I M.P M.P) := by
          rw [← mul_assoc]
          norm_num

/-! ## Evenness of cross Peirce corners along the lifted block idempotents -/

section BlockInstantiation

variable {t : ℕ}
variable [FiniteDimensional F A]
variable (σ : BlockQuot F t →ₐ[F] A)

/-- The `M₂`-block identity of the lifted block idempotents is the `e₀` of
`liftedM2 σ`. -/
lemma liftedM2_e0_eq_blockComp_none :
    (liftedM2 σ).e0 = σ (blockComp (F := F) t none) := rfl

lemma peirceBlock_idem
    {e : Option (Fin t) → A}
    (he : ∀ o : Option (Fin t), e o = σ (blockComp (F := F) t o))
    (o : Option (Fin t)) : e o * e o = e o := by
  rw [he o, ← map_mul, blockComp_mul, ite_eq_left rfl]

/-- The `none → some i` cross corner has dimension twice the dimension of its
`P`-left part. -/
lemma finrank_peirceSub_none_some_eq_two_mul
    (J : Ideal A) [J.IsTwoSided]
    {e : Option (Fin t) → A}
    (he : ∀ o : Option (Fin t), e o = σ (blockComp (F := F) t o))
    (i : Fin t) :
    Module.finrank F (peirceSub (F := F) e J none (some i)) =
      2 * Module.finrank F
        (cornerSub (F := F) J (liftedM2 σ).P (e (some i))) := by
  have hmain := finrank_corner_e0_eq_two_mul (F := F) (A := A) J (liftedM2 σ)
    (e (some i))
  have hnone : e none = (liftedM2 σ).e0 := by
    rw [he none]
    exact (liftedM2_e0_eq_blockComp_none (F := F) σ).symm
  rw [← hnone, cornerSub_eq_peirceSub e J none (some i)] at hmain
  exact hmain

/-- The `some i → none` cross corner has dimension twice the dimension of its
`P`-right part. -/
lemma finrank_peirceSub_some_none_eq_two_mul
    (J : Ideal A) [J.IsTwoSided]
    {e : Option (Fin t) → A}
    (he : ∀ o : Option (Fin t), e o = σ (blockComp (F := F) t o))
    (i : Fin t) :
    Module.finrank F (peirceSub (F := F) e J (some i) none) =
      2 * Module.finrank F
        (cornerSub (F := F) J (e (some i)) (liftedM2 σ).P) := by
  have hmain := finrank_corner_e0_right_eq_two_mul (F := F) (A := A) J
    (liftedM2 σ) (e (some i)) (peirceBlock_idem (F := F) σ he (some i))
  have hnone : e none = (liftedM2 σ).e0 := by
    rw [he none]
    exact (liftedM2_e0_eq_blockComp_none (F := F) σ).symm
  rw [← hnone, cornerSub_eq_peirceSub e J (some i) none] at hmain
  exact hmain

/-- The `none → some i` cross corner has even dimension. -/
lemma finrank_peirceSub_none_some_even
    (J : Ideal A) [J.IsTwoSided]
    {e : Option (Fin t) → A}
    (he : ∀ o : Option (Fin t), e o = σ (blockComp (F := F) t o))
    (i : Fin t) :
    Even (Module.finrank F (peirceSub (F := F) e J none (some i))) := by
  refine ⟨Module.finrank F
      (cornerSub (F := F) J (liftedM2 σ).P (e (some i))), ?_⟩
  rw [finrank_peirceSub_none_some_eq_two_mul (F := F) (A := A) σ J he i, two_mul]

/-- The `some i → none` cross corner has even dimension. -/
lemma finrank_peirceSub_some_none_even
    (J : Ideal A) [J.IsTwoSided]
    {e : Option (Fin t) → A}
    (he : ∀ o : Option (Fin t), e o = σ (blockComp (F := F) t o))
    (i : Fin t) :
    Even (Module.finrank F (peirceSub (F := F) e J (some i) none)) := by
  refine ⟨Module.finrank F
      (cornerSub (F := F) J (e (some i)) (liftedM2 σ).P), ?_⟩
  rw [finrank_peirceSub_some_none_eq_two_mul (F := F) (A := A) σ J he i, two_mul]

/-- The `(e₀, e₀)` Peirce corner (`none → none`) has dimension four times its
`(P, P)` subcorner. -/
lemma finrank_peirceSub_none_none_eq_four_mul
    (J : Ideal A) [J.IsTwoSided]
    {e : Option (Fin t) → A}
    (he : ∀ o : Option (Fin t), e o = σ (blockComp (F := F) t o)) :
    Module.finrank F (peirceSub (F := F) e J none none) =
      4 * Module.finrank F
        (cornerSub (F := F) J (liftedM2 σ).P (liftedM2 σ).P) := by
  have hmain := finrank_corner_e0_e0_eq_four_mul (F := F) (A := A) J
    (liftedM2 σ)
  have hnone : e none = (liftedM2 σ).e0 := by
    rw [he none]
    exact (liftedM2_e0_eq_blockComp_none (F := F) σ).symm
  rw [← hnone, cornerSub_eq_peirceSub e J none none] at hmain
  exact hmain

end BlockInstantiation

/-! ## Direct wrappers for the canonical lifted block idempotents -/

section DirectBlockComp

variable {t : ℕ}
variable [FiniteDimensional F A]
variable (σ : BlockQuot F t →ₐ[F] A)

/-- The `none → some i` cross corner of the radical, written directly in terms
of `e o = σ (blockComp o)`, has twice the dimension of its `P`-left part. -/
lemma finrank_peirceSub_blockComp_none_some_eq_two_mul
    (J : Ideal A) [J.IsTwoSided] (i : Fin t) :
    Module.finrank F (peirceSub (F := F)
        (fun o : Option (Fin t) => σ (blockComp (F := F) t o)) J none (some i)) =
      2 * Module.finrank F (cornerSub (F := F) J (liftedM2 σ).P
        (σ (blockComp (F := F) t (some i)))) :=
  finrank_peirceSub_none_some_eq_two_mul (F := F) (A := A) σ J
    (e := fun o : Option (Fin t) => σ (blockComp (F := F) t o))
    (fun _ => rfl) i

/-- The `some i → none` cross corner of the radical has twice the dimension of
its `P`-right part. -/
lemma finrank_peirceSub_blockComp_some_none_eq_two_mul
    (J : Ideal A) [J.IsTwoSided] (i : Fin t) :
    Module.finrank F (peirceSub (F := F)
        (fun o : Option (Fin t) => σ (blockComp (F := F) t o)) J (some i) none) =
      2 * Module.finrank F (cornerSub (F := F) J
        (σ (blockComp (F := F) t (some i))) (liftedM2 σ).P) :=
  finrank_peirceSub_some_none_eq_two_mul (F := F) (A := A) σ J
    (e := fun o : Option (Fin t) => σ (blockComp (F := F) t o))
    (fun _ => rfl) i

/-- The `none → some i` cross corner of the radical has even dimension. -/
lemma finrank_peirceSub_blockComp_none_some_even
    (J : Ideal A) [J.IsTwoSided] (i : Fin t) :
    Even (Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin t) => σ (blockComp (F := F) t o))
      J none (some i))) :=
  finrank_peirceSub_none_some_even (F := F) (A := A) σ J
    (e := fun o : Option (Fin t) => σ (blockComp (F := F) t o))
    (fun _ => rfl) i

/-- The `some i → none` cross corner of the radical has even dimension. -/
lemma finrank_peirceSub_blockComp_some_none_even
    (J : Ideal A) [J.IsTwoSided] (i : Fin t) :
    Even (Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin t) => σ (blockComp (F := F) t o))
      J (some i) none)) :=
  finrank_peirceSub_some_none_even (F := F) (A := A) σ J
    (e := fun o : Option (Fin t) => σ (blockComp (F := F) t o))
    (fun _ => rfl) i

/-- The `none → none` corner of the radical has dimension four times its
`(P, P)` subcorner. -/
lemma finrank_peirceSub_blockComp_none_none_eq_four_mul
    (J : Ideal A) [J.IsTwoSided] :
    Module.finrank F (peirceSub (F := F)
        (fun o : Option (Fin t) => σ (blockComp (F := F) t o)) J none none) =
      4 * Module.finrank F
        (cornerSub (F := F) J (liftedM2 σ).P (liftedM2 σ).P) :=
  finrank_peirceSub_none_none_eq_four_mul (F := F) (A := A) σ J
    (e := fun o : Option (Fin t) => σ (blockComp (F := F) t o))
    (fun _ => rfl)

end DirectBlockComp

/-! ## Excluding a three-dimensional cross corner -/

lemma two_mul_ne_three (k : ℕ) : 2 * k ≠ 3 := by
  intro h
  have hk : k < 2 := by
    by_contra hge
    have h2 : 2 ≤ k := Nat.le_of_not_lt hge
    have h4 : 4 ≤ 2 * k := by
      have hle := Nat.mul_le_mul_left 2 h2
      norm_num at hle
      exact hle
    rw [h] at h4
    norm_num at h4
  interval_cases k <;> norm_num at h

section NeThree

variable {t : ℕ}
variable [FiniteDimensional F A]
variable (σ : BlockQuot F t →ₐ[F] A)

/-- A `none → some i` cross corner can never have dimension three. -/
lemma finrank_peirceSub_none_some_ne_three
    (J : Ideal A) [J.IsTwoSided]
    {e : Option (Fin t) → A}
    (he : ∀ o : Option (Fin t), e o = σ (blockComp (F := F) t o))
    (i : Fin t) :
    Module.finrank F (peirceSub (F := F) e J none (some i)) ≠ 3 := by
  intro h3
  rw [finrank_peirceSub_none_some_eq_two_mul (F := F) (A := A) σ J he i] at h3
  exact two_mul_ne_three _ h3

/-- A `some i → none` cross corner can never have dimension three. -/
lemma finrank_peirceSub_some_none_ne_three
    (J : Ideal A) [J.IsTwoSided]
    {e : Option (Fin t) → A}
    (he : ∀ o : Option (Fin t), e o = σ (blockComp (F := F) t o))
    (i : Fin t) :
    Module.finrank F (peirceSub (F := F) e J (some i) none) ≠ 3 := by
  intro h3
  rw [finrank_peirceSub_some_none_eq_two_mul (F := F) (A := A) σ J he i] at h3
  exact two_mul_ne_three _ h3

end NeThree

section DirectNeThree

variable {t : ℕ}
variable [FiniteDimensional F A]
variable (σ : BlockQuot F t →ₐ[F] A)

/-- A `none → some i` cross corner of the radical can never have dimension
three. -/
lemma finrank_peirceSub_blockComp_none_some_ne_three
    (J : Ideal A) [J.IsTwoSided] (i : Fin t) :
    Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin t) => σ (blockComp (F := F) t o))
      J none (some i)) ≠ 3 :=
  finrank_peirceSub_none_some_ne_three (F := F) (A := A) σ J
    (e := fun o : Option (Fin t) => σ (blockComp (F := F) t o))
    (fun _ => rfl) i

/-- A `some i → none` cross corner of the radical can never have dimension
three. -/
lemma finrank_peirceSub_blockComp_some_none_ne_three
    (J : Ideal A) [J.IsTwoSided] (i : Fin t) :
    Module.finrank F (peirceSub (F := F)
      (fun o : Option (Fin t) => σ (blockComp (F := F) t o))
      J (some i) none) ≠ 3 :=
  finrank_peirceSub_some_none_ne_three (F := F) (A := A) σ J
    (e := fun o : Option (Fin t) => σ (blockComp (F := F) t o))
    (fun _ => rfl) i

end DirectNeThree

end

end Dim8BlocksEven
end Zpd
