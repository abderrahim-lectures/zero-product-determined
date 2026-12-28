import Research.Zpd.PaperNullstellensatzM2TensorZeroTotal

/-!
# Non-pure evaluation relations on coordinate fibers

Pointwise zero-locus inclusion does not preserve every finite evaluation
relation.  It does, however, preserve every relation supported on a fiber in
which only one coordinate varies.  The proof evaluates at the corresponding
linear combination in that coordinate and applies multilinearity.

We then transport this statement to the tensor-kernel formulation of P135.
The final theorem concerns matrix-polynomial evaluation directly.  No full
kernel inclusion is asserted: relations mixing different coordinate fibers
remain the precise unresolved case.
-/

open scoped BigOperators TensorProduct
open Classical

namespace Zpd.PaperM2.TensorEvaluation

open Zpd.PaperM2.OperatorFactorization
open Zpd.PaperM2.StaircasePencil

universe u v w y z

variable {F : Type u} [Field F]
variable {ι : Type v} {M : ι → Type w}
variable [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
variable {Y : Type y} {Z : Type z}
variable [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

/-- Tuples in the fiber where every coordinate except `j` agrees with `y`. -/
def coordinateFiber (j : ι) (y : ∀ i, M i) : Set (∀ i, M i) :=
  {x | ∀ i, i ≠ j → x i = y i}

omit [(i : ι) → AddCommGroup (M i)] in
/-- Restoring the variable coordinate recovers any tuple in its coordinate
fiber. -/
lemma update_eq_of_mem_coordinateFiber {j : ι} {y x : ∀ i, M i}
    (hx : x ∈ coordinateFiber j y) : Function.update y j (x j) = x := by
  funext i
  by_cases hij : i = j
  · subst i
    rw [Function.update_self]
  · rw [Function.update_of_ne hij]
    exact (hx i hij).symm

/-- A finite formal combination on one coordinate fiber is one evaluation at
the linear combination of the varying coordinates. -/
lemma map_coordinateFiber_combination (c : (∀ i, M i) →ₘₗ[F] Y)
    (j : ι) (y : ∀ i, M i) (r : (∀ i, M i) →₀ F)
    (hr : ∀ x ∈ r.support, x ∈ coordinateFiber j y) :
    c (Function.update y j (∑ x ∈ r.support, r x • x j)) =
      Finsupp.linearCombination F c r := by
  rw [c.map_update_sum, Finsupp.linearCombination_apply]
  apply Finset.sum_congr rfl
  intro x hx
  rw [c.map_update_smul, update_eq_of_mem_coordinateFiber (hr x hx)]
  simp only [RingHom.id_apply]

/-- Equal values at two tuples differing in only one coordinate are preserved
by pointwise zero-locus inclusion. -/
lemma eval_eq_of_coordinateFiber (a : (∀ i, M i) →ₘₗ[F] Y)
    (b : (∀ i, M i) →ₘₗ[F] Z) (hzero : ∀ x, a x = 0 → b x = 0)
    (j : ι) {x y : ∀ i, M i} (hxy : ∀ i, i ≠ j → x i = y i)
    (ha : a x = a y) : b x = b y := by
  have hupdate : Function.update y j (x j) = x :=
    update_eq_of_mem_coordinateFiber hxy
  let z := Function.update y j (x j - y j)
  have haz : a z = 0 := by
    dsimp only [z]
    rw [a.map_update_sub, hupdate, Function.update_eq_self, ha, sub_self]
  have hbz := hzero z haz
  dsimp only [z] at hbz
  rw [b.map_update_sub, hupdate, Function.update_eq_self, sub_eq_zero] at hbz
  exact hbz

/-- Every finite relation on a coordinate fiber is preserved by pointwise
zero-locus inclusion. -/
theorem evaluationRelation_coordinateFiber
    (a : (∀ i, M i) →ₘₗ[F] Y) (b : (∀ i, M i) →ₘₗ[F] Z)
    (hzero : ∀ x, a x = 0 → b x = 0)
    (j : ι) (y : ∀ i, M i) (r : (∀ i, M i) →₀ F)
    (hr : ∀ x ∈ r.support, x ∈ coordinateFiber j y)
    (ha : Finsupp.linearCombination F a r = 0) :
    Finsupp.linearCombination F b r = 0 := by
  let z := Function.update y j (∑ x ∈ r.support, r x • x j)
  have haz : a z = 0 := by
    dsimp only [z]
    rw [map_coordinateFiber_combination a j y r hr]
    exact ha
  have hbz := hzero z haz
  dsimp only [z] at hbz
  rw [map_coordinateFiber_combination b j y r hr] at hbz
  exact hbz

/-- Tensor-kernel consequence: a tensor represented by a formal combination
on one coordinate fiber has its kernel relation preserved. -/
theorem tensor_lift_coordinateFiber
    (a : (∀ i, M i) →ₘₗ[F] Y) (b : (∀ i, M i) →ₘₗ[F] Z)
    (hzero : ∀ x, a x = 0 → b x = 0)
    (j : ι) (y : ∀ i, M i) (r : (∀ i, M i) →₀ F)
    (hr : ∀ x ∈ r.support, x ∈ coordinateFiber j y)
    (ha : PiTensorProduct.lift a (tupleTensor r) = 0) :
    PiTensorProduct.lift b (tupleTensor r) = 0 := by
  rw [lift_tupleTensor] at ha ⊢
  exact evaluationRelation_coordinateFiber a b hzero j y r hr ha

/-- Kernel-membership form of `tensor_lift_coordinateFiber`. -/
theorem mem_ker_tensor_lift_of_coordinateFiber
    (a : (∀ i, M i) →ₘₗ[F] Y) (b : (∀ i, M i) →ₘₗ[F] Z)
    (hzero : ∀ x, a x = 0 → b x = 0)
    (j : ι) (y : ∀ i, M i) (r : (∀ i, M i) →₀ F)
    (hr : ∀ x ∈ r.support, x ∈ coordinateFiber j y)
    (ha : tupleTensor r ∈ LinearMap.ker (PiTensorProduct.lift a)) :
    tupleTensor r ∈ LinearMap.ker (PiTensorProduct.lift b) := by
  rw [LinearMap.mem_ker] at ha ⊢
  exact tensor_lift_coordinateFiber a b hzero j y r hr ha

/-- Matrix-polynomial form of the coordinate-fiber tensor-kernel theorem.
The only zero-locus hypothesis is the original `ZPm f ⊆ ZPm g`. -/
theorem pmTensorEval_coordinateFiber {m d : ℕ}
    (f g : Equiv.Perm (Fin m) → F)
    (hZ : Zpd.PaperM2.ZPm F m d f ⊆ Zpd.PaperM2.ZPm F m d g)
    (j : Fin m) (y : Fin m → Matrix (Fin d) (Fin d) F)
    (r : (Fin m → Matrix (Fin d) (Fin d) F) →₀ F)
    (hr : ∀ x ∈ r.support, x ∈ coordinateFiber j y)
    (ha : pmTensorEval (d := d) f (tupleTensor r) = 0) :
    pmTensorEval (d := d) g (tupleTensor r) = 0 := by
  apply tensor_lift_coordinateFiber
    (evalMapPm (F := F) (d := d) f) (evalMapPm (F := F) (d := d) g)
      (j := j) (y := y) (r := r) (hr := hr) (ha := ha)
  intro x hx
  rw [evalMapPm_apply]
  apply hZ
  change Zpd.PaperM2.evalPm F m d f x = 0
  rw [← evalMapPm_apply]
  exact hx

end Zpd.PaperM2.TensorEvaluation
