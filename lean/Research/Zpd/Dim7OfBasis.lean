import Research.Zpd.Dim7Gen

/-!
# Coordinate presentation of an arbitrary based seven-dimensional algebra

For any seven-dimensional nonunital associative `K`-algebra `A` equipped with
a basis `b : Module.Basis (Fin 7) K A`, its structure constants in that basis
form a `K`-valued associative table `coordTable b`, hence an `Alg7Gen K`.
The coordinate map `b.equivFun` is an algebra isomorphism `A → Alg7Gen`.
-/

set_option linter.unusedSectionVars false

open Zpd.Dim7

namespace Zpd.Dim7Gen

variable {K A : Type*} [Field K] [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Structure constants of multiplication in a chosen basis. -/
noncomputable def coordTable (b : Module.Basis (Fin 7) K A) : Table7K K :=
  fun i j l => b.repr (b i * b j) l

/-- Expansion of the coordinates of a product in structure constants. -/
lemma repr_mul (b : Module.Basis (Fin 7) K A) (x y : A) (l : Fin 7) :
    b.repr (x * y) l = ∑ i : Fin 7, ∑ j : Fin 7,
      b.repr x i * b.repr y j * coordTable b i j l := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    map_sum, map_smul, coordTable]
  rw [Finset.sum_comm]
  simp only [sum_apply, smul_apply, smul_eq_mul]

/-- Coordinates of a product with a basis vector on the right. -/
lemma repr_mul_basis_right (b : Module.Basis (Fin 7) K A) (x : A)
    (j l : Fin 7) :
    b.repr (x * b j) l = ∑ m : Fin 7, b.repr x m * coordTable b m j l := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul, coordTable]

/-- Coordinates of a product with a basis vector on the left. -/
lemma repr_basis_mul_left (b : Module.Basis (Fin 7) K A) (i : Fin 7) (y : A)
    (l : Fin 7) :
    b.repr (b i * y) l = ∑ m : Fin 7, b.repr y m * coordTable b i m l := by
  conv_lhs => rw [← b.sum_repr y]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul, coordTable]

/-- The coordinate table inherits associativity from the ambient algebra. -/
lemma coordTable_assoc (b : Module.Basis (Fin 7) K A) :
    TableAssocK (coordTable b) := by
  intro i j k l
  rw [← fin_sum7, ← fin_sum7]
  change (∑ m : Fin 7, b.repr (b i * b j) m * coordTable b m k l) =
    ∑ m : Fin 7, b.repr (b j * b k) m * coordTable b i m l
  rw [← repr_mul_basis_right, ← repr_basis_mul_left, mul_assoc]

/-- The `K`-valued fixed-basis presentation of an arbitrary based algebra. -/
noncomputable def ofBasis (b : Module.Basis (Fin 7) K A) : Alg7Gen K :=
  Alg7Gen.ofTable (coordTable b) (coordTable_assoc b)

/-- `Basis.equivFun` intertwines ambient and structure-constant multiplication. -/
lemma equivFun_mul (b : Module.Basis (Fin 7) K A) (x y : A) :
    b.equivFun (x * y) = (ofBasis b).mul (b.equivFun x) (b.equivFun y) := by
  ext l
  change b.repr (x * y) l = _
  rw [Alg7Gen.mul_apply]
  exact repr_mul b x y l

/-- An algebra isomorphism from an arbitrary algebra to a coordinate model. -/
def IsIsoToCoord (A : Type*) [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] (G : Alg7Gen K) : Prop :=
  ∃ e : A ≃ₗ[K] V7 K, ∀ x y : A, e (x * y) = G.mul (e x) (e y)

/-- Every seven-dimensional algebra with a chosen basis is isomorphic to its
`K`-valued structure-constant model. -/
theorem isIsoToCoord_ofBasis (b : Module.Basis (Fin 7) K A) :
    IsIsoToCoord A (ofBasis b) :=
  ⟨b.equivFun, equivFun_mul b⟩

end Zpd.Dim7Gen
