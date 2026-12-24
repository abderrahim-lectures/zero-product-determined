import Research.Zpd.GeneratedByIdempotents
import Mathlib.RingTheory.Idempotents
import Mathlib.Algebra.Ring.Fin

/-!
# Peirce decomposition by a central idempotent

Formalizes the fact needed for Step 3 of Brešar's Theorem 2.27's textbook proof
(see `ledger/agent-runs/2026-08-05/bresar-theorem-2-27/log.md` and
`ledger/agent-runs/2026-08-06/bresar-step3-peirce-decomp/log.md` for the task
briefs): for a **central** idempotent `e` of a (possibly noncommutative) unital
ring `A`, `A` decomposes as a ring product of the two "corner" rings cut out by
`e` and `1 - e`, each unital with unit `e` (resp. `1 - e`), not `1`.

The general noncommutative Peirce decomposition (`A = eAe ⊕ eA(1-e) ⊕ (1-e)Ae ⊕
(1-e)A(1-e)`) is not needed here — centrality of `e` collapses the two
"off-diagonal" corners `eA(1-e)` and `(1-e)Ae` to `{0}` (since `e * a * (1-e) =
a * e * (1-e) = a * (e - e*e) = 0` using `e*e=e`), which is exactly why the
textbook proof can afford the simpler two-piece splitting `A ≅ (eAe) ×
((1-e)A(1-e))` instead of the full four-piece one.

**What this file actually formalizes**: rather than re-deriving the corner-ring
machinery from scratch, it reuses Mathlib's existing (and, per this project's
Research & Reuse discipline, actively searched-for) general infrastructure in
`Mathlib.RingTheory.Idempotents`:

- `IsIdempotentElem.Corner e`, the type of elements `e * r * e` (`r : R`),
  a `Ring` in its own right with unit `e` — this **is** `eAe` (equivalently,
  since `e` is central, `eA = Ae`, matching the task brief's observation).
- `CompleteOrthogonalIdempotents.of_isIdempotentElem`, turning a single
  idempotent `e` into the two-element complete orthogonal family `![e, 1 - e]`.
- `CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral`, the general
  `n`-piece Peirce/CRT-style decomposition `R ≃+* Π i, (Corner (e i))` for a
  complete orthogonal family of *central* idempotents — already exactly the
  "Peirce decomposition by central idempotents" the task brief asked to search
  for before building from scratch.
- `RingEquiv.piFinTwo`, collapsing the `Fin 2`-indexed product back to an
  honest binary product `R 0 × R 1`.

Composing these three gives `centralIdempotentPeirceDecomp` below: a
`RingEquiv A (eAe) × ((1-e)A(1-e))`, at the ring level (not `k`-algebra level —
see the theorem's own doc comment for exactly why the `AlgEquiv` upgrade is
left as an honestly-scoped gap rather than forced).
-/

namespace Research.Zpd

universe u v

variable {A : Type v} [Ring A]

/-- A central element of `A` (commutes with everything) is `IsMulCentral`: the
`comm` field is exactly the centrality hypothesis, and the two associativity
fields (`left_assoc`, `right_assoc`) hold for *any* element of an associative
ring, central or not, via `mul_assoc`. Named separately from the raw
hypothesis `∀ a, e * a = a * e` because `IsMulCentral` (not the bare
commutativity statement) is what
`CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral` actually consumes. -/
theorem isMulCentral_of_forall_mul_comm {e : A} (hc : ∀ a : A, e * a = a * e) :
    IsMulCentral e where
  comm a := hc a
  left_assoc b c := (mul_assoc e b c).symm
  right_assoc a b := mul_assoc a b e

/-- If `e` is central then so is `1 - e`: `(1 - e) * a = a - e * a = a - a * e =
a * (1 - e)` using centrality of `e` in the middle step. Needed because the
Peirce decomposition splits `A` by the *pair* `{e, 1 - e}`, and
`ringEquivOfIsMulCentral` needs both idempotents in the family to be central,
not just `e`. -/
theorem isMulCentral_one_sub_of_forall_mul_comm {e : A} (hc : ∀ a : A, e * a = a * e) :
    IsMulCentral (1 - e) := by
  refine isMulCentral_of_forall_mul_comm (e := 1 - e) fun a => ?_
  -- `(1 - e) * a = a * (1 - e)`, unfolded via `sub_mul`/`mul_sub` and `hc a`.
  calc (1 - e) * a = a - e * a := by rw [sub_mul, one_mul]
    _ = a - a * e := by rw [hc a]
    _ = a * (1 - e) := by rw [mul_sub, mul_one]

/-- Every index of the two-element family `![e, 1 - e]` is `IsMulCentral`,
given `e` is central. Bundled as its own lemma since
`CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral` needs the
`∀ i, IsMulCentral (family i)` hypothesis in exactly this `Fin 2`-indexed
form. -/
theorem isMulCentral_fin2_of_forall_mul_comm {e : A} (hc : ∀ a : A, e * a = a * e) :
    ∀ i : Fin 2, IsMulCentral (![e, 1 - e] i) := by
  intro i
  fin_cases i
  · -- `![e, 1 - e] 0` reduces (definitionally) to `e`.
    exact isMulCentral_of_forall_mul_comm hc
  · -- `![e, 1 - e] 1` reduces (definitionally) to `1 - e`.
    exact isMulCentral_one_sub_of_forall_mul_comm hc

/-- **Peirce decomposition of `A` by a central idempotent `e`** (Step 3's
structural input, textbook's `A ≅ (eAe) × ((1-e)A(1-e))`): for `e` a central
idempotent of a (possibly noncommutative) unital ring `A`, `A` is ring-
isomorphic to the product of the two corner rings `IsIdempotentElem.Corner e`
(the elements `e * r * e`, a ring with unit `e` — this *is* `eAe`, and since
`e` is central, `eAe = eA = Ae` as the task brief observes) and
`IsIdempotentElem.Corner (1 - e)` (likewise `(1-e)A(1-e) = (1-e)A = A(1-e)`).

Proof: `he` gives the complete orthogonal idempotent family `![e, 1 - e]`
(`CompleteOrthogonalIdempotents.of_isIdempotentElem`); both members of that
family are central (`isMulCentral_fin2_of_forall_mul_comm`); Mathlib's general
`n`-piece central-idempotent Peirce decomposition
(`CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral`) then gives `A ≃+* Π i
: Fin 2, Corner (family i)`, which `RingEquiv.piFinTwo` collapses to the
honest binary product stated below. -/
def centralIdempotentPeirceDecomp {e : A} (he : IsIdempotentElem e)
    (hc : ∀ a : A, e * a = a * e) :
    A ≃+* he.Corner × he.one_sub.Corner :=
  ((CompleteOrthogonalIdempotents.of_isIdempotentElem he).ringEquivOfIsMulCentral
      (isMulCentral_fin2_of_forall_mul_comm hc)).trans (RingEquiv.piFinTwo _)

/-!
## `RingEquiv` vs `AlgEquiv`

`centralIdempotentPeirceDecomp` above is stated at the `Ring` level. The
`k`-algebra-level upgrade (`AlgEquiv k A (...)`) is proved below,
`centralIdempotentAlgEquivPeirceDecomp` — it needed registering an
`Algebra k (Corner e)` instance from scratch, since Mathlib's
`IsIdempotentElem.Corner e` (`Mathlib.RingTheory.Idempotents`) has
`Semiring`/`Ring`/`CommRing` instances but no `Algebra k` instance.
-/

/-!
## `Algebra k (Corner e)` and the `AlgEquiv` upgrade

Mathlib's `IsIdempotentElem.Corner e` (`Mathlib.RingTheory.Idempotents`) is
equipped with `Semiring`/`Ring`/`CommRing` instances (built from the ring
structure of the ambient `A`) but **no `Algebra k` instance**. The natural
candidate for `algebraMap k (Corner e)` is `x ↦ e * algebraMap k A x`; since
`e` is central, `e * algebraMap k A x * e = e * algebraMap k A x` (the
sandwich collapses), so this candidate does land in `Corner e` (the set of
elements `e * r * e`), witnessed by `r := algebraMap k A x` itself. This
section registers that ring homomorphism, shows its image is central in
`Corner e` (needed for `RingHom.toAlgebra'`, which builds a full `Algebra`
instance from a ring hom whose image commutes with everything — the correct
tool here since `Corner e` need not be commutative), and then upgrades
`centralIdempotentPeirceDecomp` to a genuine `AlgEquiv` via
`AlgEquiv.ofRingEquiv`.
-/

section Algebra

variable {k : Type u} [CommSemiring k] [Algebra k A] {e : A}

/-- The sandwich `e * r * e` collapses to `e * r` when `e` is a central
idempotent: `e * r * e = e * (r * e) = e * (e * r) = e * e * r = e * r`, using
centrality of `e` in the middle step and idempotence (`he.eq`) at the end.
Shared between `cornerAlgebraMapToFun`'s membership proof and the `AlgEquiv`
upgrade below, both of which need exactly this identity. -/
theorem corner_sandwich_eq_of_central (he : IsIdempotentElem e) (hc : ∀ a : A, e * a = a * e)
    (r : A) : e * r * e = e * r :=
  calc e * r * e = e * (r * e) := mul_assoc e r e
    _ = e * (e * r) := by rw [← hc r]
    _ = e * e * r := (mul_assoc e e r).symm
    _ = e * r := by rw [he.eq]

/-- The underlying function of `cornerAlgebraMap`: `x ↦ e * algebraMap k A x`,
landing in `he.Corner` because `e * algebraMap k A x * e = e * algebraMap k A
x` when `e` is central (the sandwich collapses, matching the file's opening
docstring remark `e * a * (1-e) = 0`-style centrality computations). -/
def cornerAlgebraMapToFun (he : IsIdempotentElem e) (hc : ∀ a : A, e * a = a * e) (x : k) :
    he.Corner :=
  ⟨e * algebraMap k A x, algebraMap k A x, corner_sandwich_eq_of_central he hc
    (algebraMap k A x)⟩

def cornerAlgebraMap (he : IsIdempotentElem e) (hc : ∀ a : A, e * a = a * e) :
    k →+* he.Corner where
  toFun := cornerAlgebraMapToFun he hc
  map_one' := Subtype.ext (by
    show e * algebraMap k A 1 = e
    rw [map_one, mul_one])
  map_mul' x y := Subtype.ext (by
    show e * algebraMap k A (x * y) = (e * algebraMap k A x) * (e * algebraMap k A y)
    calc e * algebraMap k A (x * y)
        = e * (algebraMap k A x * algebraMap k A y) := by rw [map_mul]
      _ = e * e * (algebraMap k A x * algebraMap k A y) := by rw [he.eq]
      _ = e * (e * (algebraMap k A x * algebraMap k A y)) :=
            mul_assoc e e (algebraMap k A x * algebraMap k A y)
      _ = e * ((e * algebraMap k A x) * algebraMap k A y) := by
            rw [mul_assoc e (algebraMap k A x) (algebraMap k A y)]
      _ = e * ((algebraMap k A x * e) * algebraMap k A y) := by
            rw [hc (algebraMap k A x)]
      _ = e * (algebraMap k A x * (e * algebraMap k A y)) := by
            rw [mul_assoc (algebraMap k A x) e (algebraMap k A y)]
      _ = (e * algebraMap k A x) * (e * algebraMap k A y) :=
            (mul_assoc e (algebraMap k A x) (e * algebraMap k A y)).symm)
  map_zero' := Subtype.ext (by
    show e * algebraMap k A 0 = 0
    rw [map_zero, mul_zero])
  map_add' x y := Subtype.ext (by
    show e * algebraMap k A (x + y) = e * algebraMap k A x + e * algebraMap k A y
    rw [map_add, mul_add])

theorem cornerAlgebraMap_commutes (he : IsIdempotentElem e) (hc : ∀ a : A, e * a = a * e)
    (r : k) (x : he.Corner) :
    cornerAlgebraMap he hc r * x = x * cornerAlgebraMap he hc r := by
  have hec : IsMulCentral e := isMulCentral_of_forall_mul_comm hc
  have hxe : e * x.1 = x.1 :=
    (Subsemigroup.mem_corner_iff_mul_left he hec).mp x.2
  have hex : x.1 * e = x.1 :=
    (Subsemigroup.mem_corner_iff_mul_right he hec).mp x.2
  apply Subtype.ext
  show e * algebraMap k A r * x.1 = x.1 * (e * algebraMap k A r)
  calc e * algebraMap k A r * x.1
      = e * (algebraMap k A r * x.1) := mul_assoc e (algebraMap k A r) x.1
    _ = e * (x.1 * algebraMap k A r) := by rw [Algebra.commutes]
    _ = e * x.1 * algebraMap k A r := (mul_assoc e x.1 (algebraMap k A r)).symm
    _ = x.1 * algebraMap k A r := by rw [hxe]
    _ = x.1 * e * algebraMap k A r := by rw [hex]
    _ = x.1 * (e * algebraMap k A r) := mul_assoc x.1 e (algebraMap k A r)

@[reducible]
def Corner.algebra (he : IsIdempotentElem e) (hc : ∀ a : A, e * a = a * e) :
    Algebra k he.Corner :=
  (cornerAlgebraMap he hc).toAlgebra' (cornerAlgebraMap_commutes he hc)

def centralIdempotentAlgEquivPeirceDecomp (he : IsIdempotentElem e)
    (hc : ∀ a : A, e * a = a * e) :
    letI := Corner.algebra (k := k) he hc
    letI := Corner.algebra (k := k) he.one_sub (isMulCentral_one_sub_of_forall_mul_comm hc).comm
    A ≃ₐ[k] he.Corner × he.one_sub.Corner :=
  letI := Corner.algebra (k := k) he hc
  letI := Corner.algebra (k := k) he.one_sub (isMulCentral_one_sub_of_forall_mul_comm hc).comm
  AlgEquiv.ofRingEquiv (f := centralIdempotentPeirceDecomp he hc) (fun x => by
    show (centralIdempotentPeirceDecomp he hc) (algebraMap k A x) =
        (cornerAlgebraMap he hc x,
          cornerAlgebraMap he.one_sub (isMulCentral_one_sub_of_forall_mul_comm hc).comm x)
    refine Prod.ext ?_ ?_
    · exact Subtype.ext (corner_sandwich_eq_of_central he hc (algebraMap k A x))
    · exact Subtype.ext (corner_sandwich_eq_of_central he.one_sub
        (isMulCentral_one_sub_of_forall_mul_comm hc).comm (algebraMap k A x)))

end Algebra

end Research.Zpd
