import Research.Zpd.PaperNullstellensatzM2MiddleLevel

/-!
# The middle relation as a simple graph

This is an exact interface reformulation, not a connectivity proof.  Vertices
are detected `q`-subsets and two distinct vertices are adjacent when their
union has at most `q + 1` elements.  At the even boundary this is precisely
the one-exchange Johnson graph induced by the detected sets.
-/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.PartitionKernel

variable {m q : ℕ} {F : Type*} [Field F]
variable (α : Equiv.Perm (Fin m) → F)

/-- A vertex of the detected middle graph. -/
abbrev MiddleVertex (q : ℕ) :=
  {T : Finset (Fin m) // T.card = q ∧ Detected α T}

/-- The detected one-exchange graph at the middle level. -/
def middleGraph (q : ℕ) : SimpleGraph (MiddleVertex α q) where
  Adj T V := T ≠ V ∧ ((T : Finset (Fin m)) ∪ (V : Finset (Fin m))).card ≤ q + 1
  symm := ⟨fun T V h => by
    refine ⟨h.1.symm, ?_⟩
    rw [Finset.union_comm]
    exact h.2⟩
  loopless := ⟨fun T h => h.1 rfl⟩

/-- `MiddleStep` is the reflexive closure of adjacency in `middleGraph`. -/
theorem middleStep_iff_eq_or_adj {q u : ℕ} (hu : u = q + 1)
    (T V : MiddleVertex α q) :
    MiddleStep α q u (T : Finset (Fin m)) (V : Finset (Fin m)) ↔
      T = V ∨ (middleGraph α q).Adj T V := by
  subst u
  constructor
  · intro h
    by_cases hTV : T = V
    · exact Or.inl hTV
    · exact Or.inr ⟨hTV, h.2.2.2.2⟩
  · intro h
    rcases h with hTV | hTV
    · subst V
      refine ⟨T.property.1, T.property.1, T.property.2, T.property.2, ?_⟩
      simp only [Finset.union_self, T.property.1]
      exact Nat.le_add_right q 1
    · exact ⟨T.property.1, V.property.1, T.property.2, V.property.2, hTV.2⟩

/-- Reachability in the simple graph is the middle-path relation lifted to
the detected subtype. -/
theorem reachable_iff_subtypeMiddlePath (T V : MiddleVertex α q) :
    (middleGraph α q).Reachable T V ↔
      Relation.ReflTransGen
        (fun A B : MiddleVertex α q =>
          MiddleStep α q (q + 1) (A : Finset (Fin m)) (B : Finset (Fin m))) T V := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  have hrel :
      (fun A B : MiddleVertex α q =>
        MiddleStep α q (q + 1) (A : Finset (Fin m)) (B : Finset (Fin m))) =
        Relation.ReflGen (middleGraph α q).Adj := by
    funext A B
    apply propext
    rw [Relation.reflGen_iff]
    constructor
    · intro h
      rcases (middleStep_iff_eq_or_adj α rfl A B).mp h with heq | hadj
      · exact Or.inl heq.symm
      · exact Or.inr hadj
    · intro h
      apply (middleStep_iff_eq_or_adj α rfl A B).mpr
      rcases h with heq | hadj
      · exact Or.inl heq.symm
      · exact Or.inr hadj
  rw [hrel, Relation.reflTransGen_reflGen]

/-- A subtype middle path descends to the underlying finsets. -/
theorem middlePath_of_subtypeMiddlePath (T V : MiddleVertex α q)
    (h : Relation.ReflTransGen
      (fun A B : MiddleVertex α q =>
        MiddleStep α q (q + 1) (A : Finset (Fin m)) (B : Finset (Fin m))) T V) :
    Relation.ReflTransGen (MiddleStep α q (q + 1))
      (T : Finset (Fin m)) (V : Finset (Fin m)) := by
  exact h.lift (fun A : MiddleVertex α q => (A : Finset (Fin m))) (fun _ _ hAB => hAB)

/-- Every raw middle path between detected vertices lifts to the subtype.
Every intermediate vertex acquires its required fields from the incoming
step. -/
theorem subtypeMiddlePath_of_middlePath (T V : MiddleVertex α q)
    (h : Relation.ReflTransGen (MiddleStep α q (q + 1))
      (T : Finset (Fin m)) (V : Finset (Fin m))) :
    Relation.ReflTransGen
      (fun A B : MiddleVertex α q =>
        MiddleStep α q (q + 1) (A : Finset (Fin m)) (B : Finset (Fin m))) T V := by
  have main : ∀ {A : Finset (Fin m)},
      Relation.ReflTransGen (MiddleStep α q (q + 1)) A (V : Finset (Fin m)) →
        ∀ S : MiddleVertex α q, (S : Finset (Fin m)) = A →
          Relation.ReflTransGen
            (fun B C : MiddleVertex α q =>
              MiddleStep α q (q + 1) (B : Finset (Fin m)) (C : Finset (Fin m))) S V := by
    intro A hpath
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl =>
        intro S hS
        have hSV : S = V := Subtype.ext hS
        subst S
        exact Relation.ReflTransGen.refl
    | @head A B hAB hBV ih =>
        intro S hS
        let B' : MiddleVertex α q := ⟨B, hAB.2.1, hAB.2.2.2.1⟩
        have hfirst :
            MiddleStep α q (q + 1) (S : Finset (Fin m)) (B' : Finset (Fin m)) := by
          rw [hS]
          exact hAB
        have hfirst' :
            (fun B C : MiddleVertex α q =>
              MiddleStep α q (q + 1) (B : Finset (Fin m)) (C : Finset (Fin m))) S B' :=
          hfirst
        exact Relation.ReflTransGen.trans
          (r := fun B C : MiddleVertex α q =>
            MiddleStep α q (q + 1) (B : Finset (Fin m)) (C : Finset (Fin m)))
          (Relation.ReflTransGen.single hfirst') (ih B' rfl)
  exact main h T rfl

/-- Reachability in the simple graph is exactly the canonical middle-path
relation on the underlying finsets. -/
theorem reachable_iff_middlePath (T V : MiddleVertex α q) :
    (middleGraph α q).Reachable T V ↔
      Relation.ReflTransGen (MiddleStep α q (q + 1))
        (T : Finset (Fin m)) (V : Finset (Fin m)) := by
  constructor
  · intro h
    exact middlePath_of_subtypeMiddlePath α T V
      ((reachable_iff_subtypeMiddlePath α T V).mp h)
  · intro h
    exact (reachable_iff_subtypeMiddlePath α T V).mpr
      (subtypeMiddlePath_of_middlePath α T V h)

/-- Canonical graph reduction of middle connectivity.  In particular, a
spectral proof for this graph must use the coefficient vector `α`: both the
vertex type and the induced graph depend on it. -/
theorem middleConnected_iff_preconnected :
    MiddleConnected α q (q + 1) ↔ (middleGraph α q).Preconnected := by
  constructor
  · intro h T V
    exact (reachable_iff_middlePath α T V).mpr
      (h T V T.property.1 V.property.1 T.property.2 V.property.2)
  · intro h T V hTcard hVcard hTdet hVdet
    let T' : MiddleVertex α q := ⟨T, hTcard, hTdet⟩
    let V' : MiddleVertex α q := ⟨V, hVcard, hVdet⟩
    exact (reachable_iff_middlePath α T' V').mp (h T' V')

end Zpd.PaperM2.PartitionKernel
