import Research.Zpd.PaperNullstellensatzM2FourCubeEndpointTemplates

/-! # Double counting for three proper transversal-cover families -/

open scoped BigOperators
open Classical

namespace Zpd.PaperM2.FourCubeGeometry

variable {α : Type*} [DecidableEq α]

/-- Number of the three displayed matchings covered by a selected transversal. -/
noncomputable def coverMultiplicity (P Q R S : EndpointPairs α) (x : Fin 3 → Bool) : ℕ :=
  (if ExplicitCover P Q x then 1 else 0) +
    (if ExplicitCover P R x then 1 else 0) +
      (if ExplicitCover P S x then 1 else 0)

/-- Total multiplicity is the sum of the three cover-family cardinalities. -/
lemma sum_coverMultiplicity (P Q R S : EndpointPairs α) :
    (∑ x : Fin 3 → Bool, coverMultiplicity P Q R S x) =
      explicitCoverCard P Q + explicitCoverCard P R + explicitCoverCard P S := by
  simp [coverMultiplicity, explicitCoverCard, Finset.sum_add_distrib,
    Finset.sum_ite_mem]

/-- Three proper cover families cannot jointly cover every transversal at
least twice: they have at most twelve incidences, while double coverage would
require sixteen. -/
theorem exists_coverMultiplicity_lt_two {P Q R S : EndpointPairs α}
    (hP : EndpointsInjective P) (hQ : EndpointsInjective Q)
    (hR : EndpointsInjective R) (hS : EndpointsInjective S)
    (hproperQ : ∃ x, ¬ ExplicitCover P Q x)
    (hproperR : ∃ x, ¬ ExplicitCover P R x)
    (hproperS : ∃ x, ¬ ExplicitCover P S x) :
    ∃ x, coverMultiplicity P Q R S x < 2 := by
  have hcardQ : explicitCoverCard P Q ≤ 4 :=
    explicitCoverCard_le_four hP hQ hproperQ
  have hcardR : explicitCoverCard P R ≤ 4 :=
    explicitCoverCard_le_four hP hR hproperR
  have hcardS : explicitCoverCard P S ≤ 4 :=
    explicitCoverCard_le_four hP hS hproperS
  by_contra hnone
  push Not at hnone
  have h16 : 16 ≤ ∑ x : Fin 3 → Bool, coverMultiplicity P Q R S x := by
    calc
      16 = ∑ _x : Fin 3 → Bool, 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
        exact rfl
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x _hx
        exact hnone x
  have harith : explicitCoverCard P Q + explicitCoverCard P R +
      explicitCoverCard P S ≤ 12 := by omega; done
  have h12 : (∑ x : Fin 3 → Bool, coverMultiplicity P Q R S x) ≤ 12 := by
    rw [sum_coverMultiplicity]
    exact harith
  have h12_16 : 12 < 16 := by omega; done
  exact (Nat.not_le_of_lt (Nat.lt_of_lt_of_le h12_16 h16)) h12

/-- Fewer than two covers rules out any two simultaneous covers. -/
lemma not_explicitCover_pair_of_multiplicity_lt_two {P Q R S : EndpointPairs α}
    {x : Fin 3 → Bool} (hx : coverMultiplicity P Q R S x < 2)
    (hQ : ExplicitCover P Q x) (hR : ExplicitCover P R x) : False := by
  have hge : 2 ≤ coverMultiplicity P Q R S x := by
    simp [coverMultiplicity, hQ, hR]
  exact (Nat.not_le_of_gt hx) hge

end Zpd.PaperM2.FourCubeGeometry
