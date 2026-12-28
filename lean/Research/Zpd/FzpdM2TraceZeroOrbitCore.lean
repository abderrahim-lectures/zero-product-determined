import Research.Zpd.FzpdM2TraceZeroCountBridge
import Research.Zpd.FzpdM2F2Deg4Orbits

/-!
# Orbit-distinctness of the recorded binary negative masks

The mask list in `FzpdM2TraceZeroMasks` is external data until its semantics
are checked.  This module proves one of the two semantic representative
inputs: its corrected `G₄`-orbit classes are pairwise distinct.  The argument
uses a computable minimum over the whole affine orbit, not merely list
`Nodup`.  No negativity or exact-count statement is assumed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Zpd.FzpdM2.F2TraceZero

open Zpd Zpd.FzpdM2
open Zpd.FZPDM2.OrbitDeg4F2

/-- Encode 24 Boolean coefficients, least significant bit first. -/
def maskOfBits24 (b : Fin 24 → Bool) : Nat :=
  (Nat.bit (b 0) (Nat.bit (b 1) (Nat.bit (b 2) (Nat.bit (b 3) (Nat.bit (b 4) (Nat.bit (b 5) (Nat.bit (b 6) (Nat.bit (b 7) (Nat.bit (b 8) (Nat.bit (b 9) (Nat.bit (b 10) (Nat.bit (b 11) (Nat.bit (b 12) (Nat.bit (b 13) (Nat.bit (b 14) (Nat.bit (b 15) (Nat.bit (b 16) (Nat.bit (b 17) (Nat.bit (b 18) (Nat.bit (b 19) (Nat.bit (b 20) (Nat.bit (b 21) (Nat.bit (b 22) (Nat.bit (b 23) 0))))))))))))))))))))))))

/-- The encoded natural has the intended bit at each of the 24 positions. -/
lemma maskOfBits24_testBit (b : Fin 24 → Bool) (j : Fin 24) :
    (maskOfBits24 b).testBit j.val = b j := by
  fin_cases j <;>
    simp only [maskOfBits24, Nat.testBit_bit_zero, Nat.testBit_bit_succ] <;> rfl

/-- Pointwise equal bit vectors have equal encodings. -/
lemma maskOfBits24_congr {b c : Fin 24 → Bool} (h : ∀ j, b j = c j) :
    maskOfBits24 b = maskOfBits24 c := by
  have hbc : b = c := funext h
  rw [hbc]

/-- Encode a binary coefficient vector in 24 bits. -/
def maskOfCoeff (α : P4c (ZMod 2)) : Nat :=
  maskOfBits24 (fun j => decide (α j = 1))

/-- Permute the 24 bit positions. -/
def permuteMask (τ : Fin 24 → Fin 24) (m : Nat) : Nat :=
  maskOfBits24 (fun j => m.testBit (τ j).val)

/-- Complement precisely the low 24 bits of a mask. -/
def complementMask (m : Nat) : Nat :=
  maskOfBits24 (fun j => !m.testBit j.val)

/-- The computable linear part of the orbit of a mask, using the canonical
word-permutation certificates already proved for the corrected action. -/
def explicitLinearSet (m : Nat) : Finset Nat :=
  Finset.univ.image (fun i : Fin 48 => permuteMask (certificates i).τ m)

/-- The explicit affine orbit set.  The extra decoded-and-reencoded identity
mask makes nonemptiness immediate and also handles bits above position 23. -/
def explicitOrbitSet (m : Nat) : Finset Nat :=
  insert (maskOfCoeff (maskCoeff m))
    (explicitLinearSet m ∪ (explicitLinearSet m).image complementMask)

/-- The explicit orbit set is nonempty. -/
lemma explicitOrbitSet_nonempty (m : Nat) : (explicitOrbitSet m).Nonempty := by
  exact ⟨maskOfCoeff (maskCoeff m), Finset.mem_insert_self _ _⟩

/-- Minimum mask in the explicit affine orbit. -/
def explicitCanonical (m : Nat) : Nat :=
  (explicitOrbitSet m).min' (explicitOrbitSet_nonempty m)

/-- The linear orbit masks as a list, avoiding `Finset` deduplication during
kernel evaluation. -/
def explicitLinearList (m : Nat) : List Nat :=
  List.ofFn (fun i : Fin 48 => permuteMask (certificates i).τ m)

/-- The complete explicit orbit as a nonempty list. -/
def explicitOrbitList (m : Nat) : List Nat :=
  maskOfCoeff (maskCoeff m) ::
    (explicitLinearList m ++ (explicitLinearList m).map complementMask)

/-- The explicit orbit list is visibly nonempty. -/
lemma explicitOrbitList_ne_nil (m : Nat) : explicitOrbitList m ≠ [] := by
  exact List.cons_ne_nil _ _

/-- Fast linear-list minimum used only for numerical certificates. -/
def explicitCanonicalFast (m : Nat) : Nat :=
  (explicitOrbitList m).min (explicitOrbitList_ne_nil m)

/-- Membership in the linear `Finset` and list presentations agrees. -/
lemma mem_explicitLinearSet_iff (m x : Nat) :
    x ∈ explicitLinearSet m ↔ x ∈ explicitLinearList m := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨i, _hi, hix⟩
    exact List.mem_ofFn.mpr ⟨i, hix⟩
  · intro hx
    rcases List.mem_ofFn.mp hx with ⟨i, hix⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hix⟩

/-- Membership in the two explicit orbit presentations agrees. -/
lemma mem_explicitOrbitSet_iff (m x : Nat) :
    x ∈ explicitOrbitSet m ↔ x ∈ explicitOrbitList m := by
  constructor
  · intro hx
    rcases Finset.mem_insert.mp hx with hxm | hx
    · exact List.mem_cons.mpr (Or.inl hxm)
    · apply List.mem_cons.mpr (Or.inr _)
      rcases Finset.mem_union.mp hx with hx | hx
      · exact List.mem_append.mpr (Or.inl ((mem_explicitLinearSet_iff m x).mp hx))
      · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨y, (mem_explicitLinearSet_iff m y).mp hy, rfl⟩))
  · intro hx
    rcases List.mem_cons.mp hx with hxm | hx
    · exact Finset.mem_insert.mpr (Or.inl hxm)
    · apply Finset.mem_insert_of_mem
      rcases List.mem_append.mp hx with hx | hx
      · apply Finset.mem_union_left
        exact (mem_explicitLinearSet_iff m x).mpr hx
      · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr
          ⟨y, (mem_explicitLinearSet_iff m y).mpr hy, rfl⟩

/-- The fast list minimum equals the semantic-facing `Finset` minimum. -/
lemma explicitCanonicalFast_eq (m : Nat) :
    explicitCanonicalFast m = explicitCanonical m := by
  apply le_antisymm
  · exact List.min_le_of_mem
      ((mem_explicitOrbitSet_iff m _).mp (Finset.min'_mem _ _))
  · exact Finset.min'_le _ _
      ((mem_explicitOrbitSet_iff m _).mpr (List.min_mem _))

/-- Minimum is independent of the chosen nonemptiness proof and of the
presentation of the underlying finite set. -/
lemma min'_congr {s t : Finset Nat} (hs : s.Nonempty) (ht : t.Nonempty)
    (h : s = t) : s.min' hs = t.min' ht := by
  subst t
  rfl

/-- Coefficient masks of all elements of the semantic affine orbit. -/
noncomputable def semanticOrbitSet (α : P4c (ZMod 2)) : Finset Nat :=
  Finset.univ.image (fun h : H4Paper => maskOfCoeff (actH4 h α))

/-- The semantic orbit contains the original coefficient vector. -/
lemma semanticOrbitSet_nonempty (α : P4c (ZMod 2)) :
    (semanticOrbitSet α).Nonempty := by
  refine ⟨maskOfCoeff α, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ?_⟩⟩
  exact congrArg maskOfCoeff (one_smul H4Paper α)

/-- Canonical semantic mask of a coefficient vector. -/
noncomputable def canonicalMask (α : P4c (ZMod 2)) : Nat :=
  (semanticOrbitSet α).min' (semanticOrbitSet_nonempty α)

/-- Multiplicativity of the affine action in its explicit `actH4` form. -/
lemma actH4_mul_apply (h k : H4Paper) (α : P4c (ZMod 2)) :
    actH4 (h * k) α = actH4 h (actH4 k α) := by
  exact mul_smul h k α

/-- The identity word permutation is the identity equivalence. -/
lemma g4IdxComp_one : g4IdxComp (1 : G4Paper) = 1 := by
  apply Equiv.ext
  intro k
  exact permIndex4_perm4Of k

/-- The computable word-permutation map respects inverses. -/
lemma g4IdxComp_inv (g : G4Paper) :
    g4IdxComp g⁻¹ = (g4IdxComp g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← g4IdxComp_mul, inv_mul_cancel]
  exact g4IdxComp_one

/-- The explicit bit permutation is exactly the semantic inverse linear
action on decoded masks. -/
lemma maskOfCoeff_actG4_inv (g : G4Paper) (m : Nat) :
    maskOfCoeff (actG4 g⁻¹ (maskCoeff m)) =
      permuteMask (g4IdxComp g) m := by
  apply maskOfBits24_congr
  intro j
  have hj : (g4IdxComp g⁻¹).symm j = g4IdxComp g j := by
    calc
      (g4IdxComp g⁻¹).symm j = ((g4IdxComp g)⁻¹).symm j := by
        rw [g4IdxComp_inv]
      _ = g4IdxComp g j := rfl
  simp only [maskOfCoeff, maskCoeff, permuteMask, actG4, hj]
  cases h : m.testBit ((g4IdxComp g) j).val <;>
    simp only [h, Bool.false_eq_true, ite_false, ite_true] <;> rfl

/-- Adding `s₄` complements all 24 coefficient bits over `F₂`. -/
lemma maskOfCoeff_add_s4 (α : P4c (ZMod 2)) :
    maskOfCoeff (α + s4Coeff (ZMod 2)) = complementMask (maskOfCoeff α) := by
  apply maskOfBits24_congr
  intro j
  simp only [maskOfCoeff, complementMask, maskOfBits24_testBit, Pi.add_apply,
    s4_apply]
  rcases zmod2_eq_zero_or_one (α j) with h | h
  · rw [h]
    rfl
  · rw [h]
    rfl

/-- The explicit and semantic orbit sets agree for every decoded mask. -/
lemma semanticOrbitSet_maskCoeff (m : Nat) :
    semanticOrbitSet (maskCoeff m) = explicitOrbitSet m := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨h, _hh, rfl⟩
    rcases h with ⟨g, ε⟩
    rcases C2_eq_one_or_swap ε with rfl | rfl
    · change maskOfCoeff (actG4 g (maskCoeff m) + transPow4 1) ∈ _
      rw [transPow4_one, add_zero]
      obtain ⟨i, hi⟩ := g4Enumeration.surjective g⁻¹
      have hval : maskOfCoeff (actG4 g (maskCoeff m)) =
          permuteMask (certificates i).τ m := by
        rw [← inv_inv g, ← hi, maskOfCoeff_actG4_inv, certificate_tau]
      rw [hval]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · change maskOfCoeff (actG4 g (maskCoeff m) +
        transPow4 (Equiv.swap (0 : Fin 2) 1)) ∈ _
      rw [transPow4_swap, maskOfCoeff_add_s4]
      obtain ⟨i, hi⟩ := g4Enumeration.surjective g⁻¹
      have hval : maskOfCoeff (actG4 g (maskCoeff m)) =
          permuteMask (certificates i).τ m := by
        rw [← inv_inv g, ← hi, maskOfCoeff_actG4_inv, certificate_tau]
      rw [hval]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨permuteMask (certificates i).τ m,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩
  · intro hx
    rcases Finset.mem_insert.mp hx with hxm | hx
    · rw [hxm]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _,
        congrArg maskOfCoeff (one_smul H4Paper (maskCoeff m))⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_image.mp hx with ⟨i, _hi, rfl⟩
        refine Finset.mem_image.mpr ⟨((g4OfIndex i)⁻¹, 1), Finset.mem_univ _, ?_⟩
        change maskOfCoeff (actG4 (g4OfIndex i)⁻¹ (maskCoeff m) +
          transPow4 1) = permuteMask (certificates i).τ m
        rw [transPow4_one, add_zero, maskOfCoeff_actG4_inv, certificate_tau]
      · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨i, _hi, rfl⟩
        refine Finset.mem_image.mpr
          ⟨((g4OfIndex i)⁻¹, Equiv.swap (0 : Fin 2) 1), Finset.mem_univ _, ?_⟩
        change maskOfCoeff (actG4 (g4OfIndex i)⁻¹ (maskCoeff m) +
          transPow4 (Equiv.swap (0 : Fin 2) 1)) =
            complementMask (permuteMask (certificates i).τ m)
        rw [transPow4_swap, maskOfCoeff_add_s4, maskOfCoeff_actG4_inv,
          certificate_tau]

/-- The semantic minimum is computed by the explicit orbit minimum. -/
lemma canonicalMask_maskCoeff (m : Nat) :
    canonicalMask (maskCoeff m) = explicitCanonical m := by
  unfold canonicalMask explicitCanonical
  apply min'_congr
  exact semanticOrbitSet_maskCoeff m

/-- Left affine translation permutes the semantic orbit set. -/
lemma semanticOrbitSet_actH4 (g : H4Paper) (α : P4c (ZMod 2)) :
    semanticOrbitSet (actH4 g α) = semanticOrbitSet α := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨h, _hh, rfl⟩
    refine Finset.mem_image.mpr ⟨h * g, Finset.mem_univ _, ?_⟩
    exact congrArg maskOfCoeff (actH4_mul_apply h g α)
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨h, _hh, rfl⟩
    refine Finset.mem_image.mpr ⟨h * g⁻¹, Finset.mem_univ _, ?_⟩
    apply congrArg maskOfCoeff
    calc
      actH4 (h * g⁻¹) (actH4 g α) = actH4 ((h * g⁻¹) * g) α :=
        (actH4_mul_apply (h * g⁻¹) g α).symm
      _ = actH4 h α := by
        have hgrp : (h * g⁻¹) * g = h := by group
        rw [hgrp]

/-- The semantic minimum is invariant under every affine symmetry. -/
lemma canonicalMask_actH4 (g : H4Paper) (α : P4c (ZMod 2)) :
    canonicalMask (actH4 g α) = canonicalMask α := by
  unfold canonicalMask
  apply min'_congr
  exact semanticOrbitSet_actH4 g α

/-- Equal corrected quotient classes have equal semantic minima. -/
lemma canonicalMask_eq_of_quotient_eq {α β : P4c (ZMod 2)}
    (h : Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) α =
      Quotient.mk (g4OrbitSetoidPaper (ZMod 2)) β) :
    canonicalMask α = canonicalMask β := by
  have hrel : Relation.EqvGen (g4StepPaper (ZMod 2)) α β := Quotient.exact h
  rcases MulAction.mem_orbit_iff.mp (eqvGen_imp_orbit hrel) with ⟨g, hg⟩
  change actH4 g β = α at hg
  rw [← hg]
  exact canonicalMask_actH4 g β

end Zpd.FzpdM2.F2TraceZero
