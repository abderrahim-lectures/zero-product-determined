import Research.Zpd.PaperNullstellensatzM2FourCubeTemplateCheck

/-! # Consequences of the exact depth-three template census -/

namespace Zpd.PaperM2.FourCubeGeometry

/-- Freshness in a longer tail implies freshness in the first tail. -/
lemma codeFresh_of_append (a : TemplateCode) (l₁ l₂ : List TemplateCode)
    (h : codeFresh a (l₁ ++ l₂) = true) : codeFresh a l₁ = true := by
  cases a with
  | none => rfl
  | some c =>
      simp [codeFresh, List.contains_append, List.contains_eq_mem] at h ⊢
      exact h.1

/-- Validity of a concatenated code list implies validity of its prefix. -/
lemma validCodes_of_append {l₁ l₂ : List TemplateCode}
    (h : validCodes (l₁ ++ l₂) = true) : validCodes l₁ = true := by
  induction l₁ with
  | nil => rfl
  | cons a rest ih =>
      have hdata : codeFresh a (rest ++ l₂) = true ∧
          validCodes (rest ++ l₂) = true := by
        simpa only [List.cons_append, validCodes, Bool.and_eq_true] using h
      have hfresh : codeFresh a rest = true :=
        codeFresh_of_append a rest l₂ hdata.1
      have htail : validCodes rest = true := ih hdata.2
      simp only [List.cons_append, validCodes, Bool.and_eq_true]
      exact ⟨hfresh, htail⟩

/-- The exhaustive classification applied to one valid six-code template. -/
theorem coverCardSix_cases (a b c d e f : TemplateCode)
    (hvalid : validCodes [a,b,c,d,e,f] = true) :
    coverCardSix a b c d e f = 0 ∨ coverCardSix a b c d e f = 1 ∨
      coverCardSix a b c d e f = 2 ∨ coverCardSix a b c d e f = 4 ∨
      coverCardSix a b c d e f = 8 := by
  have hvalidFour : validCodes [a,b,c,d] = true := by
    apply validCodes_of_append (l₂ := [e,f])
    exact hvalid
  exact coverCardSix_cases_all a b c d hvalidFour e f hvalid

/-- A proper valid cover family contains at most four of the eight binary
transversals. -/
theorem coverCardSix_le_four (a b c d e f : TemplateCode)
    (hvalid : validCodes [a,b,c,d,e,f] = true)
    (hproper : ∃ x : Fin 3 → Bool, coverSix a b c d e f x = false) :
    coverCardSix a b c d e f ≤ 4 := by
  let S := Finset.univ.filter
    (fun x : Fin 3 → Bool => coverSix a b c d e f x = true)
  have hcardType : Fintype.card (Fin 3 → Bool) = 8 := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact rfl
  have hnotuniv : S ≠ Finset.univ := by
    intro heq
    obtain ⟨x,hx⟩ := hproper
    have hxmem : x ∈ S := by
      rw [heq]
      exact Finset.mem_univ x
    have hxtrue : coverSix a b c d e f x = true :=
      (Finset.mem_filter.mp hxmem).2
    rw [hxtrue] at hx
    cases hx
  have hneEight : coverCardSix a b c d e f ≠ 8 := by
    intro hcard
    apply hnotuniv
    apply Finset.eq_univ_of_card
    change coverCardSix a b c d e f = Fintype.card (Fin 3 → Bool)
    rw [hcard, hcardType]
  rcases coverCardSix_cases a b c d e f hvalid with h | h | h | h | h
  · omega; done
  · omega; done
  · omega; done
  · omega; done
  · exact (hneEight h).elim

end Zpd.PaperM2.FourCubeGeometry
