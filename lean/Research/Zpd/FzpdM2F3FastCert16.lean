import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 19. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 19. -/
def extraData_16 : Fin 18 → Trip3 := ![![![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![2, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![1, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 1, 0], ![1, 1, 0, 0], ![1, 1, 0, 0]], ![![1, 1, 0, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 1, 0, 0], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0]], ![![1, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_16 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨19, by norm_num⟩, ⟨21, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_16 : Fin 18 → Fin 18 → Nat := ![![0, 0, 0, 1, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2], ![0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 2, 2, 1, 0, 1, 0, 0, 0, 0, 2, 2, 2], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 2, 0, 0, 2, 2, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 1, 0, 1, 1, 2, 0, 2, 1, 1, 0, 0, 1, 1, 1], ![0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 2, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 2, 0, 0, 1, 1, 2, 0, 0, 0, 0, 2, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 2, 2, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 0, 0, 0, 2, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_16 : Fin 18 → Fin 18 → Nat := ![![0, 0, 2, 1, 0, 0, 1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 2], ![0, 2, 2, 1, 0, 0, 1, 0, 0, 2, 1, 0, 2, 0, 0, 1, 0, 0], ![1, 0, 2, 2, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 1, 1, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0], ![0, 2, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 2, 1, 0, 2, 1, 0, 0, 2, 0, 0, 2, 0, 0, 1, 0, 0], ![0, 0, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 2, 0]]

/-- Compact certificate bundle for representative 19. -/
def cert_16 : CompactCert where
  αcode := ![0, 0, 1, 2, 2, 1]
  extraData := extraData_16
  rowSel := rowSel_16
  qTable := qTable_16
  leftTable := leftTable_16
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 2
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 19 are zeros of its form. -/
lemma extraZeroCheck_16 : extraZeroCheck cert_16.αcode cert_16.extraData = true := by rfl

/-- The selected quotient pairing of representative 19 matches `qTable`. -/
lemma quotCheck_16 : quotCheck cert_16.extraData cert_16.rowSel cert_16.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 19. -/
lemma leftCheck_16 : matrixLeftCheck3 cert_16.leftTable cert_16.qTable = true := by rfl

/-- Positivity of representative 19. -/
lemma positive_cert_16 : IsFZPD3 (αof cert_16.αcode) :=
  cert_16.isFZPD3 extraZeroCheck_16 quotCheck_16 leftCheck_16

#print axioms Zpd.FzpdM2.Char3Cert.cert_16
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_16
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_16
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_16
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_16

end Zpd.FzpdM2.Char3Cert
