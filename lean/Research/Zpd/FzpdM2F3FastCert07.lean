import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 8. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 8. -/
def extraData_7 : Fin 18 → Trip3 := ![![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 2, 1, 0], ![1, 0, 0, 0], ![0, 1, 1, 0]], ![![2, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![2, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 1, 1]], ![![2, 1, 1, 0], ![1, 0, 0, 0], ![1, 1, 1, 1]], ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![0, 1, 0, 0], ![1, 0, 1, 0]], ![![2, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 1]], ![![2, 0, 1, 0], ![1, 1, 0, 0], ![1, 1, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![2, 0, 0, 1], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![0, 0, 2, 1], ![1, 0, 1, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 0], ![0, 1, 1, 0], ![0, 2, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_7 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_7 : Fin 18 → Fin 18 → Nat := ![![0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 0, 2, 0, 2, 2, 1, 2, 0, 1, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 1, 0, 2, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0], ![0, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 2, 0, 2, 0, 0, 1], ![1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 2, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_7 : Fin 18 → Fin 18 → Nat := ![![0, 1, 1, 2, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1], ![2, 2, 0, 1, 0, 0, 0, 1, 0, 2, 2, 1, 0, 2, 1, 2, 0, 2], ![2, 2, 2, 2, 0, 2, 0, 2, 0, 1, 2, 0, 1, 0, 2, 0, 2, 1], ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 2, 2, 2, 2, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 2, 2, 2, 0, 0, 0, 1, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0], ![1, 0, 1, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 1, 0, 0, 1], ![0, 2, 1, 0, 0, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 1, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 1, 2, 0, 2, 0, 1, 1, 1, 1, 0, 0, 0, 2, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 1, 2, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 2]]

/-- Compact certificate bundle for representative 8. -/
def cert_7 : CompactCert where
  αcode := ![0, 0, 1, 0, 1, 0]
  extraData := extraData_7
  rowSel := rowSel_7
  qTable := qTable_7
  leftTable := leftTable_7
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 2
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 8 are zeros of its form. -/
lemma extraZeroCheck_7 : extraZeroCheck cert_7.αcode cert_7.extraData = true := by rfl

/-- The selected quotient pairing of representative 8 matches `qTable`. -/
lemma quotCheck_7 : quotCheck cert_7.extraData cert_7.rowSel cert_7.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 8. -/
lemma leftCheck_7 : matrixLeftCheck3 cert_7.leftTable cert_7.qTable = true := by rfl

/-- Positivity of representative 8. -/
lemma positive_cert_7 : IsFZPD3 (αof cert_7.αcode) :=
  cert_7.isFZPD3 extraZeroCheck_7 quotCheck_7 leftCheck_7

#print axioms Zpd.FzpdM2.Char3Cert.cert_7
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_7
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_7
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_7
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_7

end Zpd.FzpdM2.Char3Cert
