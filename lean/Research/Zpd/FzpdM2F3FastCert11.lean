import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 12. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 12. -/
def extraData_11 : Fin 18 → Trip3 := ![![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 2, 1, 0], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![2, 2, 1, 0], ![1, 0, 0, 0], ![2, 1, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![1, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![1, 1, 1, 0], ![1, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 2, 0, 1], ![1, 1, 0, 0], ![0, 0, 1, 0]], ![![1, 1, 0, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 1, 0], ![0, 1, 0, 0]], ![![2, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_11 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨19, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_11 : Fin 18 → Fin 18 → Nat := ![![0, 0, 1, 2, 2, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 1, 2, 0, 0, 0, 2, 0, 2, 2, 1, 0, 0, 0, 0, 0, 2], ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 0, 0, 0, 0, 0, 1], ![0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 2, 0, 0, 0, 2, 1, 2, 2, 1, 0, 0, 2, 0, 1, 2], ![0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 2, 1, 2, 2, 2, 0], ![0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 2, 0], ![0, 0, 2, 1, 1, 0, 0, 1, 2, 1, 1, 2, 1, 0, 1, 0, 1, 1], ![0, 1, 1, 2, 0, 0, 1, 0, 2, 1, 1, 2, 0, 0, 0, 1, 1, 0], ![1, 0, 1, 2, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 2, 0, 0, 2, 1, 2, 1, 1, 2, 0, 0, 0, 0, 1, 1], ![0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_11 : Fin 18 → Fin 18 → Nat := ![![0, 2, 1, 0, 2, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0], ![2, 0, 0, 1, 0, 0, 2, 1, 0, 2, 0, 1, 0, 1, 1, 0, 2, 0], ![0, 2, 2, 2, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 0], ![2, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0], ![0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 2, 0], ![0, 1, 1, 0, 0, 2, 0, 2, 0, 2, 1, 0, 0, 0, 1, 0, 2, 1], ![0, 2, 1, 2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 1, 0, 1, 0], ![1, 2, 2, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0], ![1, 0, 1, 2, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 1, 0, 0, 2, 1, 0, 0, 2, 0, 0, 0, 2, 0, 1, 0], ![0, 0, 1, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2]]

/-- Compact certificate bundle for representative 12. -/
def cert_11 : CompactCert where
  αcode := ![0, 0, 1, 0, 2, 1]
  extraData := extraData_11
  rowSel := rowSel_11
  qTable := qTable_11
  leftTable := leftTable_11
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 2
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 12 are zeros of its form. -/
lemma extraZeroCheck_11 : extraZeroCheck cert_11.αcode cert_11.extraData = true := by rfl

/-- The selected quotient pairing of representative 12 matches `qTable`. -/
lemma quotCheck_11 : quotCheck cert_11.extraData cert_11.rowSel cert_11.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 12. -/
lemma leftCheck_11 : matrixLeftCheck3 cert_11.leftTable cert_11.qTable = true := by rfl

/-- Positivity of representative 12. -/
lemma positive_cert_11 : IsFZPD3 (αof cert_11.αcode) :=
  cert_11.isFZPD3 extraZeroCheck_11 quotCheck_11 leftCheck_11

#print axioms Zpd.FzpdM2.Char3Cert.cert_11
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_11
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_11
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_11
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_11

end Zpd.FzpdM2.Char3Cert
