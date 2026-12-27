import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 16. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 16. -/
def extraData_15 : Fin 18 → Trip3 := ![![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![2, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 1], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![1, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![2, 1, 1, 0], ![1, 1, 0, 0], ![1, 0, 0, 0]], ![![1, 1, 0, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 0, 1], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 1, 0, 0], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![2, 2, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![2, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_15 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨19, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_15 : Fin 18 → Fin 18 → Nat := ![![0, 0, 2, 0, 2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 2, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 1, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1], ![0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 2, 1, 1, 0, 1, 0, 2, 0, 2, 1, 2], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 2, 0, 1, 2, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0, 2, 0], ![0, 0, 1, 0, 1, 0, 0, 1, 2, 2, 1, 0, 1, 1, 1, 1, 1, 1], ![0, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 1, 0], ![1, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 1, 0], ![0, 0, 1, 1, 0, 0, 1, 1, 2, 1, 0, 2, 0, 0, 0, 2, 1, 1], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 1, 0], ![1, 0, 1, 0, 0, 0, 0, 1, 2, 0, 0, 2, 0, 0, 2, 2, 1, 1], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 0, 0, 0, 0, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_15 : Fin 18 → Fin 18 → Nat := ![![2, 0, 1, 0, 0, 2, 0, 2, 2, 0, 1, 0, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 2, 1, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 2, 0, 2, 1, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0], ![2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1, 0, 1, 2, 0, 2, 0, 1, 0, 0, 2, 0, 0], ![2, 1, 1, 2, 2, 2, 0, 2, 2, 0, 0, 1, 0, 1, 0, 0, 2, 0], ![2, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1], ![1, 2, 1, 2, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0], ![0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 2, 0, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 1, 2, 1, 1, 2, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 1, 2, 0, 1, 2, 2, 1, 0, 0, 0, 0, 0, 2, 0, 1, 0], ![1, 0, 2, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 2]]

/-- Compact certificate bundle for representative 16. -/
def cert_15 : CompactCert where
  αcode := ![0, 0, 1, 1, 2, 1]
  extraData := extraData_15
  rowSel := rowSel_15
  qTable := qTable_15
  leftTable := leftTable_15
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 2
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 16 are zeros of its form. -/
lemma extraZeroCheck_15 : extraZeroCheck cert_15.αcode cert_15.extraData = true := by rfl

/-- The selected quotient pairing of representative 16 matches `qTable`. -/
lemma quotCheck_15 : quotCheck cert_15.extraData cert_15.rowSel cert_15.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 16. -/
lemma leftCheck_15 : matrixLeftCheck3 cert_15.leftTable cert_15.qTable = true := by rfl

/-- Positivity of representative 16. -/
lemma positive_cert_15 : IsFZPD3 (αof cert_15.αcode) :=
  cert_15.isFZPD3 extraZeroCheck_15 quotCheck_15 leftCheck_15

#print axioms Zpd.FzpdM2.Char3Cert.cert_15
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_15
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_15
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_15
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_15

end Zpd.FzpdM2.Char3Cert
