import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 11. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 11. -/
def extraData_10 : Fin 18 → Trip3 := ![![![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 1, 1, 0], ![1, 0, 0, 0], ![0, 1, 1, 0]], ![![2, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![2, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 1, 1]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![0, 1, 0, 0], ![1, 0, 1, 0]], ![![0, 0, 1, 0], ![1, 1, 0, 0], ![1, 1, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 1, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 0], ![0, 1, 1, 0], ![0, 1, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_10 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩, ⟨21, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_10 : Fin 18 → Fin 18 → Nat := ![![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2], ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1, 2, 1, 0, 2, 0, 0, 2], ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 1, 1, 2, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 0, 0, 2, 0, 1, 0, 0, 1], ![0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 2, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_10 : Fin 18 → Fin 18 → Nat := ![![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2], ![0, 1, 1, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 1, 0, 2], ![2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 1, 0, 2, 0, 2, 0, 1, 0], ![2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 1, 0], ![0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 1, 0], ![0, 0, 1, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 2], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 0], ![0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 2, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![2, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 1, 0]]

/-- Compact certificate bundle for representative 11. -/
def cert_10 : CompactCert where
  αcode := ![0, 0, 1, 0, 2, 0]
  extraData := extraData_10
  rowSel := rowSel_10
  qTable := qTable_10
  leftTable := leftTable_10
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 2
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 11 are zeros of its form. -/
lemma extraZeroCheck_10 : extraZeroCheck cert_10.αcode cert_10.extraData = true := by rfl

/-- The selected quotient pairing of representative 11 matches `qTable`. -/
lemma quotCheck_10 : quotCheck cert_10.extraData cert_10.rowSel cert_10.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 11. -/
lemma leftCheck_10 : matrixLeftCheck3 cert_10.leftTable cert_10.qTable = true := by rfl

/-- Positivity of representative 11. -/
lemma positive_cert_10 : IsFZPD3 (αof cert_10.αcode) :=
  cert_10.isFZPD3 extraZeroCheck_10 quotCheck_10 leftCheck_10

#print axioms Zpd.FzpdM2.Char3Cert.cert_10
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_10
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_10
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_10
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_10

end Zpd.FzpdM2.Char3Cert
