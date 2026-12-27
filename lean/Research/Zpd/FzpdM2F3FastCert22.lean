import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 26. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 26. -/
def extraData_22 : Fin 18 → Trip3 := ![![![2, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 2, 0, 1], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![2, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![0, 2, 1, 0], ![1, 0, 0, 0], ![0, 1, 1, 0]], ![![2, 1, 1, 0], ![1, 0, 0, 0], ![1, 1, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![2, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![2, 1, 1, 0], ![0, 1, 0, 0], ![1, 0, 1, 0]], ![![2, 1, 0, 1], ![0, 1, 0, 0], ![1, 0, 1, 0]], ![![0, 2, 1, 0], ![0, 1, 0, 0], ![0, 1, 1, 0]], ![![2, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![2, 1, 1, 0], ![0, 0, 1, 0], ![1, 1, 0, 0]], ![![0, 2, 1, 0], ![0, 0, 1, 0], ![0, 1, 1, 0]], ![![0, 2, 1, 0], ![0, 1, 1, 0], ![1, 0, 0, 0]], ![![2, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_22 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_22 : Fin 18 → Fin 18 → Nat := ![![2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 0, 1], ![2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 0, 1], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 1, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 2, 1, 0, 2, 1, 0, 2, 0], ![2, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 1, 2, 0, 0], ![0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 2, 0, 0, 1, 0, 2, 0], ![1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2], ![2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 2, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 2, 2, 0, 0, 0, 1, 2, 1, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 0, 2, 0], ![2, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2], ![0, 0, 2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_22 : Fin 18 → Fin 18 → Nat := ![![2, 2, 0, 2, 2, 1, 0, 0, 2, 2, 2, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0], ![2, 2, 0, 2, 0, 1, 0, 0, 2, 2, 1, 1, 2, 0, 1, 2, 0, 1], ![0, 0, 0, 1, 0, 2, 0, 0, 2, 1, 1, 0, 2, 0, 2, 0, 2, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 2, 0, 0, 1, 1, 0, 0, 1, 0, 2, 0, 0, 2], ![0, 2, 0, 0, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 2, 0, 1], ![0, 2, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 1, 0, 2, 1, 0, 2], ![0, 0, 0, 1, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0], ![0, 0, 2, 0, 0, 2, 0, 2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 2], ![0, 0, 1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 2, 0, 2, 2, 0, 1], ![2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 1, 0, 0, 1, 0, 2], ![0, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 2], ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 1, 1, 2, 0, 0, 2, 0, 1]]

/-- Compact certificate bundle for representative 26. -/
def cert_22 : CompactCert where
  αcode := ![0, 1, 1, 1, 1, 0]
  extraData := extraData_22
  rowSel := rowSel_22
  qTable := qTable_22
  leftTable := leftTable_22
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 26 are zeros of its form. -/
lemma extraZeroCheck_22 : extraZeroCheck cert_22.αcode cert_22.extraData = true := by rfl

/-- The selected quotient pairing of representative 26 matches `qTable`. -/
lemma quotCheck_22 : quotCheck cert_22.extraData cert_22.rowSel cert_22.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 26. -/
lemma leftCheck_22 : matrixLeftCheck3 cert_22.leftTable cert_22.qTable = true := by rfl

/-- Positivity of representative 26. -/
lemma positive_cert_22 : IsFZPD3 (αof cert_22.αcode) :=
  cert_22.isFZPD3 extraZeroCheck_22 quotCheck_22 leftCheck_22

#print axioms Zpd.FzpdM2.Char3Cert.cert_22
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_22
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_22
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_22
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_22

end Zpd.FzpdM2.Char3Cert
