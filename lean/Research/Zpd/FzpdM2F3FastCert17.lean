import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 21. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 21. -/
def extraData_17 : Fin 18 → Trip3 := ![![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 1]], ![![2, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![1, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![2, 1, 0, 0], ![0, 1, 0, 0], ![1, 0, 1, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]], ![![0, 0, 2, 1], ![0, 1, 0, 0], ![0, 1, 0, 1]], ![![1, 2, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0]], ![![2, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![2, 1, 0, 0], ![1, 0, 1, 0], ![2, 2, 1, 0]], ![![0, 1, 0, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_17 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨17, by norm_num⟩, ⟨18, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_17 : Fin 18 → Fin 18 → Nat := ![![0, 0, 2, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 2, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 0, 2, 0, 2, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 1, 1, 1, 0, 2, 0], ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 2, 0, 1, 1, 2, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 2], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 2, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0], ![0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_17 : Fin 18 → Fin 18 → Nat := ![![0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 1, 0, 0, 1, 1, 0, 2, 1, 0, 1, 2, 0, 0, 0, 0, 2], ![0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 2, 0, 1], ![1, 0, 2, 0, 0, 2, 2, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 2, 2, 0, 0, 1, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 2, 1, 0, 2, 1, 1, 2, 0, 0, 0, 1, 0, 0, 0, 1, 1], ![1, 1, 2, 0, 0, 2, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 2, 1, 0, 0, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 1, 1], ![2, 0, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 2], ![0, 0, 1, 0, 0, 2, 1, 0, 2, 2, 1, 0, 2, 0, 0, 0, 0, 2], ![0, 0, 1, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 2, 1, 0, 0, 1]]

/-- Compact certificate bundle for representative 21. -/
def cert_17 : CompactCert where
  αcode := ![0, 1, 1, 0, 0, 2]
  extraData := extraData_17
  rowSel := rowSel_17
  qTable := qTable_17
  leftTable := leftTable_17
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 21 are zeros of its form. -/
lemma extraZeroCheck_17 : extraZeroCheck cert_17.αcode cert_17.extraData = true := by rfl

/-- The selected quotient pairing of representative 21 matches `qTable`. -/
lemma quotCheck_17 : quotCheck cert_17.extraData cert_17.rowSel cert_17.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 21. -/
lemma leftCheck_17 : matrixLeftCheck3 cert_17.leftTable cert_17.qTable = true := by rfl

/-- Positivity of representative 21. -/
lemma positive_cert_17 : IsFZPD3 (αof cert_17.αcode) :=
  cert_17.isFZPD3 extraZeroCheck_17 quotCheck_17 leftCheck_17

#print axioms Zpd.FzpdM2.Char3Cert.cert_17
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_17
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_17
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_17
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_17

end Zpd.FzpdM2.Char3Cert
