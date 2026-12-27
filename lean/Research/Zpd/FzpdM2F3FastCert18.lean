import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 22. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 22. -/
def extraData_18 : Fin 18 → Trip3 := ![![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 2, 1], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![2, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![1, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 1, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 0, 1], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 2, 1, 1], ![1, 1, 0, 0], ![0, 1, 1, 0]], ![![0, 1, 1, 0], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![2, 1, 2, 1], ![2, 1, 0, 0], ![0, 1, 1, 0]], ![![2, 0, 0, 1], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![0, 1, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![2, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 1, 0]], ![![0, 1, 1, 0], ![2, 0, 1, 0], ![1, 1, 0, 0]], ![![0, 1, 0, 1], ![1, 1, 1, 0], ![2, 1, 1, 0]], ![![2, 1, 0, 0], ![0, 0, 0, 1], ![1, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_18 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨18, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_18 : Fin 18 → Fin 18 → Nat := ![![0, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 1, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 1, 2, 0], ![0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, 0, 0, 1, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 2, 2, 0, 1, 2, 0, 1, 0, 0, 1, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 1, 0, 1, 2, 1, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 2, 0, 1, 0], ![0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 2, 2, 0, 1, 0, 2, 2], ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 0], ![0, 0, 0, 2, 0, 1, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 2, 0, 2, 1, 1, 0, 2, 2, 0, 1, 2, 2, 1, 2, 0, 2], ![0, 1, 0, 0, 1, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 0, 1, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_18 : Fin 18 → Fin 18 → Nat := ![![1, 0, 2, 2, 0, 2, 1, 2, 2, 2, 2, 1, 1, 0, 1, 2, 0, 2], ![2, 2, 2, 1, 0, 0, 2, 1, 1, 2, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 2, 1, 1, 0, 0, 0, 1, 2, 1, 1, 0, 2, 0, 1, 0, 2, 0], ![0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0, 0], ![1, 0, 2, 2, 0, 0, 1, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 2], ![1, 0, 2, 2, 2, 1, 0, 2, 1, 2, 2, 0, 1, 0, 0, 0, 0, 2], ![1, 0, 2, 0, 1, 2, 0, 0, 0, 2, 2, 0, 1, 2, 2, 2, 0, 2], ![2, 2, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 1], ![0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 2, 1, 0, 0, 2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 1], ![0, 2, 2, 0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 2, 2, 0, 1, 1, 2, 1, 2, 1, 0, 1, 0, 0, 0, 0, 2], ![2, 0, 1, 1, 0, 2, 2, 0, 1, 1, 1, 0, 2, 0, 0, 0, 0, 1], ![0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0], ![2, 0, 1, 1, 0, 2, 2, 2, 1, 1, 1, 0, 2, 0, 0, 0, 0, 1], ![0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], ![2, 2, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 2, 2, 0, 2, 0, 1]]

/-- Compact certificate bundle for representative 22. -/
def cert_18 : CompactCert where
  αcode := ![0, 1, 1, 0, 1, 1]
  extraData := extraData_18
  rowSel := rowSel_18
  qTable := qTable_18
  leftTable := leftTable_18
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 1
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 22 are zeros of its form. -/
lemma extraZeroCheck_18 : extraZeroCheck cert_18.αcode cert_18.extraData = true := by rfl

/-- The selected quotient pairing of representative 22 matches `qTable`. -/
lemma quotCheck_18 : quotCheck cert_18.extraData cert_18.rowSel cert_18.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 22. -/
lemma leftCheck_18 : matrixLeftCheck3 cert_18.leftTable cert_18.qTable = true := by rfl

/-- Positivity of representative 22. -/
lemma positive_cert_18 : IsFZPD3 (αof cert_18.αcode) :=
  cert_18.isFZPD3 extraZeroCheck_18 quotCheck_18 leftCheck_18

#print axioms Zpd.FzpdM2.Char3Cert.cert_18
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_18
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_18
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_18
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_18

end Zpd.FzpdM2.Char3Cert
