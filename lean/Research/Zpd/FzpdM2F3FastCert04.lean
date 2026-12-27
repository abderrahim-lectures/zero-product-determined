import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 4. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 4. -/
def extraData_4 : Fin 18 → Trip3 := ![![![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 1, 0, 1], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]], ![![1, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 1, 1]], ![![2, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![2, 0, 1, 0], ![1, 1, 0, 0], ![1, 1, 0, 0]], ![![1, 2, 1, 0], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![0, 2, 0, 1], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![1, 0, 1, 0], ![2, 1, 0, 0], ![2, 1, 0, 0]], ![![0, 1, 0, 1], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![1, 0, 0, 1], ![0, 0, 1, 0], ![1, 0, 0, 1]], ![![1, 0, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![2, 2, 0, 1], ![1, 0, 1, 0], ![0, 1, 1, 0]], ![![2, 0, 1, 0], ![2, 0, 1, 0], ![1, 1, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_4 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨20, by norm_num⟩, ⟨21, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_4 : Fin 18 → Fin 18 → Nat := ![![0, 0, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 0, 1, 1, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 2, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 2, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 2, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 2, 0, 1, 0, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 0, 1, 1, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0], ![0, 0, 2, 0, 0, 0, 1, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 0], ![0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0], ![0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0], ![0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 2, 1, 2, 0], ![0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0], ![0, 1, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 1, 0, 2, 1, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 0, 1, 0, 2, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_4 : Fin 18 → Fin 18 → Nat := ![![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 2, 1, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 1, 1, 2], ![0, 1, 0, 0, 0, 2, 1, 1, 2, 2, 0, 1, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 1], ![2, 2, 0, 2, 0, 2, 2, 0, 2, 2, 1, 0, 1, 0, 0, 2, 2, 2], ![0, 0, 0, 2, 2, 2, 2, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 2], ![2, 0, 0, 2, 0, 2, 1, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 0, 0, 2], ![0, 1, 1, 2, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0], ![0, 1, 2, 1, 0, 2, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 2, 0, 1, 2, 0, 2, 2, 0, 2, 0, 1, 0, 1, 1, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 0, 2, 0, 0, 0, 2, 2, 0, 1, 0, 1, 1, 0, 0, 2], ![0, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 1, 2, 2, 1, 0, 1, 2, 2, 0, 1, 0, 1, 1, 0, 0, 0], ![2, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 1, 0]]

/-- Compact certificate bundle for representative 4. -/
def cert_4 : CompactCert where
  αcode := ![0, 0, 0, 1, 1, 1]
  extraData := extraData_4
  rowSel := rowSel_4
  qTable := qTable_4
  leftTable := leftTable_4
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 3
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 4 are zeros of its form. -/
lemma extraZeroCheck_4 : extraZeroCheck cert_4.αcode cert_4.extraData = true := by rfl

/-- The selected quotient pairing of representative 4 matches `qTable`. -/
lemma quotCheck_4 : quotCheck cert_4.extraData cert_4.rowSel cert_4.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 4. -/
lemma leftCheck_4 : matrixLeftCheck3 cert_4.leftTable cert_4.qTable = true := by rfl

/-- Positivity of representative 4. -/
lemma positive_cert_4 : IsFZPD3 (αof cert_4.αcode) :=
  cert_4.isFZPD3 extraZeroCheck_4 quotCheck_4 leftCheck_4

#print axioms Zpd.FzpdM2.Char3Cert.cert_4
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_4
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_4
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_4
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_4

end Zpd.FzpdM2.Char3Cert
