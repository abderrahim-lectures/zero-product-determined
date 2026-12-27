import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 3. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 3. -/
def extraData_3 : Fin 18 → Trip3 := ![![![0, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![2, 0, 1, 0], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![0, 2, 0, 1], ![1, 0, 0, 0], ![1, 1, 0, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]], ![![2, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 1, 1]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![2, 0, 1, 0], ![0, 1, 0, 0], ![1, 1, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![0, 2, 1, 0], ![0, 1, 0, 0], ![0, 1, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]], ![![2, 0, 1, 0], ![0, 0, 1, 0], ![1, 1, 0, 0]], ![![0, 2, 1, 0], ![0, 0, 1, 0], ![0, 1, 1, 0]], ![![2, 1, 0, 0], ![0, 1, 1, 0], ![1, 0, 1, 0]], ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_3 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨14, by norm_num⟩, ⟨15, by norm_num⟩, ⟨16, by norm_num⟩, ⟨20, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_3 : Fin 18 → Fin 18 → Nat := ![![0, 1, 2, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 1, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0], ![0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 2, 0, 0, 0], ![0, 1, 2, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 2, 1, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 1, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 2, 1, 0], ![0, 2, 1, 0, 0, 0, 2, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 0], ![1, 0, 1, 0, 0, 1, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 0], ![0, 2, 1, 2, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0], ![0, 1, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], ![1, 2, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 1]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_3 : Fin 18 → Fin 18 → Nat := ![![2, 1, 0, 1, 2, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 1, 1], ![1, 1, 0, 2, 1, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 2, 0, 0, 0, 0, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 0, 1, 1, 0, 1, 2, 1, 0, 0, 2, 2, 2], ![2, 2, 0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0], ![1, 2, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], ![1, 2, 0, 0, 1, 0, 1, 2, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0], ![1, 0, 1, 2, 1, 0, 0, 1, 2, 1, 1, 1, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 1, 2, 0, 1, 1, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 1]]

/-- Compact certificate bundle for representative 3. -/
def cert_3 : CompactCert where
  αcode := ![0, 0, 0, 1, 1, 0]
  extraData := extraData_3
  rowSel := rowSel_3
  qTable := qTable_3
  leftTable := leftTable_3
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 3
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 3 are zeros of its form. -/
lemma extraZeroCheck_3 : extraZeroCheck cert_3.αcode cert_3.extraData = true := by rfl

/-- The selected quotient pairing of representative 3 matches `qTable`. -/
lemma quotCheck_3 : quotCheck cert_3.extraData cert_3.rowSel cert_3.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 3. -/
lemma leftCheck_3 : matrixLeftCheck3 cert_3.leftTable cert_3.qTable = true := by rfl

/-- Positivity of representative 3. -/
lemma positive_cert_3 : IsFZPD3 (αof cert_3.αcode) :=
  cert_3.isFZPD3 extraZeroCheck_3 quotCheck_3 leftCheck_3

#print axioms Zpd.FzpdM2.Char3Cert.cert_3
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_3
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_3
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_3
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_3

end Zpd.FzpdM2.Char3Cert
