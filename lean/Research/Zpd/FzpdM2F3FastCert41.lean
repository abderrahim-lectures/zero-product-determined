import Research.Zpd.FzpdM2F3FastRank

/-! Compact F3 census certificate for rank-four representative 49. -/

open scoped BigOperators
open Matrix Module

namespace Zpd.FzpdM2.Char3Cert

/-- The 18 additional zero triples for representative 49. -/
def extraData_41 : Fin 18 → Trip3 := ![![![1, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 1, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]], ![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0]], ![![2, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 1, 0]], ![![1, 0, 1, 0], ![1, 0, 0, 0], ![1, 0, 1, 0]], ![![0, 1, 1, 0], ![1, 0, 0, 0], ![0, 1, 1, 0]], ![![0, 0, 1, 0], ![1, 0, 0, 0], ![2, 0, 0, 1]], ![![0, 1, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 1]], ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], ![![1, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 1, 0]], ![![2, 1, 0, 1], ![1, 1, 0, 0], ![2, 0, 1, 0]], ![![2, 2, 0, 1], ![2, 1, 0, 0], ![1, 0, 1, 0]], ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0]], ![![1, 1, 0, 0], ![0, 0, 1, 0], ![1, 1, 0, 0]], ![![1, 0, 1, 0], ![1, 0, 1, 0], ![2, 1, 0, 0]], ![![2, 0, 1, 0], ![2, 0, 1, 0], ![1, 1, 0, 0]], ![![2, 0, 0, 1], ![0, 0, 0, 1], ![0, 1, 0, 0]]]

/-- The 18 selected quotient functional rows. -/
def rowSel_41 : Fin 18 → Fin 22 := ![⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩, ⟨13, by norm_num⟩, ⟨15, by norm_num⟩, ⟨18, by norm_num⟩, ⟨20, by norm_num⟩, ⟨21, by norm_num⟩]

/-- The 18-by-18 quotient pairing table. -/
def qTable_41 : Fin 18 → Fin 18 → Nat := ![![0, 0, 1, 1, 2, 0, 0, 0, 2, 0, 2, 0, 0, 1, 1, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 2, 1, 2, 0, 1, 1, 1, 1], ![1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 2, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 2, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 1, 2, 0, 0, 1, 1, 1], ![1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 1, 0], ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 2, 0, 1, 0, 0, 0], ![0, 0, 2, 2, 1, 0, 0, 0, 1, 0, 1, 1, 2, 0, 0, 2, 2, 2], ![0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0], ![0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0], ![0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 2, 2], ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 2, 1, 0, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 0], ![1, 0, 0, 0, 1, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 1, 2, 0]]

/-- The encoded left inverse of the quotient pairing. -/
def leftTable_41 : Fin 18 → Fin 18 → Nat := ![![0, 0, 2, 1, 0, 2, 0, 2, 1, 1, 0, 0, 1, 0, 0, 2, 0, 1], ![0, 1, 2, 2, 1, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2], ![2, 1, 2, 2, 1, 2, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 2], ![2, 2, 1, 1, 0, 1, 0, 0, 2, 0, 1, 0, 2, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 1, 0, 0], ![0, 0, 1, 1, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 2, 1, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 1], ![0, 2, 1, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], ![0, 0, 0, 2, 1, 1, 0, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 2], ![0, 2, 1, 0, 0, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0], ![1, 0, 2, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 1, 0], ![2, 0, 0, 2, 0, 2, 0, 0, 2, 1, 2, 0, 0, 0, 0, 0, 1, 0], ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 2, 0, 0, 1, 0]]

/-- Compact certificate bundle for representative 49. -/
def cert_41 : CompactCert where
  αcode := ![1, 1, 2, 1, 2, 2]
  extraData := extraData_41
  rowSel := rowSel_41
  qTable := qTable_41
  leftTable := leftTable_41
  hne := by
    -- Inspect the first nonzero coefficient of the representative.
    intro h
    have hk := congrFun h 0
    norm_num [αof] at hk
  hT := by
    -- Kernel reduction checks that not both trace sums vanish.
    refine of_decide_eq_false ?_
    rfl

/-- The 18 extra triples of representative 49 are zeros of its form. -/
lemma extraZeroCheck_41 : extraZeroCheck cert_41.αcode cert_41.extraData = true := by rfl

/-- The selected quotient pairing of representative 49 matches `qTable`. -/
lemma quotCheck_41 : quotCheck cert_41.extraData cert_41.rowSel cert_41.qTable = true := by rfl

/-- `leftTable` is a left inverse of the quotient pairing of representative 49. -/
lemma leftCheck_41 : matrixLeftCheck3 cert_41.leftTable cert_41.qTable = true := by rfl

/-- Positivity of representative 49. -/
lemma positive_cert_41 : IsFZPD3 (αof cert_41.αcode) :=
  cert_41.isFZPD3 extraZeroCheck_41 quotCheck_41 leftCheck_41

#print axioms Zpd.FzpdM2.Char3Cert.cert_41
#print axioms Zpd.FzpdM2.Char3Cert.extraZeroCheck_41
#print axioms Zpd.FzpdM2.Char3Cert.quotCheck_41
#print axioms Zpd.FzpdM2.Char3Cert.leftCheck_41
#print axioms Zpd.FzpdM2.Char3Cert.positive_cert_41

end Zpd.FzpdM2.Char3Cert
