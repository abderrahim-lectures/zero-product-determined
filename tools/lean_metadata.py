"""Lean source paths, paper entry points and result classification."""
import re

SITE_URL = "https://abderrahim-lectures.github.io/zero-product-determined/"
REPOSITORY_URL = "https://github.com/abderrahim-lectures/zero-product-determined"
EXPECTED_MODULE_COUNT = 3024
P136_ENTRY_MODULES = [
    "F2BatchAssembly.lean", "F2UniversalCore.lean", "F2V0Neg0C3.lean",
    "F4LiftM6Transport.lean", "Support3CoverageGap.lean", "Support4ExampleOrbit.lean",
    "V0F4TransversalStatus.lean",
]
P139_ENTRY_MODULES = [
    "F2UniversalCoreMask7.lean", "F2TraceZeroCore81.lean", "F4LiftC3Transport.lean",
    "V0F3Neg068Count.lean", "V0F4Positive0Final.lean",
]
P141_ENTRY_MODULES = [
    "F2TraceZeroInterfaceAudit.lean", "SupportCoverageInterfaceAudit.lean",
    "V0F4Positive8Transport.lean", "F2CoreOrbitTransport.lean",
    "F4Lift1ETransport.lean", "WideLowerBound.lean",
    "V0F3NegativeOrbit.lean", "V0F3Neg000Count.lean", "V0F3Neg023Count3.lean",
    "V0F3Neg073Count4.lean", "Support4SecondOrbit.lean", "Support2Coverage.lean",
    "Support2O001Orbit.lean", "V0F3Neg000Audit.lean", "V0F3Neg023Audit.lean",
    "V0F3Neg073Audit.lean", "V0F3Neg073Count.lean",
]
LEAN_REF_RE = re.compile(r"(?:lean/Research/Zpd/)?([A-Za-z0-9_./-]+\.lean):([\w'.]+)")
DECL_RE = re.compile(
    r"^\s*(?:@\[.*\]\s+)?(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*"
    r"(?P<kind>theorem|lemma|def|abbrev|instance|example|structure|inductive|class|opaque|axiom|constant)\b"
    r"(?:\s+\([^)]*\))?\s*(?P<name>[\w'.]+)?"
)
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)\s*(?:--.*)?$")
EXTERNAL_IMPORTS = ("Mathlib", "TauCeti", "Init", "Lean")

PAPER_SHORT = {
    "zpd-char2-nonunital": "Characteristic-Two and Nonunital ZPD",
    "zpd-lie-h2": "Lie Algebras and Second Cohomology",
    "zpd-nonunital-matrix": "Nonunital Matrix Algebras",
    "zpd-minimal-nonunital": "Minimal Nonunital Counterexamples",
    "zpd-truncated-cycle": "Truncated Oriented Cycle Algebra",
    "zpd-nullstellensatz-m2": "Multilinear Nullstellensatz for M₂",
    "zpd-affine-rank-dim7": "Seven-Dimensional Affine Rank",
    "zpd-nullstellensatz-m3-d5": "Degree-Five Polynomials on M₃",
    "zpd-dim8-nonsplit": "Eight-Dimensional Non-Split ZPD",
    "zpd-fzpd-m2": "Low-Degree f-ZPD Forms on M₂",
    "zpd-affine-rank-a5": "Model Algebra A₅",
    "zpd-affine-rank-a4": "Model Algebras A₃ and A₄",
    "zpd-affine-rank-n11": "Nilpotent Algebra N₁₁",
    "zpd-balanced-tensor-ring": "Balanced Tensor Rings",
    "zpd-affine-rank-monomial": "Monomial Algebra Affine Rank",
    "zpd-nullstellensatz-m3-d4": "Degree-Four Polynomials on M₃",
    "zpd-infinite-unital": "Infinite-Dimensional Unital ZPD",
    "zpd-zad-modules": "Zero Action Determined Modules",
    "zpd-munn-algebras": "ZPD Munn Algebras",
    "zpd-connected-space": "Connected-Space Matrix Algebras",
}
PAPER_ENTRIES = {
    "zpd-char2-nonunital": ["PaperChar2", "JiaXiaoDivisionTrace"],
    "zpd-lie-h2": ["LieH2"],
    "zpd-nonunital-matrix": ["PaperNonunitalMatrix"],
    "zpd-minimal-nonunital": ["PaperMinimalNonunital", "MinimalNonunitalNoIdempotent", "MinimalNonunitalGeneralBoundsAssembly"],
    "zpd-truncated-cycle": ["PaperTruncatedCycle"],
    "zpd-affine-rank-dim7": ["PaperAffineRankDim7"],
    "zpd-nullstellensatz-m3-d5": ["PaperNullstellensatzM3Deg5"],
    "zpd-dim8-nonsplit": ["PaperDim8NonSplit"],
    "zpd-affine-rank-a5": ["PaperAffineRankA5"],
    "zpd-affine-rank-a4": ["PaperAffineRankA4"],
    "zpd-affine-rank-n11": ["PaperAffineRankN11"],
    "zpd-affine-rank-monomial": ["PaperAffineRankMonomial", "AffineRankMonomialMain", "AffineRankMonomialS1Paper"],
    "zpd-nullstellensatz-m3-d4": ["PaperNullstellensatzM3Deg4"],
    "zpd-infinite-unital": ["PaperInfiniteUnital"],
    "zpd-zad-modules": ["PaperZadModules"],
    "zpd-munn-algebras": ["PaperMunnAlgebras"],
    "zpd-connected-space": ["ConnectedSpaceSharp"],
}
BALANCED_V3 = [
    "BalancedTensorAbstract", "BalancedTensorAux", "BalancedTensorDecomp", "BalancedTensorPrimary",
    "BalancedTensorReduced", "BalancedTensorCriterion", "BalancedTensorCounterexamples", "BalancedTensorTpqr",
    "BalancedTensorGpk", "BalancedTensorInstantiate", "BalancedTensorTsrc", "BalancedTensorCommutator",
]
PAPER_ENTRIES["zpd-balanced-tensor-ring"] = ["PaperBalancedTensorRing", "BalancedTensorRingCensus"] + BALANCED_V3
PROGRAM_RESULTS = {
    ("proved", "bresar-idempotent-generation-criterion"),
    ("proved", "bresar-matrix-algebras"),
    ("proved", "lean-formalizations"),
    ("open", "open-zpd-a01-followup"),
    ("open", "open-zpd-a13-nullstellensatz"),
    ("open", "open-zpd-a09-affine-followup"),
    ("open", "open-zpd-a07-two-sided"),
    ("open", "open-zpd-remaining-register"),
}
PAPER_ADDITIONS = {
    "zpd-char2-nonunital": [("refuted", "char2-zjpd-zpd-separation"), ("refuted", "nonunital-zjpd-zpd-separation")],
    "zpd-lie-h2": [("refuted", "lie-zpd-h2-independence")],
    "zpd-nonunital-matrix": [("refuted", "nonunital-failure-certificate-correction"), ("refuted", "nonunital-matrix-and-ideal-failure")],
    "zpd-nullstellensatz-m2": [("refuted", "bbfi-theorem-4-5-direction-correction"), ("refuted", "block-embedding-nonunital")],
    "zpd-fzpd-m2": [("open", "open-zpd-a12-fzpd")],
    "zpd-affine-rank-a4": [("proved", "zpd-affine-rank-a3-a4")],
    "zpd-balanced-tensor-ring": [
        ("proved", "zpd-balanced-tensor-ring-reduced-torsion"),
        ("proved", "zpd-balanced-tensor-ring-tensor-commutators"),
        ("refuted", "reduced-p-primary-solution-nonuniqueness"),
        ("open", "open-zpd-a10-balanced-tensor"),
    ],
    "zpd-zad-modules": [("open", "open-zpd-a21-zad")],
    "zpd-munn-algebras": [("refuted", "munn-zpd-coefficient-failures"), ("open", "open-zpd-a08-munn")],
}
