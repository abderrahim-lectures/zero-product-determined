"""Render the programme home page."""
import html
import json
import re

from site_assets import CSS, PDF_JS, THEME_JS
from site_data import (BIBTEX, CONJECTURES, DEFS, FORMALIZATION, IDEA, META_DESC,
                       PAPERS, REFERENCES, REPO, SIMPLE_OPEN, SIMPLE_PROVED,
                       SIMPLE_REFUTED, SITE_URL, SUBTITLE, TIMELINE, TITLE, TRIAL_LOG)
from site_render import esc, plain_text, render_mixed, result_list, table


def home_page_html(cache, proof_mappings):
    n_papers = len(list((REPO / "paper").glob("**/*.tex")))
    n_lean = len(list((REPO / "lean" / "Research").glob("**/*.lean")))
    n_formalized = sum(1 for s, _ in FORMALIZATION.values() if s == "complete")
    def lis(items):
        return "".join(f"<li>{render_mixed(t, cache)}</li>" for t in items)

    timeline_html = "".join(
        f'<li><div class="tl-head"><span class="tl-date">{esc(date)}</span>'
        f'<span class="tl-title">{render_mixed(title, cache)}</span></div>'
        f'<div class="tl-text">{render_mixed(text, cache)}</div></li>'
        for date, title, text in TIMELINE
    )

    defs_html = table(["Symbol", "Meaning"], [(render_mixed(a, cache), render_mixed(b, cache)) for a, b in DEFS], cls="tbl defs")
    paper_items = []
    for title, axurl, pdf in PAPERS:
        slug = re.sub(r"-v\d+\.pdf$", "", pdf)
        links = []
        if axurl: links.append(f'<a href="{esc(axurl)}" target="_blank" rel="noopener">alphaXiv</a>')
        links.append(f'<a class="pdf-link" href="pdf/{esc(pdf)}" data-pdf="pdf/{esc(pdf)}" data-title="{esc(plain_text(title))}" aria-label="Open PDF: {esc(plain_text(title))}">PDF</a>')
        links.append(f'<a class="lean-code-link" href="code/{slug}/" aria-label="Read Lean code: {esc(plain_text(title))}">Lean code</a>')
        state, status = FORMALIZATION.get(slug, ("partial", "not recorded"))
        paper_items.append(f'<li><strong>{render_mixed(title, cache)}</strong> — Abderrahim Adrabi. '
                           + " · ".join(links)
                           + f' <span class="paper-status {state}">Lean formalization: {esc(status)}</span></li>')
    papers_html = '<ul class="paper-list">' + "".join(paper_items) + "</ul>"
    n_formalized = sum(1 for s, _ in FORMALIZATION.values() if s == "complete")
    trial_html = '<ul class="progress-list">' + "".join(f"<li>{render_mixed(t, cache)}</li>" for t in TRIAL_LOG) + "</ul>"

    conc_items = []
    for stmt, who, state, ours in CONJECTURES:
        cls = "open"
        sl = state.lower()
        if sl.startswith("proved"):
            cls = "proved"
        elif sl.startswith("refuted"):
            cls = "refuted"
        conc_items.append(
            f'<li><span class="conc-stmt">{render_mixed(stmt, cache)}</span> '
            f'<span class="badge {cls}">{render_mixed(state, cache)}</span> '
            f'<span class="conc-who">({render_mixed(who, cache)})</span>. '
            f'<span class="conc-ours"><span class="conc-label">Program</span>'
            f'{render_mixed(ours, cache)}</span></li>'
        )
    conc_html = '<ul class="conc-list">' + "".join(conc_items) + "</ul>"

    ref_items = []
    for i, r in enumerate(REFERENCES, 1):
        cite = render_mixed(r["cite"], cache)
        if r.get("url"):
            cite = f'<a href="{esc(r["url"])}" target="_blank" rel="noopener">{cite}</a>'
        ref_items.append(
            f'<li class="ref-item" id="ref-{esc(r["key"])}"><span class="ref-num">[{i}]</span>'
            f'<span class="ref-cite">{cite}</span></li>'
        )
    references_html = '<ol class="refs">' + "".join(ref_items) + "</ol>"

    paper_items = []
    for i, (ptitle, axurl, pdf) in enumerate(PAPERS, 1):
        purl = axurl or SITE_URL + "pdf/" + pdf
        plain = plain_text(ptitle)
        paper_items.append({"@type": "ListItem", "position": i, "url": purl, "name": plain})
    json_ld = json.dumps({
        "@context": "https://schema.org",
        "@graph": [
            {"@type": "WebSite", "@id": SITE_URL + "#website", "url": SITE_URL,
             "name": "Zero Product Determined Algebras", "description": META_DESC,
             "author": {"@id": SITE_URL + "#person"}},
            {"@type": "Person", "@id": SITE_URL + "#person", "name": "Abderrahim Adrabi",
             "url": SITE_URL,
             "sameAs": ["https://orcid.org/0000-0001-5003-4047", "https://github.com/abderrahim-lectures"],
             "affiliation": [
                 {"@type": "CollegeOrUniversity",
                  "name": "Faculty of Sciences, Mohammed V University in Rabat"},
                 {"@type": "CollegeOrUniversity",
                  "name": "Faculty of Educational Sciences, Mohammed V University in Rabat"},
             ]},
            {"@type": "CollectionPage", "@id": SITE_URL + "#page", "url": SITE_URL,
             "name": TITLE, "description": META_DESC, "isPartOf": {"@id": SITE_URL + "#website"},
             "about": {"@type": "Thing", "name": "Zero-product-determined algebras"},
             "mainEntity": {"@type": "ItemList", "numberOfItems": len(paper_items), "itemListElement": paper_items}},
        ],
    }, ensure_ascii=False).replace("</", "<\\/")
    page = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="dark light">
<meta name="theme-color" content="#080c0a">
<title>{esc(TITLE)}</title>
<meta name="description" content="{esc(META_DESC)}">
<meta name="robots" content="index,follow">
<link rel="canonical" href="{SITE_URL}">
<meta property="og:title" content="{esc(TITLE)}">
<meta property="og:description" content="{esc(META_DESC)}">
<meta property="og:type" content="website">
<meta property="og:url" content="{SITE_URL}">
<meta property="og:site_name" content="Zero Product Determined Algebras">
<meta property="og:image" content="{SITE_URL}assets/og-image.png">
<meta name="twitter:card" content="summary_large_image">
<meta name="twitter:title" content="{esc(TITLE)}">
<meta name="twitter:description" content="{esc(META_DESC)}">
<meta name="twitter:image" content="{SITE_URL}assets/og-image.png">
<script type="application/ld+json">{json_ld}</script>
<link rel="stylesheet" href="assets/katex/katex.min.css">
<style>{CSS}</style>
</head>
<body>
<nav><div class="wrap">
  <a class="brand" href="#top"><span class="prompt">❯</span> zpd <span class="brand-dim">/ algebraic program</span></a>
  <div class="navlinks">
    <a href="#problem">Problem</a><a href="#papers">Papers</a><a href="#timeline">Timeline</a><a href="#results">Results</a>
    <a href="#conjectures">Conjectures</a><a href="#progress">Progress</a>
    <a href="#lean">Lean</a><a href="#references">References</a>
    <button class="theme-toggle" id="theme-toggle" type="button" aria-label="Switch to light theme">light</button>
    <a class="gh" href="https://github.com/abderrahim-lectures/zero-product-determined" target="_blank" rel="noopener">GitHub</a>
  </div>
</div></nav>
<header class="hero" id="top"><div class="wrap">
  <span class="eyebrow">Research program · 2026</span>
  <h1>{esc(TITLE)}</h1>
  <p class="sub">{esc(SUBTITLE)}</p>
  <div class="authors">Abderrahim Adrabi <span>· Faculty of Sciences, Mohammed V University in Rabat · Faculty of Educational Sciences, Mohammed V University in Rabat</span></div>
  <div class="hero-actions">
    <a class="btn primary" href="#results">Results in simple terms</a>
    <a class="btn" href="#timeline">Timeline</a>
    <a class="btn" href="https://github.com/abderrahim-lectures/zero-product-determined" target="_blank" rel="noopener">Source on GitHub</a>
  </div>
  <ul class="status-list">
    <li><strong>The algebraic program is open.</strong> 20 algebraic questions are registered.</li>
    <li><strong>{n_papers}</strong> program papers published.</li>
    <li><strong>{len(REFERENCES)}</strong> fetched references.</li>
  </ul>
</div></header>

<section id="problem"><div class="wrap">
  <h2>The problem and notation</h2>
  <p class="sec-sub">The algebraic definition and the symbols used throughout the program.</p>
  <div class="prose"><p>{render_mixed(IDEA, cache)}</p></div>
  {defs_html}
</div></section>

<section id="papers"><div class="wrap">
  <h2>Papers</h2>
  <p class="sec-sub">The program papers with alphaXiv and PDF links. Select PDF to read or annotate a paper. Highlights and other annotations are saved in this browser and restored when you reopen it. Clear local annotations resets only the current paper. {n_formalized} of {len(PAPERS)} papers are fully formalized in Lean; the status after each paper lists the formalized theorem, proposition and corollary (T/P/C) items.</p>
  {papers_html}
</div></section>

<dialog id="pdf-dialog" aria-labelledby="pdf-title">
  <div class="pdf-head"><strong id="pdf-title">Paper PDF</strong><div class="pdf-actions"><span id="pdf-storage-status" role="status" aria-live="polite"></span><button id="pdf-clear" type="button">Clear local annotations</button><a id="pdf-direct" href="#" target="_blank" rel="noopener">Direct PDF</a><button id="pdf-close" type="button" aria-label="Close PDF viewer">Close</button></div></div>
  <iframe id="pdf-frame" title="Paper PDF viewer" loading="lazy"></iframe>
</dialog>

<section id="timeline"><div class="wrap">
  <h2>Timeline</h2>
  <p class="sec-sub">The algebraic zpd literature and the start of the program. Each entry links to a fetched reference or names the step.</p>
  <ol class="timeline">{timeline_html}</ol>
</div></section>

<section id="results"><div class="wrap">
  <h2>Results in simple terms</h2>
  <p class="sec-sub">Program results in one bullet per paper. Select a result title or its proof chain link to see the proofs involved, in dependency order.</p>
  <ul class="res-jump">
    <li><a href="#res-proved">Proved <b>{len(SIMPLE_PROVED)}</b></a></li>
    <li><a href="#res-refuted">Refuted or corrected <b>{len(SIMPLE_REFUTED)}</b></a></li>
    <li><a href="#res-open">Still open <b>{len(SIMPLE_OPEN)}</b></a></li>
  </ul>
  <h3 class="res-heading proved" id="res-proved"><span class="res-dot"></span>Proved <span class="res-count">{len(SIMPLE_PROVED)}</span></h3>
  {result_list(SIMPLE_PROVED, "proved", cache, proof_mappings["proved"])}
  <h3 class="res-heading refuted" id="res-refuted"><span class="res-dot"></span>Refuted or corrected <span class="res-count">{len(SIMPLE_REFUTED)}</span></h3>
  {result_list(SIMPLE_REFUTED, "refuted", cache, proof_mappings["refuted"])}
  <h3 class="res-heading open" id="res-open"><span class="res-dot"></span>Still open <span class="res-count">{len(SIMPLE_OPEN)}</span></h3>
  {result_list(SIMPLE_OPEN, "open", cache, proof_mappings["open"])}
</div></section>

<section id="conjectures"><div class="wrap">
  <h2>Conjectures of other authors and their state</h2>
  <p class="sec-sub">Problems stated in the algebraic literature, one bullet each: the statement, its source, its present state, and the place of the question in this program.</p>
  {conc_html}
</div></section>

<section id="progress"><div class="wrap">
  <h2>Progress</h2>
  <p class="sec-sub">A short log of each OMM trial and its result.</p>
  <h3>Trial log</h3>
  {trial_html}
</div></section>



<section id="lean"><div class="wrap">
  <h2>Lean checks</h2>
  <p class="sec-sub">The algebraic foundation is formalized over Mathlib, and the program papers publish exact Lean certificates that run with the Lean toolchain alone.</p>
  <ul class="bullet-list">
    <li><strong>Foundation.</strong> <code>lean/Research/Zpd/Foundation.lean</code> holds the zpd definitions and the kernel criterion; <code>lean/README.md</code> names the toolchain and build command.</li>
    <li><strong>Paper formalizations.</strong> <code>lean/Research/Zpd/BalancedTensorRing.lean</code> and <code>BalancedTensorRingCensus.lean</code> prove all 14 results of *Noncommutative Rings Satisfying the Balanced Tensor Identity* v1 (601 declarations, clean axiom audit), and the twelve <code>BalancedTensor*</code> modules prove the 17 v3 items (530 declarations, all 22 theorem, proposition and corollary items in total); the finite-ring census is proved in the Lean kernel by <code>rfl</code>. <code>NonunitalBase.lean</code>, <code>NonunitalPart2.lean</code>–<code>NonunitalPart7.lean</code>, <code>NonunitalPapers.lean</code> and <code>PaperNonunitalMatrix.lean</code> prove all 12 results of *Nonunital Matrix Algebras and Ideal Closure in Zero Product Determined Algebras* v2 (236 declarations, clean axiom audit). All 14 theorem, proposition and corollary items of *Zero Jordan Product Determined Algebras in Characteristic Two and Outside the Unital Class* v1 are proved in <code>Foundation.lean</code>, <code>PaperChar2.lean</code> and <code>JiaXiaoDivisionTrace.lean</code> (477 audited declarations, clean axiom audit). The degree-two and degree-four <code>M_2(F)</code> results, the all-size degree-three and degree-four results and the degree-five <code>M_3(F)</code> results are also formalized.</li>
    <li><strong>Minimal nonunital paper.</strong> The modules <code>MinimalNonunital*.lean</code> and <code>PaperMinimalNonunital.lean</code> prove all 16 theorem, proposition and corollary items of *Minimal Nonunital Matrix Counterexamples* unconditionally, with 608 audited declarations and a clean axiom audit.</li>
    <li><strong>Infinite-dimensional unital paper.</strong> <code>InfiniteUnital.lean</code> and <code>PaperInfiniteUnital.lean</code> prove all seven theorem, lemma and corollary items of *An Infinite-Dimensional Unital Zero Product Determined Algebra Not Generated by Idempotents* over <code>[RCLike F]</code>, with 193 audited declarations and a clean axiom audit.</li>
    <li><strong>Zero action determined modules paper.</strong> <code>ZadBase.lean</code> through <code>ZadSubmodule.lean</code>, the nine new <code>Zad*</code> modules and <code>PaperZadModules.lean</code> prove all 25 theorem, proposition and corollary items and all 8 recalled items of *Structure of Zero Action Determined Modules over Finite-Dimensional Algebras*; the 1426 explicit declarations have a clean axiom audit and the local build exits 0.</li>
    <li><strong>Munn algebras paper.</strong> <code>MunnBase.lean</code> through <code>MunnAII.lean</code>, the seven new Block-E and dual-criterion modules and <code>PaperMunnAlgebras.lean</code> prove all 30 items of *Zero Product Determined Munn Algebras* v1 (2000 declarations, clean axiom audit; the local build exits 0).</li>
    <li><strong>Model algebra A_5 and nilpotent N_11 papers.</strong> <code>AffineRankA5.lean</code>, <code>AffineRankMatrixBound.lean</code>, <code>AffineRankA5Support.lean</code>, <code>AffineRankA5Etau.lean</code>, <code>AffineRankA5Reduction.lean</code>, <code>AffineRankA5Cases.lean</code> and <code>PaperAffineRankA5.lean</code> prove all 7 items of *Affine Rank Avoidance for the Model Algebra A_5* (121 declarations, clean axiom audit). <code>AffineRankN11Corners.lean</code>, <code>AffineRankN11NoS1.lean</code>, <code>AffineRankN11Assembly.lean</code>, and the 50 N11 modules and the wrapper formalize *Affine Rank Avoidance for the Nilpotent (1,1) Algebra N_11 over F_2* v2 in full (5 of 5 proved, including `prop:no-cover` from the kernel-checked compact RUP certificate; 24340 declarations audited, 1353 with axioms, 22987 without; 104 build jobs).</li>
    <li><strong>Affine rank A_4 and dim-7 papers.</strong> <code>AffineRankA4Bound.lean</code>, <code>AffineRankA4Slice.lean</code>, <code>AffineRankA4NoS1.lean</code>, <code>AffineRankA4Main.lean</code>, <code>AffineRankA4K4S0.lean</code>, <code>AffineRankA4A4F2.lean</code>, <code>AffineRankA4A4S0.lean</code>, <code>AffineRankA4A3F2Cert.lean</code>, <code>AffineRankA4A3F2.lean</code>, <code>AffineRankA4Upper41.lean</code>, <code>AffineRankA4PairK3.lean</code>, <code>AffineRankA4PairK4.lean</code>, <code>AffineRankA4FieldTransport.lean</code> and the wrapper prove all 7 items of *Affine Rank Avoidance for the Model Algebras A_3 and A_4* v3 over every field (27 modules; 1087 declarations audited, 1027 with axioms, 60 without; 78 build jobs; <code>a3f2pruned.cnf</code>/<code>.lrat</code> certificate). <code>Dim7Exact.lean</code>, <code>Dim7Upper.lean</code>, <code>Dim7TypeB.lean</code>, <code>Dim7TypeC.lean</code>, the <code>Dim7*</code> and <code>R4*</code> modules and the rewritten wrapper formalize *Affine Rank Avoidance in Seven-Dimensional Algebras with dim A^2 = 5* in full (8/8 items, 99 canonical modules, 3497 audited declarations: 3488 with axioms, 9 without; 210 build jobs).</li>
    <li><strong>Truncated cycle and eight-dimensional non-split papers.</strong> <code>TruncatedCyclePhi.lean</code>, <code>TruncatedCycleExact.lean</code> and <code>PaperTruncatedCycle.lean</code> prove all 10 items of *The Truncated Oriented Cycle Algebra* (239 declarations, clean axiom audit). The 47 <code>Dim8*</code> modules and <code>PaperDim8NonSplit.lean</code> prove all 15 theorem, proposition and corollary items of *Eight-Dimensional Zero Product Determined Algebras with Non-Split Semisimple Quotient*, including <code>prop:blocks</code> through <code>Zpd.PaperDim8.paper_prop_blocks</code> and <code>Dim8BlocksClassification.prop_blocks_forward</code> (1514 declarations audited, 1500 with axioms, 14 without; 217 build jobs; <code>bash results/scripts/lean_dim8_repro.sh</code> exits 0).</li>
    <li><strong>Monomial algebra paper.</strong> The 78 <code>AffineRankMonomial*</code> modules and <code>PaperAffineRankMonomial.lean</code> prove all 18 labelled items of <em>Affine Rank Avoidance for the Monomial Algebra</em> v2, including the corrected border lemma and the characteristic-two codimension-two criterion, with 2290 audited declarations and a clean axiom audit.</li>
    <li><strong>Low-degree f-zpd paper.</strong> The P120/P124/P127 layers for *Low-Degree $f$-Zero-Product-Determined Forms on $M_2(F)$* v3 prove 28 of its 36 numbered items. New proofs cover corrected <code>prop:orbit-deg4</code>, <code>thm:theoremB</code>, <code>cor:theoremB-consequence</code>, <code>prop:trace-zero-odd</code>, <code>cor:positive-odd</code>, <code>thm:deg4-regular-zero</code>, <code>prop:examples-f4</code>, <code>prop:trace-zero-char2</code>, <code>prop:char3-all</code>, corrected <code>thm:uniform-deg3</code>, <code>thm:core-reduction</code>, <code>cor:deg4-regular-zero-positive</code> and <code>thm:small-fields-deg3</code>. Partial proofs cover the total counts in <code>thm:v0-f3</code>, <code>thm:support3-f3</code> and <code>thm:support4-f3</code>, the total count in <code>thm:f2-deg4</code> and injectivity in <code>thm:f4-lift</code>. One item has a conditional reduction, six are partial and one remains statement only. P124 adds the 242-module <code>FzpdM2ExamplesF3Stack</code> and <code>FzpdM2ExamplesF3Complete.lean</code> (3599 stack declarations plus the wrapper; every axiom set inside <code>{{propext, Classical.choice, Quot.sound}}</code>, no <code>sorryAx</code>; strict token scan clean on 275 modules; scoped builds exit 0; final audit 9110 commands and 9180 lines) and proves <code>prop:examples-f3</code> and the support totals 8672 and 85008 in <code>thm:support3-f3</code> and <code>thm:support4-f3</code>. P127 adds 53 canonical modules and restores three earlier library modules; it proves the total <code>691</code> in <code>thm:v0-f4</code> (negative <code>230</code> open), the scalar-blind count <code>6</code> and lower bound in <code>thm:support4-f3</code>, the lower bound <code>24</code> and coverage reduction in <code>thm:support3-f3</code>, and the census reduction of <code>thm:f4-lift</code> to binary <code>467</code> and rescued <code>35</code>; the final audit has 9859 commands and 9991 lines (8551 exact standard, 847 <code>{{propext}}</code>, 68 <code>{{propext, Classical.choice}}</code>, 169 <code>{{propext, Quot.sound}}</code>, 224 axiom-free), no <code>sorryAx</code>. P112 proves <code>cor:char2-invariant</code> (21 modules, 194 declarations) and <code>prop:char2-all</code> (2 modules, 78 declarations). P120 adds 70 canonical modules (894 declarations; 898 audit entries: 719 standard axioms, 157 <code>{{propext}}</code>, 6 <code>{{propext, Classical.choice}}</code>, 16 axiom-free, no <code>sorryAx</code>; token scan clean on 282 modules and strict P120 scan on 70; scoped builds exit 0; final audit 5479 <code>#print axioms</code> commands and 5541 lines). Five bare closing <code>norm_num</code> lines in three modules were replaced locally by explicit steps. P130/P132/P133 add 35 canonical modules (120 + 84 + 182 declarations) and raise the final audit to 10245 `#print axioms` commands and 10497 lines (8906 exact standard, 860 `{{propext}}`, 70 `{{propext, Classical.choice}}`, 170 `{{propext, Quot.sound}}`, 239 axiom-free), no `sorryAx`; the P133 orbit, artifact and audit checks are published under <code>checks/zpd-fzpd-m2/p133_checks/</code>. P136 adds 351 canonical modules (1128 declarations, seven packages; final audit 11373 <code>#print axioms</code> commands and 11683 lines: 9865 exact standard, 918 <code>{{propext}}</code>, 131 <code>{{propext, Classical.choice}}</code>, 176 <code>{{propext, Quot.sound}}</code>, 283 axiom-free, no <code>sorryAx</code>); the mask-<code>0x6</code> exact check and the audit check are published under <code>checks/zpd-fzpd-m2/p136_checks/</code>. One bare closing <code>omega</code> in <code>Support4ExampleTriAssemblyCore.lean</code> was replaced locally by an explicit <code>calc</code> proof. The paper's statements, numbers and version are unchanged.</li>
    <li><strong>Connected-space paper.</strong> <code>ConnectedSpace.lean</code> (namespace <code>Zpd.ConnectedSpace</code>, 49 explicit declarations) proves the cutoff lemma, the multiplier lemma, the idempotent lemma for <code>R</code>, zero product determination of <code>D</code> and <code>A</code>, the idempotent lemma for <code>A</code>, infinite-dimensionality, the main theorem and the generation corollary. <code>ConnectedSpaceSharp.lean</code> (namespace <code>Zpd.ConnectedSpaceSharp</code>, 21 explicit declarations, P121) imports <code>Research.Zpd.ConnectedSpace</code> and proves the boundary theorem <code>thm:cs-boundary</code> through <code>NoNonemptyCompactClopen</code>, <code>R_idempotent_trivial_iff_noCompactClopen</code>, <code>A_idempotent_trivial_iff_R_idempotent_trivial</code>, <code>A_idempotent_trivial_iff_noCompactClopen</code> and <code>sharp_main_theorem</code>; it derives <code>main_theorem_of_sharp</code> and gives the disconnected example <code>realSumReal_main_theorem</code> for <code>ℝ ⊔ ℝ</code>. Both modules build at Lean 4.37.0 and Mathlib v4.37.0; every axiom set lies inside the standard three and no <code>sorryAx</code> occurs. All 10 of 10 results are formalized.</li>
    <li><strong>Multilinear Nullstellensatz for M_2 paper.</strong> The ten P114 modules <code>PaperNullstellensatzM2Suspension.lean</code>, <code>PaperNullstellensatzM2LabelInvariant.lean</code>, <code>PaperNullstellensatzM2TranspositionSync.lean</code>, <code>PaperNullstellensatzM2RunCover.lean</code>, <code>PaperNullstellensatzM2HubMiddle.lean</code>, <code>PaperNullstellensatzM2TwoWordMiddle.lean</code>, <code>PaperNullstellensatzM2HubIntegration.lean</code>, <code>PaperNullstellensatzM2PartitionGap.lean</code>, <code>PaperNullstellensatzM2EvenExchange.lean</code> and <code>PaperNullstellensatzM2ActiveRetraction.lean</code> add 122 audited declarations (121 with standard axioms, one axiom-free definition; no <code>sorryAx</code>; token scan clean; scoped builds exit 0; local axiom audit byte-identical to the OMM output). <code>paper_thm_source_of_evenBoundaryMiddle</code> reduces <code>thm:source</code> unconditionally to <code>EvenBoundaryMiddleConnected F d</code> (that is <code>SourceZeroTotalMiddleConnected F d (2*d - 4)</code> for all <code>d ≥ 2</code>), and the odd boundary follows; the run-cover, transposition-synchronization, label-invariant and detected-hub criteria are canonical, and <code>minimal_detected_gap_obstruction</code> is proved. The one-point T-ward move is false at <code>(m,d)=(10,7)</code> and the path-cover span route is false at <code>(m,d)=(12,8)</code>. P115 adds eight canonical modules (<code>PaperNullstellensatzM2LowBoundary.lean</code>, <code>PaperNullstellensatzM2ResidualGap.lean</code>, <code>PaperNullstellensatzM2DetectedUnion.lean</code>, <code>PaperNullstellensatzM2SourcePencil.lean</code>, <code>PaperNullstellensatzM2ExchangeBridge.lean</code>, <code>PaperNullstellensatzM2MatchingMiddle.lean</code>, <code>PaperNullstellensatzM2SparseSupport.lean</code> and <code>PaperNullstellensatzM2NearTopOddGap.lean</code>) with 108 audited declarations, clean axioms and no <code>sorryAx</code>: the source theorem is proved over every field for <code>d ≤ 5</code>, union connectivity closes the detected-size-≤2 even-boundary stratum, the sparse-support closure reaches support &lt; 16, the all-field near-top odd-gap obstruction holds, and the matroid basis-exchange strengthening at <code>m=6, q=3</code> and the abstract <code>q=4</code> closure axioms are refuted. P116 adds six canonical modules (<code>PaperNullstellensatzM2OddGapGeneral.lean</code>, <code>PaperNullstellensatzM2ResidualRunCover.lean</code>, <code>PaperNullstellensatzM2FieldExtension.lean</code>, <code>PaperNullstellensatzM2BlockScalar.lean</code>, <code>PaperNullstellensatzM2TwoColorResidual.lean</code> and <code>PaperNullstellensatzM2TopStratum.lean</code>) with 173 audited declarations, clean axioms and no <code>sorryAx</code>: the all-field odd-gap bound, the residual run-cover equality case, the field-extension reduction to infinite fields, block-scalar propagation and the two-color residual decomposition are canonical, and <code>middleConnected_of_topExpansion</code> reduces the even top stratum <code>t = q</code> to the cube-filtration expansion statement; a claimed <code>F_2</code> top-cube obstruction at <code>m=6, q=3</code> is void. P117 adds seven canonical modules (<code>PaperNullstellensatzM2EvenBoundaryEquivalence.lean</code>, <code>PaperNullstellensatzM2RunGap.lean</code>, <code>PaperNullstellensatzM2RunCoverParity.lean</code>, <code>PaperNullstellensatzM2CubeFiltration.lean</code>, <code>PaperNullstellensatzM2TopExpansionBase.lean</code>, <code>PaperNullstellensatzM2TopExpansion.lean</code> and <code>PaperNullstellensatzM2TopStratumClosure.lean</code>) with 160 audited declarations, clean axioms and no <code>sorryAx</code>: the top-stratum cube expansion is proved over every field and closes the even top stratum <code>t = q</code>, the generic cube-filtration theorem <code>K_{{&lt;t}} = C_t</code> is canonical, active, middle and detected-union connectivity are equivalent at the even boundary, and <code>paper_thm_source_of_le_six</code> proves the corrected source theorem over every field for all <code>d ≤ 6</code>. The canonical definition is <code>Detected α U := ∃ σ, partSum α U σ ≠ 0</code>; the reported <code>F_2, m=4, q=2</code> counterexample is void.  P118 adds seven canonical modules (<code>PaperNullstellensatzM2MatchingCompletion.lean</code>, <code>PaperNullstellensatzM2SupportEquality.lean</code>, <code>PaperNullstellensatzM2DirectAlgebra.lean</code>, <code>PaperNullstellensatzM2CubeSurvival.lean</code>, <code>PaperNullstellensatzM2MiddleGraph.lean</code>, <code>PaperNullstellensatzM2SourceGadgetAudit.lean</code> and <code>PaperNullstellensatzM2GenericCombination.lean</code>) with 81 audited declarations, clean axioms and no <code>sorryAx</code>: arbitrary pair matchings have common <code>q</code>-covers, disjoint-edge cube support is exactly <code>2^t</code> with a sharp all-field endpoint, the source theorem reduces to <code>PartitionLemma</code> over infinite fields, matching-detected sums are characterized by transversal survival, <code>MiddleConnected</code> equals <code>Preconnected</code> of the middle graph, and the printed four-cycle source gadget is audited over every field.  P119 adds five canonical modules (<code>PaperNullstellensatzM2RepresentationMarginals.lean</code>, <code>PaperNullstellensatzM2ComplementBoundary.lean</code>, <code>PaperNullstellensatzM2CubeBlockSign.lean</code>, <code>PaperNullstellensatzM2IsolatingSpan.lean</code> and <code>PaperNullstellensatzM2CommonPencilObstruction.lean</code>) with 49 audited declarations (48 exact standard axioms, 1 with <code>[Quot.sound]</code>, no <code>sorryAx</code>): minimal-detected complement detection and scalar synchronization, cube block sums in <code>{0,1,-1}</code>, two-cube middle connectivity for <code>c ≠ ±1</code>, the  P122 adds six canonical modules (<code>PaperNullstellensatzM2MinimalComplement.lean</code>, <code>PaperNullstellensatzM2GapCoverCounterexample.lean</code>, <code>PaperNullstellensatzM2MixedDepthCubes.lean</code>, <code>PaperNullstellensatzM2DistinctDepthCubes.lean</code>, <code>PaperNullstellensatzM2TwoCubeSupport.lean</code> and <code>PaperNullstellensatzM2TwoCubeConnectivity.lean</code>) with 87 audited declarations (83 exact standard axioms, 2 with <code>[propext, Quot.sound]</code>, 1 with <code>[Quot.sound]</code>, 1 axiom-free, no <code>sorryAx</code>): full two-cube middle connectivity for every field and every scalar including <code>c = ±1</code>, exact union detection and middle connectivity for finite pairwise-distinct-depth cube combinations, a kernel-checked refutation of <code>GapIsolatingCover 7 10</code>, and half-cardinality minimal detected sets with a disjoint minimal detected set in the complement. P123 adds three canonical modules (<code>PaperNullstellensatzM2PurePartition.lean</code>, <code>PaperNullstellensatzM2IdentityGapCounterexample.lean</code> and <code>PaperNullstellensatzM2IsolatingRowCounterexample.lean</code>) with 23 audited declarations (21 with axiom set exactly <code>{{propext, Classical.choice, Quot.sound}}</code>, 2 axiom-free, no <code>sorryAx</code>; token scan clean; scoped builds exit 0; local axiom audit byte-identical to OMM): the pure <code>PartitionLemma</code> wrappers and the unconditional low-boundary instances <code>(5,6)</code>, <code>(6,8)</code> and <code>(7,9)</code> are canonical, <code>IdentityGapCover 8 12</code> and <code>GapIsolatingCover 8 12</code> are refuted by a kernel-checked subset certificate, and <code>IsolatingRowVanishing F 8 12</code> is refuted over every field; an exact Python certificate shows equal-depth four-cube detection union fails at <code>(10,5,4)</code>. P125 adds four canonical modules (<code>PaperNullstellensatzM2SupportedParityPath.lean</code>, <code>PaperNullstellensatzM2LowerStratum.lean</code>, <code>PaperNullstellensatzM2SupportSurgery.lean</code>, <code>PaperNullstellensatzM2DepthFourReduction.lean</code>) with 53 audited declarations (every axiom set exactly <code>{{propext, Classical.choice, Quot.sound}}</code>, no <code>sorryAx</code>; strict token scan clean; scoped builds exit 0; local axiom audit byte-identical to OMM): the parity covers are minimum position covers and each minimal detected balanced <code>q</code>-set connects to its complement, the even-boundary problem reduces to <code>MiddleSupportReduced</code>, and <code>PartitionLemma F (q+2) (2q)</code> for <code>q ≥ 5</code> reduces to <code>DepthFourPartitionProperty F q</code> (equivalently <code>LowMarginKernel α 4</code>); a 52-word <code>F2</code> vector refutes <code>ReducedMatchingFamilyProperty F 4</code>. <code>thm:source</code> remains statement only (10 of 11). P134 adds fourteen canonical modules (171 declarations), P135 adds nine (100 declarations) and P137 adds ten (154 declarations): the sparse-source case is closed at the exponential endpoints, <code>PartitionLemma F d m ↔ ZeroTotalPartitionTensorUpgrade F d m</code> is proved in the source range, the constructive <code>TopCubeSeparatorCertificate</code> closes the normalized uniform-target and B4 branches, and <code>(7,10)</code> synchronization reduces to the explicit <code>TargetMinimalFourExclusion</code>. The remaining gap is <code>TargetMinimalFourExclusion</code>, the common-matching and repeated-matching expansions without a private position, two-cycle matrix tuples and the zero-total tensor-kernel upgrade.</li>
    <li><strong>Pending formalization.</strong> The papers <code>zpd-fzpd-m2</code> (28 of 36 proved, 1 conditional, 6 partial, 1 statement only; P120 adds 70 canonical modules, 894 declarations, and proves <code>prop:trace-zero-char2</code>, <code>prop:char3-all</code>, corrected <code>thm:uniform-deg3</code>, <code>thm:core-reduction</code>, <code>cor:deg4-regular-zero-positive</code> and <code>thm:small-fields-deg3</code>; P124 adds 271 files and proves <code>prop:examples-f3</code> and the support totals 8672 and 85008 in <code>thm:support3-f3</code> and <code>thm:support4-f3</code>; P127 adds 53 canonical modules and restores three earlier library modules, proves the <code>thm:v0-f4</code> total 691 (negative 230 open), the <code>thm:support4-f3</code> scalar-blind count 6 and lower bound, the <code>thm:support3-f3</code> lower bound 24 and coverage reduction, and the <code>thm:f4-lift</code> census reduction to binary 467 and rescued 35; final audit 9859 commands and 9991 lines, no <code>sorryAx</code>; P130/P132/P133 add 35 canonical modules (120 + 84 + 182 declarations), including the scalar-blind split, source-statement audit, orbit saturation and key bridge, 467-mask orbit distinctness, tensor semantics and conjugation invariance, with final audit 10245 commands and 10497 lines (8906 standard, 860 <code>{{propext}}</code>, 70 <code>{{propext, Classical.choice}}</code>, 170 <code>{{propext, Quot.sound}}</code>, 239 axiom-free), no <code>sorryAx</code>; P133 checks under <code>checks/zpd-fzpd-m2/p133_checks/</code>; P136 adds 351 canonical modules (1128 declarations), raising the audit to 11373 commands and 11683 lines (9865 standard, 918 <code>{{propext}}</code>, 131 <code>{{propext, Classical.choice}}</code>, 176 <code>{{propext, Quot.sound}}</code>, 283 axiom-free), no <code>sorryAx</code>; P136 checks under <code>checks/zpd-fzpd-m2/p136_checks/</code>), <code>zpd-nullstellensatz-m2</code> (10 of 11 proved; P114 adds ten canonical modules, 122 audited declarations, and reduces <code>thm:source</code> unconditionally to the even boundary <code>SourceZeroTotalMiddleConnected F d (2*d - 4)</code>; P115 adds eight canonical modules, 108 audited declarations, proves the source theorem for <code>d ≤ 5</code>, and closes the detected-size-≤2 even-boundary stratum by union connectivity; P116 adds six canonical modules, 173 audited declarations, reduces the even top stratum <code>t = q</code> to the cube-filtration expansion statement, and reduces the source theorem to the infinite-field even-boundary predicate; P117 adds seven canonical modules, 160 audited declarations, closes the even top stratum <code>t = q</code> by the top-stratum cube expansion, makes <code>K_{{&lt;t}} = C_t</code> canonical, and proves the source theorem for <code>d ≤ 6</code>; P118 adds seven canonical modules, 81 audited declarations, and proves common <code>q</code>-covers for arbitrary pair matchings, exact cube support <code>2^t</code>, the infinite-field <code>PartitionLemma</code> reduction, the transversal-survival criterion and the middle-graph equivalence; P119 adds five canonical modules, 49 audited declarations, and proves minimal-detected complement detection, cube block sums in <code>{0,1,-1}</code>, two-cube middle connectivity for <code>c ≠ ±1</code>, and the <code>GapIsolatingCover</code> reduction of the source theorem; P122 adds six canonical modules, 87 audited declarations, and proves full two-cube middle connectivity for every scalar including <code>c = ±1</code>, exact union detection and connectivity for pairwise-distinct-depth cube combinations, the refutation of <code>GapIsolatingCover 7 10</code>, and half-cardinality minimal detected sets; P123 adds three canonical modules, 23 audited declarations, and proves the pure <code>PartitionLemma</code> wrappers and unconditional low-boundary instances <code>(5,6)</code>, <code>(6,8)</code> and <code>(7,9)</code>, refutes <code>IdentityGapCover 8 12</code>, <code>GapIsolatingCover 8 12</code> and <code>IsolatingRowVanishing F 8 12</code>, and records equal-depth four-cube detection cancellation at <code>(10,5,4)</code>; P125 adds four canonical modules, 53 audited declarations, and proves that <code>PartitionLemma F (q+2) (2q)</code> for <code>q ≥ 5</code> reduces to <code>DepthFourPartitionProperty F q</code>, connects minimal detected balanced <code>q</code>-sets to their complements, reduces the even-boundary problem to <code>MiddleSupportReduced</code>, and refutes <code>ReducedMatchingFamilyProperty F 4</code>; P126 adds eight canonical modules, 46 audited declarations, and proves the reduced-prefix equivalence, pure degree descent, detection-hereditary summand gluing, complement scalar synchronization, the all-minimal-four and no-minimal-four extremes at <code>q=5</code>, strict residual support descent and supported middle-path scalar transport, while an exact <code>F2</code> three-cube vector refutes the direct disjoint-4 link; P128 adds ten canonical modules, 138 explicit declarations (137 exact standard axioms, 1 <code>{{propext}}</code>, no <code>sorryAx</code>; token scan clean; scoped builds exit 0), and proves the mixed-rank scalar connectors and split-two certificate, forward residual induction and the reverse-partition obstruction, the characteristic-free symmetric-group algebra toolkit, the repaired <code>S₄</code> disjoint-transposition joining gadget, the supported-minimal reduction, the mixed short-link reduction and equal-depth three-cube sign cancellation outside characteristic three; P129 adds eight canonical modules, 93 explicit declarations (92 exact standard axioms, 1 axiom-free, no <code>sorryAx</code>; token scan clean; scoped builds exit 0), and proves support-cardinality base cases, the narrowed proper-support predicate, the normalized zero-four/nonzero-five equivalence, synchronized complement blocks, global signed-cube expansion, the depth-three reformulation, split-two residual minimality, endpoint parity and fixed-point/labelled joining recurrences, P131 adds eight canonical modules, 140 explicit declarations (131 exact standard axioms, 5 <code>{{propext, Quot.sound}}</code>, 2 <code>{{propext}}</code>, 2 axiom-free, no <code>sorryAx</code>; token scan clean; scoped builds exit 0), and proves the half-detected numerical assembly <code>m + m / 2 &lt; 2 * d → PartitionLemma F d m</code> with instances <code>(8,10)</code> and <code>(9,11)</code>, same-word source/residual and source/target cube cancellations, complement-block run-cover identities, the exact lower depth-three reduction, arbitrary-length joining, target-incidence XOR support sizes at least 48, scalar cocycles with a 1024-subset common-cover counterexample, and operator factorization from finite evaluation relations; P134, P135 and P137 add thirty-three canonical modules and 425 explicit declarations: the sparse-source case is closed at the exponential endpoints, the tensor-kernel equivalence is proved in the source range, the constructive top-cube separator closes the normalized uniform-target and B4 branches, and <code>(7,10)</code> synchronization reduces to <code>TargetMinimalFourExclusion</code>; the remaining gap is <code>TargetMinimalFourExclusion</code>, the common-matching and repeated-matching expansions without a private position, two-cycle matrix tuples and the zero-total tensor-kernel upgrade) still have items without a Lean declaration; the formalization debt registers record each item.</li>
    <li><strong>Published checks.</strong> The folders under <code>checks/</code> hold exact certificates and standalone checkers for the program papers; each folder lists one reproduction command.</li>
    <li><strong>Coverage.</strong> The Lean library has {n_lean} Lean source files; the question register holds the open problems.</li>
  </ul>
  <a class="btn" href="https://github.com/abderrahim-lectures/zero-product-determined/tree/main/checks" target="_blank" rel="noopener">Browse the published checks</a>
</div></section>

<section id="references"><div class="wrap">
  <h2>References</h2>
  <p class="sec-sub">Every citation on this page links to the corresponding entry. The fetched sources are registered in the program ledger.</p>
  {references_html}
</div></section>

<section id="cite"><div class="wrap">
  <h2>Cite this work</h2>
  <p class="sec-sub">Please cite the program page; each paper will carry its own bib entry in its LaTeX source.</p>
  <pre class="bib"><button class="copy" type="button" onclick="navigator.clipboard.writeText(this.nextSibling.textContent).then(()=>{{this.textContent='Copied';setTimeout(()=>{{this.textContent='Copy'}},1200)}})">Copy</button><code>{esc(BIBTEX)}</code></pre>
</div></section>

<footer><div class="wrap">
  <div class="omm">Supported by <b>Open Math Model (OMM)</b> · team <b>1337_M4th</b></div>
  <div><a href="https://github.com/abderrahim-lectures/zero-product-determined" target="_blank" rel="noopener">github.com/abderrahim-lectures/zero-product-determined</a></div>
</div></footer>
</body>
<script>{THEME_JS}</script><script>{PDF_JS}</script></html>
"""
    return page
