#!/usr/bin/env python3
"""Generate static, linked Lean source pages for the public ZPD programme."""
import hashlib
import html
import json
import re
from collections import defaultdict
from pathlib import Path

SITE_URL = "https://abderrahim-lectures.github.io/zero-product-determined/"
REPOSITORY_URL = "https://github.com/abderrahim-lectures/zero-product-determined"
EXPECTED_MODULE_COUNT = 1508
P136_ENTRY_MODULES = [
    "F2BatchAssembly.lean", "F2UniversalCore.lean", "F2V0Neg0C3.lean",
    "F4LiftM6Transport.lean", "Support3CoverageGap.lean", "Support4ExampleOrbit.lean",
    "V0F4TransversalStatus.lean",
]
LEAN_REF_RE = re.compile(r"(?:lean/Research/Zpd/)?([A-Za-z0-9_./-]+\.lean):([\w'.]+)")
DECL_RE = re.compile(
    r"^\s*(?:@\[.*\]\s+)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|example|structure|inductive|class|opaque|axiom|constant)\s+"
    r"([\w'.]+)"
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


def esc(text):
    return html.escape(str(text), quote=True)


def anchor_for(name):
    return "decl-" + hashlib.sha256(name.encode("utf-8")).hexdigest()[:20]


def schema_breadcrumbs(items):
    return {
        "@type": "BreadcrumbList",
        "@id": items[-1][1] + "#breadcrumb",
        "itemListElement": [
            {"@type": "ListItem", "position": index, "name": name, "item": url}
            for index, (name, url) in enumerate(items, 1)
        ],
    }


def breadcrumb_html(items):
    return '<nav class="breadcrumbs" aria-label="Breadcrumb">' + " / ".join(
        f'<a href="{esc(url)}">{esc(name)}</a>' for name, url in items
    ) + "</nav>"


def page_head(title, description, canonical, schemas, css):
    payload = json.dumps({"@context": "https://schema.org", "@graph": schemas}, ensure_ascii=False)
    payload = payload.replace("</", "<\\/")
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="dark light"><meta name="theme-color" content="#080c0a">
<title>{esc(title)}</title><meta name="description" content="{esc(description)}">
<link rel="canonical" href="{esc(canonical)}"><meta name="robots" content="index,follow">
<script type="application/ld+json">{payload}</script>
<style>{css}
.breadcrumbs{{font-size:12px;margin:18px 0;color:var(--muted)}}
.breadcrumbs a{{color:var(--accent)}}
.module-list{{list-style:disc;padding-left:22px}}
.module-list li{{margin:5px 0;overflow-wrap:anywhere}}
pre.source-code{{max-width:100%;overflow-x:auto;white-space:pre;tab-size:4;padding:12px 0;background:var(--code-bg);border:1px solid var(--line)}}
pre.source-code code{{white-space:pre;overflow-wrap:normal;background:none;padding:0}}
.code-line{{display:block;min-height:1.45em}}
.line-number{{display:inline-block;width:4.5em;padding:0 12px 0 0;text-align:right;color:var(--faint);user-select:none}}
.line-text{{white-space:pre}}
.decl-anchor{{display:inline-block;width:0;height:0;overflow:hidden}}
</style></head>"""


class LeanCodeSite:
    def __init__(self, repo, nodes, css, theme_js):
        self.repo = Path(repo)
        self.nodes = nodes
        self.css = css
        self.theme_js = theme_js
        self.source_root = self.repo / "lean" / "Research" / "Zpd"
        self.docs = self.repo / "docs"
        self.sources = {}
        self.paper_files = {}
        self.file_papers = defaultdict(list)
        self.references = set()
        self.sitemap_urls = []
        self._scan_sources()

    def _scan_sources(self):
        basenames = defaultdict(list)
        for path in sorted(self.source_root.rglob("*.lean")):
            relative = path.relative_to(self.source_root).as_posix()
            text = path.read_text(encoding="utf-8")
            self.sources[relative] = {
                "path": path,
                "text": text,
                "lines": text.splitlines(),
                "imports": [],
                "declarations": {},
                "anchors": {},
                "by_basename": defaultdict(list),
            }
            basenames[path.stem].append(relative)
        self.basenames = dict(basenames)
        for relative, source in self.sources.items():
            self._scan_declarations(relative, source)

    @staticmethod
    def _code_lines(text):
        """Return source lines with nested comments blanked, preserving line numbers."""
        result = []
        depth = 0
        in_string = False
        for raw in text.splitlines():
            line = []
            index = 0
            escaped = False
            while index < len(raw):
                if depth:
                    if raw.startswith("-/", index):
                        depth -= 1
                        index += 2
                    else:
                        index += 1
                    continue
                char = raw[index]
                if char == '"' and not escaped:
                    in_string = not in_string
                    line.append(char)
                    index += 1
                    continue
                if not in_string and raw.startswith("--", index):
                    break
                if not in_string and raw.startswith("/-", index):
                    depth += 1
                    index += 2
                    continue
                line.append(char)
                escaped = in_string and char == "\\" and not escaped
                if char != "\\":
                    escaped = False
                index += 1
            result.append("".join(line))
        return result

    def _scan_declarations(self, relative, source):
        namespace = []
        frames = []
        code_lines = self._code_lines(source["text"])
        for number, line in enumerate(code_lines, 1):
            namespace_match = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)\s*(?:--.*)?$", line)
            if namespace_match:
                full = namespace_match.group(1)
                parts = full.split(".")
                namespace.extend(parts)
                frames.append(("namespace", parts[-1], full))
                continue
            section_match = re.match(r"^\s*(?:noncomputable\s+)?section(?:\s+([A-Za-z0-9_.]+))?\s*(?:--.*)?$", line)
            if section_match:
                frames.append(("section", section_match.group(1) or "", ""))
                continue
            end_match = re.match(r"^\s*end(?:\s+([A-Za-z0-9_.]+))?\s*(?:--.*)?$", line)
            if end_match and frames:
                kind, _name, _full = frames.pop()
                if kind == "namespace":
                    count = len(_full.split("."))
                    del namespace[-count:]
                continue
            match = DECL_RE.match(line)
            if not match:
                continue
            name = match.group(1).rstrip(".")
            full = ".".join(namespace + [name]) if namespace else name
            if full in source["declarations"]:
                raise SystemExit(f"lean-code: duplicate declaration {relative}:{full}")
            anchor = anchor_for(full)
            if anchor in source["anchors"]:
                raise SystemExit(f"lean-code: anchor collision {relative}:{full}")
            source["anchors"][anchor] = full
            source["declarations"][full] = (number, anchor)
            source["by_basename"][name].append(full)
        for line in code_lines:
            match = IMPORT_RE.match(line)
            if match:
                source["imports"].append(self._resolve_import(relative, match.group(1)))

    def _resolve_import(self, importer, name):
        if name.startswith(EXTERNAL_IMPORTS):
            return None
        if name.startswith("Research.Zpd."):
            candidate = name[len("Research.Zpd."):].replace(".", "/") + ".lean"
        elif "." not in name:
            candidates = self.basenames.get(name, [])
            parent = Path(importer).parent.as_posix()
            local = [candidate for candidate in candidates if Path(candidate).parent.as_posix() == parent]
            if len(local) == 1:
                candidate = local[0]
            elif len(candidates) == 1:
                candidate = candidates[0]
            else:
                raise SystemExit(f"lean-code: ambiguous or missing bare import {importer}: {name}")
        else:
            raise SystemExit(f"lean-code: unsupported import {importer}: {name}")
        if candidate not in self.sources:
            raise SystemExit(f"lean-code: unresolved import {importer}: {name}")
        return candidate

    def _check_graph(self):
        state = {}
        def visit(relative):
            if state.get(relative) == 1:
                raise SystemExit("lean-code: import cycle at " + relative)
            if state.get(relative) == 2:
                return
            state[relative] = 1
            for dependency in self.sources[relative]["imports"]:
                if dependency:
                    visit(dependency)
            state[relative] = 2
        for relative in self.sources:
            visit(relative)

    def _entry_files(self, slug):
        if slug == "zpd-nullstellensatz-m2":
            entries = sorted(path.relative_to(self.source_root).as_posix()
                             for path in self.source_root.glob("PaperNullstellensatzM2*.lean"))
            if len(entries) != 149:
                raise SystemExit(f"lean-code: expected 149 Nullstellensatz entry modules, found {len(entries)}")
            return entries
        if slug == "zpd-fzpd-m2":
            files = {match.group(1) for node in self.nodes.values() if node["id"].startswith("res_fzpd_")
                     for match in LEAN_REF_RE.finditer(node.get("lean", ""))}
            files.update(["FzpdM2FinalAssembly.lean", "FzpdM2ExamplesF3Complete.lean", "FzpdM2ExactCountCertificates.lean"])
            files.update(P136_ENTRY_MODULES)
            return sorted(files)
        return [name + ".lean" for name in PAPER_ENTRIES[slug]]

    def _closure(self, entries):
        seen = set()
        def visit(relative):
            if relative in seen:
                return
            if relative not in self.sources:
                raise SystemExit("lean-code: missing entry module " + relative)
            seen.add(relative)
            for dependency in self.sources[relative]["imports"]:
                if dependency:
                    visit(dependency)
        for entry in entries:
            visit(entry)
        return seen

    def _resolve_declaration(self, relative, name):
        if relative not in self.sources:
            raise SystemExit("lean-code: missing source " + relative)
        declarations = self.sources[relative]["declarations"]
        if name in declarations:
            full = name
        else:
            matches = self.sources[relative]["by_basename"].get(name, [])
            if len(matches) != 1:
                raise SystemExit(f"lean-code: unresolved or ambiguous declaration {relative}:{name} ({len(matches)} matches)")
            full = matches[0]
        number, anchor = declarations[full]
        return full, number, anchor

    def lean_html(self, text, prefix):
        output = []
        last = 0
        for match in LEAN_REF_RE.finditer(text):
            if match.start() < last:
                continue
            relative, name = match.group(1), match.group(2)
            if relative not in self.used_files:
                raise SystemExit("lean-code: reference outside generated source set: " + relative)
            full, _number, anchor = self._resolve_declaration(relative, name)
            self.references.add((relative, full))
            output.append(esc(text[last:match.start()]))
            href = f"{prefix}{relative}.html#{anchor}"
            output.append(f'<a class="lean-declaration-link" href="{esc(href)}">{esc(name)}</a>')
            last = match.end()
            following = text[last:]
            extra = re.match(r"(\s+and\s+)([\w'.]+)", following)
            if extra and not extra.group(2).endswith(".lean"):
                bare = extra.group(2)
                parent = full.rsplit(".", 1)[0] if "." in full else full
                qualified = parent + "." + bare
                extra_full, _line, extra_anchor = self._resolve_declaration(relative, qualified)
                self.references.add((relative, extra_full))
                output.append(esc(extra.group(1)))
                extra_href = f"{prefix}{relative}.html#{extra_anchor}"
                output.append(f'<a class="lean-declaration-link" href="{esc(extra_href)}">{esc(bare)}</a>')
                last += extra.end()
        output.append(esc(text[last:]))
        return "".join(output)

    def build(self, papers):
        self._check_graph()
        if set(papers) != set(PAPER_SHORT):
            raise SystemExit("lean-code: paper metadata does not cover all 20 papers")
        for slug in papers:
            entries = self._entry_files(slug)
            files = self._closure(entries)
            self.paper_files[slug] = {"entries": set(entries), "files": files}
            for relative in files:
                self.file_papers[relative].append(slug)
        self.used_files = set().union(*(item["files"] for item in self.paper_files.values()))
        if len(self.used_files) != EXPECTED_MODULE_COUNT:
            counts = {slug: len(item["files"]) for slug, item in self.paper_files.items()}
            raise SystemExit(f"lean-code: expected {EXPECTED_MODULE_COUNT} modules, found {len(self.used_files)}: {counts}")
        superseded = sorted(relative for relative in self.used_files
                            if re.match(r"M11FS.*Tables.*\.lean$", Path(relative).name))
        if superseded:
            raise SystemExit("lean-code: superseded F3 table selected: " + ", ".join(superseded))
        for node in self.nodes.values():
            if node.get("lean"):
                self.lean_html(node["lean"], "../code/source/")
        expected = set()
        for relative in sorted(self.used_files):
            target = self.docs / "code" / "source" / (relative + ".html")
            self._write_source_page(relative, target)
            expected.add(target)
        for slug, paper in papers.items():
            target = self.docs / "code" / slug / "index.html"
            self._write_paper_page(slug, paper, target)
            expected.add(target)
        self.sitemap_urls = [SITE_URL + path.relative_to(self.docs).as_posix()[:-len("index.html")]
                             if path.name == "index.html" else SITE_URL + path.relative_to(self.docs).as_posix()
                             for path in sorted(expected)]
        code_root = self.docs / "code"
        if code_root.exists():
            for stale in code_root.rglob("*.html"):
                if stale not in expected:
                    stale.unlink()
            for directory in sorted((p for p in code_root.rglob("*") if p.is_dir()), key=lambda p: len(p.parts), reverse=True):
                try:
                    directory.rmdir()
                except OSError:
                    pass
        print("code pages: 20 paper indexes;", len(self.used_files), "modules;", len(self.references), "proof references")

    def _source_url(self, relative):
        return SITE_URL + "code/source/" + relative + ".html"

    def _write_source_page(self, relative, target):
        source = self.sources[relative]
        canonical = self._source_url(relative)
        declaration_count = len(source["declarations"])
        title = relative + " — Lean 4 source | ZPD"
        description = f"Lean 4 source {relative}: {declaration_count} linked declarations, line numbers and paper references for the Zero Product Determined Algebras program."
        crumbs = [("Home", SITE_URL), ("Lean checks", SITE_URL + "#lean"), (relative, canonical)]
        code_id = canonical + "#code"
        schemas = [
            {"@type": "WebPage", "@id": canonical, "url": canonical, "name": title,
             "description": description, "isPartOf": {"@id": SITE_URL + "#website"},
             "mainEntity": {"@id": code_id}, "breadcrumb": {"@id": canonical + "#breadcrumb"}},
            {"@type": "SoftwareSourceCode", "@id": code_id, "name": relative, "url": canonical,
             "programmingLanguage": "Lean 4", "codeRepository": REPOSITORY_URL},
            schema_breadcrumbs(crumbs),
        ]
        anchors = defaultdict(list)
        for full, (number, anchor) in source["declarations"].items():
            anchors[number].append(anchor)
        lines = []
        for number, line in enumerate(source["lines"], 1):
            marker = "".join(f'<span class="decl-anchor" id="{anchor}"></span>' for anchor in anchors[number])
            lines.append(
                f'<span class="code-line" id="L{number}">{marker}'
                f'<a class="line-number" href="#L{number}" aria-label="Line {number}">{number}</a>'
                f'<span class="line-text">{esc(line)}</span></span>'
            )
        papers = "".join(f'<li><a href="{SITE_URL}code/{slug}/">{esc(PAPER_SHORT[slug])}</a></li>'
                         for slug in sorted(self.file_papers[relative]))
        github = REPOSITORY_URL + "/blob/main/lean/Research/Zpd/" + relative
        body = f"""<body><nav><div class="wrap"><a class="brand" href="{SITE_URL}#top"><span class="prompt">❯</span> zpd <span class="brand-dim">/ Lean source</span></a>
<div class="navlinks"><button class="theme-toggle" id="theme-toggle" type="button" aria-label="Switch to light theme">light</button></div></div></nav>
<main class="proof-page"><section><div class="wrap">{breadcrumb_html(crumbs)}
<span class="eyebrow">Lean 4 source · {len(source['lines'])} lines · {declaration_count} declarations</span>
<h1><code>{esc(relative)}</code></h1>
<p><a href="{esc(github)}" target="_blank" rel="noopener">View this file on GitHub</a></p>
<h2>Papers using this module</h2><ul class="module-list">{papers}</ul>
<pre id="code" class="source-code" aria-label="Lean source code"><code>{''.join(lines)}</code></pre>
</div></section></main><script>{self.theme_js}</script></body></html>"""
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(page_head(title, description, canonical, schemas, self.css) + body, encoding="utf-8")

    def _write_paper_page(self, slug, paper, target):
        files = self.paper_files[slug]["files"]
        entries = self.paper_files[slug]["entries"]
        canonical = SITE_URL + "code/" + slug + "/"
        short = PAPER_SHORT[slug]
        title = short + " — Lean 4 code | ZPD"
        description = f"Browse {len(files)} Lean 4 source files for {short}, with linked declarations, line-numbered code and proof-page references."
        crumbs = [("Home", SITE_URL), ("Papers", SITE_URL + "#papers"), (short + " Lean code", canonical)]
        module_items = [{"@type": "ListItem", "position": index, "url": self._source_url(relative) + "#code"}
                        for index, relative in enumerate(sorted(files), 1)]
        schemas = [
            {"@type": "CollectionPage", "@id": canonical, "url": canonical, "name": title,
             "description": description, "isPartOf": {"@id": SITE_URL + "#website"},
             "mainEntity": {"@type": "ItemList", "numberOfItems": len(files), "itemListElement": module_items},
             "breadcrumb": {"@id": canonical + "#breadcrumb"}},
            schema_breadcrumbs(crumbs),
        ]
        declarations = []
        seen_nodes, seen_markup = set(), set()
        for result in paper["results"]:
            chain_markup = []
            for node in result["chain"]:
                if node["id"] in seen_nodes or not node.get("lean"):
                    continue
                seen_nodes.add(node["id"])
                markup = self.lean_html(node["lean"], "../source/")
                if markup not in seen_markup:
                    seen_markup.add(markup)
                    chain_markup.append(f'<div class="proof-lean"><code>{markup}</code></div>')
            declarations.append(
                f'<li><a href="../../proofs/{result["group"]}-{result["slug"]}.html">{result["lead_html"]}</a>'
                + "".join(chain_markup) + "</li>"
            )
        def module_list(paths):
            return "".join(f'<li><a class="module-link" href="../source/{path}.html"><code>{esc(path)}</code></a></li>'
                           for path in sorted(paths))
        alpha = (f' · <a href="{esc(paper["alpha_url"])}" target="_blank" rel="noopener">alphaXiv</a>'
                 if paper["alpha_url"] else "")
        body = f"""<body><nav><div class="wrap"><a class="brand" href="{SITE_URL}#top"><span class="prompt">❯</span> zpd <span class="brand-dim">/ paper code</span></a>
<div class="navlinks"><button class="theme-toggle" id="theme-toggle" type="button" aria-label="Switch to light theme">light</button></div></div></nav>
<main class="proof-page"><section><div class="wrap">{breadcrumb_html(crumbs)}
<span class="eyebrow">Lean 4 code · {len(files)} source files</span>
<h1>{paper['title_html']} — Lean code</h1>
<p><a href="../../pdf/{esc(paper['pdf'])}">PDF</a>{alpha} · <span class="paper-status {paper['state']}">Lean formalization: {esc(paper['status'])}</span></p>
<h2>Result declarations</h2><ul class="module-list">{''.join(declarations)}</ul>
<h2>Entry modules</h2><ul class="module-list">{module_list(entries)}</ul>
<h2>Imported modules</h2><ul class="module-list">{module_list(files - entries)}</ul>
</div></section></main><script>{self.theme_js}</script></body></html>"""
        target.parent.mkdir(parents=True, exist_ok=True)
        head = page_head(title, description, canonical, schemas, self.css)
        head = head.replace("<style>", '<link rel="stylesheet" href="../../assets/katex/katex.min.css"><style>', 1)
        target.write_text(head + body, encoding="utf-8")
