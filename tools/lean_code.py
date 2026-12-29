#!/usr/bin/env python3
"""Generate static, linked Lean source pages for the public ZPD programme."""
import json
import re
from collections import defaultdict
from pathlib import Path

from lean_html import (anchor_for, breadcrumb_html, esc, page_head,
                       schema_breadcrumbs)
from lean_metadata import *  # re-export the existing metadata API
from lean_notes import reading_for_line
from lean_parser import LeanSourceIndex


class LeanCodeSite(LeanSourceIndex):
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
        self.documentation.validate_used(self.used_files)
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
        (code_root / "paper-items.json").write_text(
            json.dumps({"items": self._paper_item_index()}, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        coverage = self.documentation.coverage(self.sources, self.used_files, self.file_papers)
        (code_root / "coverage.json").write_text(json.dumps(coverage, indent=2) + "\n", encoding="utf-8")
        print("code pages: 20 paper indexes;", len(self.used_files), "modules;", len(self.references),
              "proof references;", coverage["paper_items"], "paper-item links;",
              coverage["supporting"], "supporting declarations")

    def _paper_item_index(self):
        declarations_by_item = defaultdict(list)
        for relative in sorted(self.used_files):
            source = self.sources[relative]
            for full, (_line, anchor) in source["declarations"].items():
                for item in self.documentation.items_for(relative, full, self.file_papers):
                    declarations_by_item[item["slug"], item["label"]].append(
                        {"name": full, "url": f"code/source/{relative}.html#{anchor}"})
        records = []
        for paper in self.documentation.papers.values():
            for item in paper["items"]:
                record = dict(item)
                record["slug"] = paper["slug"]
                record["pdf"] = paper["pdf"]
                declarations = declarations_by_item.get((paper["slug"], item["label"]), [])
                expected_name = "paper_" + re.sub(r"\W+", "_", item["label"]).strip("_")
                entries = self.paper_files[paper["slug"]]["entries"]
                def navigation_rank(entry):
                    relative = entry["url"].split("code/source/", 1)[1].split(".html#", 1)[0]
                    name = entry["name"].rsplit(".", 1)[-1]
                    return (relative not in entries, name != expected_name,
                            not name.startswith("paper_"), name, entry["url"])
                declarations.sort(key=navigation_rank)
                record["declarations"] = declarations
                record["fallback"] = f"code/{paper['slug']}/"
                records.append(record)
        return records

    def _source_url(self, relative):
        return SITE_URL + "code/source/" + relative + ".html"

    def _declaration_documentation(self, relative, full):
        items = self.documentation.items_for(relative, full, self.file_papers)
        note = self.documentation.note_for(relative, full, items)
        note_html = f' — <span class="declaration-note">{esc(note)}</span>'
        label = '<span class="supporting-declaration">supporting declaration</span>'
        links = []
        for item in items:
            href = self.documentation.pdf_href(relative, item)
            text = f"{item['kind']} {item['number']}, p. {item['page']}"
            links.append(f'<a class="paper-item-link" href="{esc(href)}" '
                         f'aria-label="{esc(full)} corresponds to {esc(text)}" '
                         f'title="{esc(item["slug"])} · {esc(item["label"])}">{esc(text)}</a>')
        if items:
            label = '<span class="paper-item-links">Paper: ' + " · ".join(links) + "</span>"
        return f'<span class="declaration-annotation">{label}{note_html}</span>', bool(items)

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
        declaration_docs = defaultdict(list)
        mapped_count = 0
        for full, (number, anchor) in source["declarations"].items():
            anchors[number].append(anchor)
            doc_html, mapped = self._declaration_documentation(relative, full)
            declaration_docs[number].append(doc_html)
            mapped_count += int(mapped)
        code_lines = self._code_lines(source["text"])
        lines = []
        for number, line in enumerate(source["lines"], 1):
            marker = "".join(f'<span class="decl-anchor" id="{anchor}"></span>' for anchor in anchors[number])
            reading = reading_for_line(code_lines[number - 1]) if not declaration_docs[number] else ""
            reading_html = (f'<span class="declaration-annotation"> — '
                            f'<span class="lean-reading">{esc(reading)}</span></span>') if reading else ""
            lines.append(
                f'<span class="code-line" id="L{number}">{marker}'
                f'<a class="line-number" href="#L{number}" aria-label="Line {number}">{number}</a>'
                f'<span class="line-text">{esc(line)}</span>{"".join(declaration_docs[number])}{reading_html}</span>'
            )
        papers = "".join(f'<li><a href="{SITE_URL}code/{slug}/">{esc(PAPER_SHORT[slug])}</a></li>'
                         for slug in sorted(self.file_papers[relative]))
        github = REPOSITORY_URL + "/blob/main/lean/Research/Zpd/" + relative
        body = f"""<body><nav><div class="wrap"><a class="brand" href="{SITE_URL}#top"><span class="prompt">❯</span> zpd <span class="brand-dim">/ Lean source</span></a>
<div class="navlinks"><button class="theme-toggle" id="theme-toggle" type="button" aria-label="Switch to light theme">light</button></div></div></nav>
<main class="proof-page"><section><div class="wrap">{breadcrumb_html(crumbs)}
<span class="eyebrow">Lean 4 source · {len(source['lines'])} lines · {declaration_count} declarations</span>
<h1><code>{esc(relative)}</code></h1>
<p class="paper-idea"><strong>The idea.</strong> An algebra is zero product determined when every bilinear functional that vanishes on zero products factors through multiplication. This page shows the Lean definitions and proof steps behind that idea. A paper link appears beside each declaration whose paper item is recorded.</p>
<p><a href="{esc(github)}" target="_blank" rel="noopener">View this file on GitHub</a></p>
<h2>Papers using this module</h2><ul class="module-list">{papers}</ul>
<p class="paper-doc-summary">{mapped_count} declarations link to numbered paper items and PDF pages. {declaration_count - mapped_count} supporting declarations have no one-to-one numbered item recorded.</p>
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
