#!/usr/bin/env python3
"""Coverage tests for the site's PDF and ordered-proof viewers."""
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
import unittest
from html import unescape
from html.parser import HTMLParser
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent


class SiteParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links = []
        self.ids = set()

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if "id" in values:
            self.ids.add(values["id"])
        if tag == "a":
            self.links.append(values)


class SourceTextParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.lines = []
        self.ids = []
        self.current = None

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if "id" in values:
            self.ids.append(values["id"])
        if tag == "span" and "line-text" in values.get("class", "").split():
            self.current = []

    def handle_endtag(self, tag):
        if tag == "span" and self.current is not None:
            self.lines.append("".join(self.current))
            self.current = None

    def handle_data(self, data):
        if self.current is not None:
            self.current.append(data)


class SiteViewersTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(
            [sys.executable, "-I", str(REPO / "tools" / "make_site.py")],
            cwd=REPO,
            check=True,
            capture_output=True,
            text=True,
        )
        cls.page = (REPO / "docs" / "index.html").read_text(encoding="utf-8")
        cls.parser = SiteParser()
        cls.parser.feed(cls.page)
        spec = importlib.util.spec_from_file_location("make_site", REPO / "tools" / "make_site.py")
        cls.site = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.site)

    def test_every_paper_pdf_link_uses_the_published_local_file(self):
        links = [a for a in self.parser.links if "pdf-link" in a.get("class", "").split()]
        self.assertEqual(len(links), 20)
        for link in links:
            href = link.get("href", "")
            self.assertTrue(href.startswith("pdf/"), href)
            self.assertTrue((REPO / "docs" / href).is_file(), href)
            self.assertEqual(link.get("data-pdf"), href)

    def test_every_paper_has_a_local_lean_code_page(self):
        links = [a for a in self.parser.links if "lean-code-link" in a.get("class", "").split()]
        self.assertEqual(len(links), 20)
        self.assertEqual(len({a.get("href") for a in links}), 20)
        for link in links:
            href = link.get("href", "")
            self.assertTrue(href.startswith("code/"), href)
            page = REPO / "docs" / href
            if page.is_dir():
                page = page / "index.html"
            self.assertTrue(page.is_file(), href)
            text = page.read_text(encoding="utf-8")
            self.assertIn("Lean code", text)
            self.assertIn("lean-declaration-link", text)

    def test_native_pdf_dialog_and_direct_fallback_exist(self):
        self.assertIn("pdf-dialog", self.parser.ids)
        self.assertIn("pdf-frame", self.parser.ids)
        self.assertIn("pdf-direct", self.parser.ids)
        self.assertIn("pdf-close", self.parser.ids)
        self.assertIn("pdf-clear", self.parser.ids)
        self.assertIn("pdf-storage-status", self.parser.ids)
        self.assertIn("showModal", self.page)
        self.assertIn("pdfjs/web/viewer.html", self.page)

    def test_pdfjs_viewer_assets_and_highlight_hook_exist(self):
        required = [
            "LICENSE", "build/pdf.mjs", "build/pdf.worker.mjs", "web/viewer.html",
            "web/viewer.mjs", "web/viewer.css", "web/highlights.js",
            "web/locale/locale.json", "web/locale/en-US/viewer.ftl",
            "web/cmaps/LICENSE", "web/standard_fonts/LICENSE_FOXIT",
            "web/standard_fonts/LICENSE_LIBERATION", "web/iccs/LICENSE",
            "web/iccs/CGATS001Compat-v2-micro.icc", "web/wasm/jbig2.wasm",
            "web/wasm/openjpeg.wasm", "web/wasm/qcms_bg.wasm",
            "web/wasm/LICENSE_JBIG2", "web/wasm/LICENSE_OPENJPEG",
            "web/wasm/LICENSE_QCMS",
        ]
        for name in required:
            self.assertTrue((REPO / "docs" / "pdfjs" / name).is_file(), name)
        viewer = (REPO / "docs" / "pdfjs" / "web" / "viewer.html").read_text(encoding="utf-8")
        self.assertLess(viewer.index('src="highlights.js"'), viewer.index('src="viewer.mjs"'))
        persistence = (REPO / "docs" / "pdfjs" / "web" / "highlights.js").read_text(encoding="utf-8")
        self.assertIn("saveDocument()", persistence)
        self.assertIn("indexedDB.open", persistence)
        self.assertIn("zpdFlushAnnotations", persistence)
        self.assertIn("disablePreferences", persistence)
        self.assertIn("sandboxBundleSrc", persistence)
        self.assertIn("secondaryOpenFile", persistence)
        self.assertNotIn("frame-ancestors", viewer)
        self.assertIn("connect-src 'self'", viewer)
        upstream = (REPO / "docs" / "pdfjs" / "UPSTREAM.md").read_text(encoding="utf-8")
        self.assertIn("fcbe9ba21d9911843e3502adc178a7f549a524a4055f887bedc942e5490c6ba1", upstream)

    def test_annotation_write_guards_are_atomic_and_portable(self):
        persistence = (REPO / "docs" / "pdfjs" / "web" / "highlights.js").read_text(encoding="utf-8")
        write_body = persistence.split("async function writeSavedDocument", 1)[1].split("function putSavedDocument", 1)[0]
        self.assertIn('database.transaction(STORE_NAME, "readwrite")', write_body)
        self.assertIn("store.get(pdfUrl)", write_body)
        self.assertNotIn("getSavedDocument()", write_body)
        self.assertIn("return writeSavedDocument(bytes, false)", persistence)
        self.assertIn("return writeSavedDocument(null, true)", persistence)
        self.assertIn("crypto.getRandomValues", persistence)

    def test_generator_publishes_every_pdf_version(self):
        stale = REPO / "docs" / "pdf" / "stale-version.pdf"
        stale.write_bytes(b"stale")
        subprocess.run(
            [sys.executable, "-I", str(REPO / "tools" / "make_site.py")],
            cwd=REPO, check=True, capture_output=True, text=True,
        )
        self.assertFalse(stale.exists())
        source = {p.name: p.read_bytes() for p in (REPO / "pdf").glob("*.pdf")}
        published = {p.name: p.read_bytes() for p in (REPO / "docs" / "pdf").glob("*.pdf")}
        self.assertGreater(len(source), 0)
        self.assertEqual(published, source)


    def test_every_result_has_one_valid_ordered_proof_page(self):
        mappings = json.loads((REPO / "tools" / "result-proofs.json").read_text(encoding="utf-8"))
        nodes = self.site.load_proof_nodes(REPO / "tools" / "proof-data.json")
        links = [a for a in self.parser.links if "proof-chain-link" in a.get("class", "").split()]
        self.assertEqual(len(links), 44)
        actual_targets = {a["href"] for a in links}
        expected_targets = set()
        result_ids = re.findall(r'id="(result-[^"]+)"', self.page)
        self.assertEqual(len(result_ids), 44)
        self.assertEqual(len(set(result_ids)), 44)
        for group, count in (("proved", 26), ("refuted", 9), ("open", 9)):
            self.assertEqual(len(mappings[group]), count)
            for entry in mappings[group]:
                slug = entry["slug"]
                filename = f"{group}-{slug}.html"
                expected_targets.add("proofs/" + filename)
                proof_page = (REPO / "docs" / "proofs" / filename).read_text(encoding="utf-8")
                chain = self.site.proof_chain(entry["roots"], nodes)
                self.assertEqual(proof_page.count('<li id="step-'), len(chain), filename)
                for node in chain:
                    position = proof_page.index(f'id="step-{node["id"]}"')
                    for dependency in node.get("depends_on", []) or []:
                        if dependency in {n["id"] for n in chain}:
                            self.assertLess(proof_page.index(f'id="step-{dependency}"'), position)
                if entry.get("gap"):
                    self.assertIn("Claim not covered by the current proof data.", proof_page)
                if not chain:
                    self.assertIn("No completed proof chain", proof_page)
                self.assertNotIn('href="#ref-', proof_page)
                for reference in re.findall(r'href="\.\./index\.html#(ref-[^"]+)"', proof_page):
                    self.assertIn(reference, self.parser.ids)
        self.assertEqual(len(expected_targets), 44)
        self.assertEqual(actual_targets, expected_targets)


    def test_no_result_has_an_unresolved_proof_data_gap(self):
        mappings = json.loads((REPO / "tools" / "result-proofs.json").read_text(encoding="utf-8"))
        for group in ("proved", "refuted", "open"):
            for entry in mappings[group]:
                self.assertNotIn("gap", entry, f"{group}/{entry['slug']}")
        for path in (REPO / "docs" / "proofs").glob("*.html"):
            self.assertNotIn("Claim not covered by the current proof data.", path.read_text(encoding="utf-8"), path.name)

    def test_lean_declaration_links_and_code_page_seo(self):
        def schemas(text):
            result = []
            for block in re.findall(r'<script type="application/ld\+json">(.*?)</script>', text, re.S):
                data = json.loads(block)
                result.extend(data.get("@graph", [data]))
            return result

        sitemap = (REPO / "docs" / "sitemap.xml").read_text(encoding="utf-8")
        sitemap_urls = re.findall(r"<loc>(.*?)</loc>", sitemap)
        self.assertEqual(len(sitemap_urls), len(set(sitemap_urls)))
        canonical_urls = []
        titles, descriptions = [], []
        for path in (REPO / "docs" / "proofs").glob("*.html"):
            text = path.read_text(encoding="utf-8")
            relative = path.relative_to(REPO / "docs").as_posix()
            canonical = self.site.SITE_URL + relative
            canonical_urls.append(canonical)
            self.assertIn(f'<link rel="canonical" href="{canonical}">', text, relative)
            self.assertIn(canonical, sitemap, relative)
            self.assertIn('<meta name="robots" content="index,follow">', text)
            self.assertTrue(any(item.get("@type") == "WebPage" for item in schemas(text)), relative)
            self.assertIn("BreadcrumbList", text, relative)
            self.assertIn('aria-label="Breadcrumb"', text, relative)
            titles.append(re.search(r"<title>(.*?)</title>", text, re.S).group(1))
            descriptions.append(re.search(r'<meta name="description" content="([^"]+)"', text).group(1))
            for href in re.findall(r'class="lean-declaration-link" href="([^"]+)"', text):
                target, anchor = href.split("#", 1)
                source = (path.parent / target).resolve()
                self.assertTrue(source.is_file(), href)
                self.assertIn(f'id="{anchor}"', source.read_text(encoding="utf-8"), href)

        pages = list((REPO / "docs" / "code").glob("**/*.html"))
        self.assertEqual(len(pages), 1852)
        for path in pages:
            text = path.read_text(encoding="utf-8")
            relative = path.relative_to(REPO / "docs").as_posix()
            canonical = self.site.SITE_URL + (relative[:-len("index.html")] if path.name == "index.html" else relative)
            canonical_urls.append(canonical)
            for pattern in (r"<title>.+?</title>", r'<meta name="description" content="[^"]+">',
                            r'<link rel="canonical" href="[^"]+">', r'<meta name="robots" content="index,follow">',
                            r"<h1>.*?</h1>"):
                self.assertEqual(len(re.findall(pattern, text, re.S)), 1, relative)
            self.assertIn(f'<link rel="canonical" href="{canonical}">', text, relative)
            self.assertIn(canonical, sitemap, relative)
            self.assertIn("BreadcrumbList", text, relative)
            self.assertIn('aria-label="Breadcrumb"', text, relative)
            title = re.search(r"<title>(.*?)</title>", text, re.S).group(1)
            description = re.search(r'<meta name="description" content="([^"]+)"', text).group(1)
            self.assertIn("Lean", title, relative)
            self.assertGreaterEqual(len(description), 40, relative)
            titles.append(title)
            descriptions.append(description)
            metadata = schemas(text)
            for href in re.findall(r'class="lean-declaration-link" href="([^"]+)"', text):
                target, anchor = href.split("#", 1)
                source = (path.parent / target).resolve()
                self.assertTrue(source.is_file(), href)
                self.assertIn(f'id="{anchor}"', source.read_text(encoding="utf-8"), href)
            for href in re.findall(r'class="module-link" href="([^"]+)"', text):
                target = (path.parent / href).resolve()
                self.assertTrue(target.is_relative_to(REPO / "docs" / "code" / "source"), href)
                self.assertTrue(target.is_file(), href)
            if relative.startswith("code/source/"):
                self.assertIn('id="code"', text, relative)
                code = [item for item in metadata if item.get("@type") == "SoftwareSourceCode"]
                self.assertEqual(len(code), 1, relative)
                self.assertEqual(code[0].get("programmingLanguage"), "Lean 4", relative)
                self.assertEqual(code[0].get("url"), canonical, relative)
            else:
                self.assertIn("../../assets/katex/katex.min.css", text, relative)
                for href in re.findall(r'href="(\.\./\.\./(?:pdf|proofs)/[^"]+)"', text):
                    self.assertTrue((path.parent / href).resolve().is_file(), href)
                page = [item for item in metadata if item.get("@type") == "CollectionPage"]
                self.assertEqual(len(page), 1, relative)
                visible_modules = len(re.findall(r'class="module-link"', text))
                self.assertEqual(page[0]["mainEntity"]["numberOfItems"], visible_modules, relative)
        self.assertEqual(len(canonical_urls), len(set(canonical_urls)))
        self.assertEqual(len(titles), len(set(titles)))
        self.assertEqual(len(descriptions), len(set(descriptions)))
        self.assertEqual(len(sitemap_urls), 80 + len(pages))
        viewer = (REPO / "docs" / "pdfjs" / "web" / "viewer.html").read_text(encoding="utf-8")
        self.assertIn('<meta name="robots" content="noindex,follow" />', viewer)
        self.assertNotIn("pdfjs/web/viewer.html", sitemap)


    def test_source_text_is_complete_and_repaired_targets_are_exact(self):
        pages = list((REPO / "docs" / "code" / "source").glob("**/*.html"))
        self.assertEqual(len(pages), 1832)
        for path in pages:
            parser = SourceTextParser()
            text = path.read_text(encoding="utf-8")
            parser.feed(text)
            relative = path.relative_to(REPO / "docs" / "code" / "source").as_posix()[:-len(".html")]
            original = (REPO / "lean" / "Research" / "Zpd" / relative).read_text(encoding="utf-8")
            self.assertEqual(parser.lines, original.splitlines(), relative)
            self.assertEqual(len(parser.ids), len(set(parser.ids)), relative)
            self.assertNotIn("highlight.js", text, relative)
        targets = [
            ("PaperChar2.lean", "Zpd.PaperChar2.paper_thm_227", 4226),
            ("PaperChar2.lean", "Zpd.PaperChar2.paper_prop_unitization", 706),
            ("LieH2.lean", "Zpd.prop_abelian", 233),
            ("LieH2.lean", "Zpd.prop_l4_h2", 334),
            ("LieH2.lean", "Zpd.thm_l4_not_zpd", 501),
        ]
        for relative, declaration, line in targets:
            text = (REPO / "docs" / "code" / "source" / (relative + ".html")).read_text(encoding="utf-8")
            anchor = hashlib.sha256(declaration.encode("utf-8")).hexdigest()[:20]
            line_pos = text.index(f'id="L{line}"')
            anchor_pos = text.index(f'id="decl-{anchor}"')
            text_pos = text.index('class="line-text"', line_pos)
            self.assertLess(line_pos, anchor_pos, declaration)
            self.assertLess(anchor_pos, text_pos, declaration)
        expected_counts = {
            "ConnectedSpaceSharp.lean": 21,
            "Dim7Assembly.lean": 3,
            "FzpdF4Arithmetic.lean": 139,
        }
        for relative, count in expected_counts.items():
            text = (REPO / "docs" / "code" / "source" / (relative + ".html")).read_text(encoding="utf-8")
            self.assertIn(f" · {count} declarations</span>", text, relative)

    def test_every_declaration_has_verified_paper_documentation_or_support_label(self):
        coverage = json.loads((REPO / "docs" / "code" / "coverage.json").read_text(encoding="utf-8"))
        self.assertEqual(coverage, {"declarations": 33027, "paper_items": 500, "supporting": 32527})
        totals = {"declarations": 0, "paper_items": 0, "supporting": 0}
        note_count = 0
        for path in (REPO / "docs" / "code" / "source").glob("**/*.html"):
            text = path.read_text(encoding="utf-8")
            totals["declarations"] += text.count('class="decl-anchor"')
            note_count += text.count('class="declaration-note"')
            totals["paper_items"] += text.count('class="paper-item-links"')
            totals["supporting"] += text.count('class="supporting-declaration"')
            for href in re.findall(r'class="paper-item-link" href="([^"]+)"', text):
                target, fragment = href.split("#", 1)
                self.assertTrue((path.parent / target).resolve().is_file(), href)
                self.assertRegex(fragment, r"^page=[1-9][0-9]*$", href)
        self.assertEqual(totals, coverage)
        self.assertEqual(note_count, coverage["declarations"])
        infinite = (REPO / "docs" / "code" / "source" / "PaperInfiniteUnital.lean.html").read_text(encoding="utf-8")
        self.assertIn('aria-label="Zpd.PaperInfiniteUnital.paper_thm_a01_main corresponds to Theorem 4.2, p. 4"', infinite)
        self.assertIn('href="../../pdf/zpd-infinite-unital-v1.pdf#page=4"', infinite)
        sharp = (REPO / "docs" / "code" / "source" / "ConnectedSpaceSharp.lean.html").read_text(encoding="utf-8")
        self.assertIn("4 declarations link to numbered paper items and PDF pages. 17 supporting declarations", sharp)
        self.assertIn("Zpd.ConnectedSpaceSharp.sharp_main_theorem corresponds to Theorem 5.1, p. 5", sharp)

    def test_human_notes_and_pdf_item_navigation_cover_every_declaration(self):
        foundation = (REPO / "docs" / "code" / "source" / "Foundation.lean.html").read_text(encoding="utf-8")
        match = re.search(r'<span class="code-line" id="L73">(.*?)(?=<span class="code-line" id="L74">)', foundation, re.S)
        self.assertTrue(match)
        line = match.group(1)
        self.assertIn("Zpd.IsZPDAlgebra corresponds to Definition 1.1, p. 1", line)
        self.assertIn("every bilinear functional that vanishes on zero products factors through multiplication", line)
        self.assertIn("An algebra is zero product determined", foundation)
        spec = importlib.util.spec_from_file_location("lean_notes", REPO / "tools" / "lean_notes.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        self.assertEqual(module.reading_for_line("  intro x"), "Introduce hypotheses into the proof context.")
        self.assertEqual(module.reading_for_line("  rw [foo]"), "Rewrite with the named lemmas.")
        self.assertEqual(module.reading_for_line("  · exact h"), "Work on the next subgoal. Finish the current goal with this term.")
        tactic_readings = {
            "rintro t ⟨x, y, rfl⟩": "Introduce hypotheses and destructure their data.",
            "rwa [foo]": "Rewrite with the named lemmas, then close with an assumption.",
            "fin_cases x": "Split into the finite cases of this value.",
            "classical": "Allow classical reasoning in this proof.",
            "subst x": "Substitute an equality and remove the variable.",
            "haveI h := inferInstance": "Add an intermediate fact to the typeclass context.",
            "all_goals exact h": "Apply the following tactic to every remaining goal.",
            "case left => exact h": "Select a named case.",
            "push_cast": "Push coercions through the expression.",
            "ring_nf": "Normalize expressions by ring arithmetic.",
            "gcongr": "Reduce the goal by congruence and monotonicity.",
            "with_unfolding_all exact h": "Run the following tactic with definitions unfolded.",
            "linear_combination h0 + h1": "Finish an equality by the displayed linear combination of hypotheses.",
            "conv_lhs => rw [foo]": "Focus a conversion on the left-hand side.",
            "split_ifs <;> rfl": "Split on the conditions in if expressions.",
        }
        for source, reading in tactic_readings.items():
            self.assertEqual(module.reading_for_line("  " + source), reading, source)
        index = json.loads((REPO / "docs" / "code" / "paper-items.json").read_text(encoding="utf-8"))["items"]
        self.assertEqual(len(index), 504)
        zpd = next(item for item in index if item["slug"] == "zpd-char2-nonunital" and item["label"] == "def:zpd")
        self.assertEqual(zpd["declarations"][0]["url"], "code/source/Foundation.lean.html#decl-0b8165cc1a4ba4a5f54a")
        for item in index:
            self.assertTrue(item["declarations"] or item["fallback"].startswith("code/"), item["label"])
        viewer = (REPO / "docs" / "pdfjs" / "web" / "viewer.html").read_text(encoding="utf-8")
        self.assertIn('src="paper-links.js"', viewer)
        self.assertIn('href="paper-links.css"', viewer)

    def test_local_and_anonymous_declarations_have_anchors_and_notes(self):
        balanced = (REPO / "docs" / "code" / "source" / "BalancedTensorRing.lean.html").read_text(encoding="utf-8")
        line = re.search(r'<span class="code-line" id="L347">(.*?)(?=<span class="code-line" id="L348">)', balanced, re.S).group(1)
        self.assertIn('class="decl-anchor"', line)
        self.assertIn('class="declaration-note"', line)
        self.assertIn("with multiplication", line)
        dim8 = (REPO / "docs" / "code" / "source" / "Dim8BlockInvariants.lean.html").read_text(encoding="utf-8")
        line = re.search(r'<span class="code-line" id="L273">(.*?)(?=<span class="code-line" id="L274">)', dim8, re.S).group(1)
        self.assertIn('class="decl-anchor"', line)
        self.assertIn("Typeclass instance a4RightSMul", line)

    def test_pdf_items_prefer_the_paper_entry_and_exact_result_declaration(self):
        index = json.loads((REPO / "docs" / "code" / "paper-items.json").read_text(encoding="utf-8"))["items"]
        expected = {
            ("zpd-char2-nonunital", "cor:counterexample-reduction"):
                ("Zpd.PaperChar2.paper_cor_counterexample_reduction_i", "code/source/PaperChar2.lean.html#"),
            ("zpd-nullstellensatz-m2", "ex:pi2"):
                ("Zpd.PaperM2.paper_ex_pi2", "code/source/PaperNullstellensatzM2.lean.html#"),
            ("zpd-affine-rank-a4", "thm:affine-rank-bound"):
                ("Zpd.PaperAffineRankA4.paper_thm_affine_rank_bound_full", "code/source/PaperAffineRankA4.lean.html#"),
        }
        for (slug, label), (name, url) in expected.items():
            item = next(item for item in index if item["slug"] == slug and item["label"] == label)
            self.assertEqual(item["declarations"][0]["name"], name)
            self.assertTrue(item["declarations"][0]["url"].startswith(url), item["declarations"][0])

    def test_section_comments_cannot_attach_an_earlier_result(self):
        text = (REPO / "docs" / "code" / "source" / "PaperChar2.lean.html").read_text(encoding="utf-8")
        match = re.search(r'<span class="code-line" id="L735">(.*?)(?=<span class="code-line" id="L736">)', text, re.S)
        self.assertTrue(match)
        line = match.group(1)
        self.assertIn('class="supporting-declaration"', line)
        self.assertNotIn('class="paper-item-links"', line)
        self.assertNotIn("prop:unitization", line)
        self.assertNotIn("thm:matrix-char2", line)

    def test_prerequisite_label_is_not_made_the_declarations_item(self):
        text = (REPO / "docs" / "code" / "source" / "AffineRankA4Reductions.lean.html").read_text(encoding="utf-8")
        match = re.search(r'<span class="code-line" id="L193">(.*?)(?=<span class="code-line" id="L194">)', text, re.S)
        self.assertTrue(match)
        line = match.group(1)
        self.assertEqual(line.count('class="paper-item-links"'), 1)
        self.assertIn("paper_cor_upper_41_of_lem_upper_41 corresponds to Corollary 10.2, p. 22", line)
        self.assertNotIn("corresponds to Lemma 10.1", line)

    def test_assumption_first_comments_need_an_explicit_conclusion_override(self):
        text = (REPO / "docs" / "code" / "source" / "PaperAffineRankN11.lean.html").read_text(encoding="utf-8")
        match = re.search(r'<span class="code-line" id="L140">(.*?)(?=<span class="code-line" id="L141">)', text, re.S)
        self.assertTrue(match)
        line = match.group(1)
        self.assertIn("paper_thm_n11_main_of_upper corresponds to Theorem 7.1, p. 9", line)
        self.assertNotIn("corresponds to Corollary 4.4", line)
        monomial = (REPO / "docs" / "code" / "source" / "PaperAffineRankMonomial.lean.html").read_text(encoding="utf-8")
        match = re.search(r'<span class="code-line" id="L489">(.*?)(?=<span class="code-line" id="L490">)', monomial, re.S)
        self.assertTrue(match)
        line = match.group(1)
        self.assertIn('class="supporting-declaration"', line)
        self.assertNotIn("corresponds to Proposition 4.7", line)

    def test_override_values_and_unused_modules_are_rejected(self):
        nodes = self.site.load_proof_nodes(REPO / "tools" / "proof-data.json")
        code = self.site.LeanCodeSite(REPO, nodes, self.site.CSS, self.site.THEME_JS)
        key = "FzpdM2Computation.lean::Zpd.FZPDM2.finrank_M2"
        code.documentation.overrides = {key: {"slug": "no-such-paper", "label": "thm:no-such-item"}}
        with self.assertRaises(SystemExit):
            code.documentation.scan(code.sources)
        code.documentation.overrides = {key: {"slug": "zpd-fzpd-m2", "label": "thm:uniform-deg3"}}
        code.documentation.scan(code.sources)
        with self.assertRaises(SystemExit):
            code.documentation.validate_used(set(code.sources) - {"FzpdM2Computation.lean"})

    def test_paper_item_index_matches_source_labels_and_pdf_pages(self):
        spec = importlib.util.spec_from_file_location("paper_docs", REPO / "tools" / "paper_docs.py")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        documentation = module.PaperDocumentation(REPO)
        self.assertEqual(documentation.verify_pdf_pages(), 504)

    def test_generator_is_split_into_focused_modules(self):
        required = {
            "site_data.py", "site_render.py", "site_assets.py", "paper_code.py",
            "home_page.py", "proof_pages.py", "publish.py", "lean_metadata.py",
            "lean_html.py", "lean_parser.py", "lean_code.py", "paper_docs.py",
        }
        for name in required:
            path = REPO / "tools" / name
            self.assertTrue(path.is_file(), name)
            self.assertLess(len(path.read_text(encoding="utf-8").splitlines()), 800, name)
        self.assertLess(len((REPO / "tools" / "make_site.py").read_text(encoding="utf-8").splitlines()), 100)
        self.assertLess(len((REPO / "tools" / "lean_code.py").read_text(encoding="utf-8").splitlines()), 250)
        for name in ("PDF_JS", "cite_tokens", "esc", "html", "md_text", "proof_metadata", "shutil", "subprocess", "table"):
            self.assertTrue(hasattr(self.site, name), name)

    def test_stale_code_pages_are_removed(self):
        stale = REPO / "docs" / "code" / "stale" / "index.html"
        stale.parent.mkdir(parents=True, exist_ok=True)
        stale.write_text("stale", encoding="utf-8")
        subprocess.run(
            [sys.executable, "-I", str(REPO / "tools" / "make_site.py")],
            cwd=REPO, check=True, capture_output=True, text=True,
        )
        self.assertFalse(stale.exists())
        self.assertFalse(stale.parent.exists())


    def test_titles_and_accessibility_labels_have_no_raw_latex(self):
        for link in self.parser.links:
            if set(link.get("class", "").split()) & {"pdf-link", "proof-chain-link"}:
                self.assertNotIn("\\", link.get("aria-label", ""))
        for path in (REPO / "docs" / "proofs").glob("*.html"):
            page = path.read_text(encoding="utf-8")
            title = re.search(r"<title>(.*?)</title>", page, re.S).group(1)
            description = re.search(r'<meta name="description" content="([^"]*)"', page).group(1)
            heading = re.search(r"<h1>(.*?)</h1>", page, re.S).group(1)
            visible_heading = re.sub(r"<math\b.*?</math>", "", heading, flags=re.S)
            visible_heading = unescape(re.sub(r"<[^>]+>", "", visible_heading))
            self.assertNotIn("\\", title, path.name)
            self.assertNotIn("\\", description, path.name)
            self.assertNotIn("\\", visible_heading, path.name)
            self.assertNotIn("mathbb", title, path.name)
            self.assertNotRegex(title, r"[_^]", path.name)
            self.assertNotRegex(description, r"[_^]", path.name)
            self.assertNotIn("mathbb", visible_heading, path.name)
            self.assertNotIn("⁾", title, path.name)
            self.assertNotIn("₍", title, path.name)
            self.assertNotIn("⁾", visible_heading, path.name)
            self.assertNotIn("₍", visible_heading, path.name)
            self.assertNotIn("*", visible_heading, path.name)

    def test_proof_pages_have_no_raw_tex_or_markdown(self):
        for path in (REPO / "docs" / "proofs").glob("*.html"):
            page = path.read_text(encoding="utf-8")
            page = re.sub(r"<math\b.*?</math>", "", page, flags=re.S)
            page = re.sub(r"<(style|script)\b.*?</\1>", "", page, flags=re.S)
            text = unescape(re.sub(r"<[^>]+>", "", page))
            self.assertNotIn("\\", text, path.name)
            self.assertNotIn("mathbb", text, path.name)
            self.assertNotIn("$", text, path.name)
            self.assertNotRegex(text, r"(?:^|[\s(])\*(?!\s)([^*]*?\S)\*(?=\s|$)", path.name)


class ProofChainTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        spec = importlib.util.spec_from_file_location("make_site", REPO / "tools" / "make_site.py")
        cls.site = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.site)

    def test_swapped_mappings_are_rejected(self):
        mappings = json.loads((REPO / "tools" / "result-proofs.json").read_text(encoding="utf-8"))["proved"]
        mappings[0], mappings[1] = mappings[1], mappings[0]
        with self.assertRaises(SystemExit):
            self.site.result_list(self.site.SIMPLE_PROVED, "proved", {}, mappings)
        mappings[0]["slug"] = mappings[1]["slug"]
        with self.assertRaises(SystemExit):
            self.site.result_list(self.site.SIMPLE_PROVED, "proved", {}, mappings)

    def test_katex_errors_are_rejected_on_any_generated_page(self):
        with self.assertRaises(SystemExit):
            self.site.check_katex_output('<span class="katex-error">bad</span>', "proof fixture")

    def test_emphasis_never_removes_literal_proof_stars(self):
        proof = self.site.render_proof_text("U=<q_10*,q_16*>; x*y=y*x", {})
        self.assertEqual(proof.count("*"), 4)
        self.assertIn("q₁₀*,q₁₆*", proof)
        title = self.site.render_mixed("(*Paper $M_2(F)$* v1)", {})
        self.assertNotIn("*", title)
        self.assertIn("Paper M_2(F) v1", title)

    def test_reviewed_evidence_is_linked(self):
        nodes = self.site.load_proof_nodes(REPO / "tools" / "proof-data.json")
        abstract = nodes["res_balanced_tensor_abstract_counterexamples"]
        self.assertIn("res_reduced_torsion_properties", abstract["depends_on"])
        self.assertIn("res_reduced_torsion_rp", abstract["depends_on"])
        self.assertIn("RPD_abstract_tensor_counterexample", abstract["lean"])
        orbits = nodes["res_fzpd_orbit_counts"]
        self.assertIn("res_fzpd_orbit_deg3", orbits["depends_on"])
        self.assertIn("paper_prop_orbit_deg3", orbits["lean"])

    def test_dependencies_are_first_and_shared_nodes_appear_once(self):
        nodes = {
            "A": {"id": "A", "kind": "theorem", "depends_on": ["B", "R"]},
            "B": {"id": "B", "kind": "lemma", "depends_on": []},
            "C": {"id": "C", "kind": "corollary", "depends_on": ["B"]},
            "R": {"id": "R", "kind": "reference", "depends_on": []},
        }
        chain = self.site.proof_chain(["A", "C"], nodes)
        self.assertEqual([n["id"] for n in chain], ["B", "A", "C"])

    def test_verified_connected_space_order(self):
        nodes = self.site.load_proof_nodes(REPO / "tools" / "proof-data.json")
        chain = self.site.proof_chain(["res_cs_main"], nodes)
        self.assertEqual(
            [n["id"] for n in chain],
            ["res_cs_cutoff", "res_cs_multiplier", "res_cs_D_zpd", "res_cs_A_zpd",
             "res_cs_idem_A", "res_cs_infinite_dim", "res_cs_main"],
        )

    def test_unknown_nodes_and_cycles_are_rejected(self):
        with self.assertRaises(SystemExit):
            self.site.proof_chain(["missing"], {})
        with self.assertRaises(SystemExit):
            self.site.proof_chain(["A"], {"A": {"id": "A", "depends_on": ["B"]}})
        cyclic = {
            "A": {"id": "A", "kind": "lemma", "depends_on": ["B"]},
            "B": {"id": "B", "kind": "lemma", "depends_on": ["A"]},
        }
        with self.assertRaises(SystemExit):
            self.site.proof_chain(["A"], cyclic)

    def test_static_proof_page_contains_the_ordered_steps(self):
        nodes = self.site.load_proof_nodes(REPO / "tools" / "proof-data.json")
        page = self.site.proof_page_html(
            "proved", "**Connected space.** The main theorem [[ZpdConnectedSpace]].",
            {"slug": "connected-space", "roots": ["res_cs_main"]}, nodes, {},
        )
        self.assertEqual(page.count('<li id="step-'), 7)
        self.assertLess(page.index('id="step-res_cs_cutoff"'), page.index('id="step-res_cs_main"'))
        self.assertIn('href="../index.html#result-proved-connected-space"', page)
        self.assertIn("Proofs involved, in order", page)
        self.assertNotIn('href="#ref-', page)

    def test_open_question_does_not_claim_a_completed_proof(self):
        page = self.site.proof_page_html(
            "open", "**An open question.** What is still missing?",
            {"slug": "open-question", "roots": []}, {}, {},
        )
        self.assertIn("No completed proof chain", page)
        self.assertNotIn('<ol class="proof-steps">', page)

    def test_unresolved_proof_data_gap_is_rejected(self):
        with self.assertRaises(SystemExit):
            self.site.proof_page_html(
                "refuted", "**A correction.** The printed direction is reversed.",
                {"slug": "direction-correction", "roots": [], "gap": "No node records this source correction."}, {}, {},
            )


if __name__ == "__main__":
    unittest.main()
