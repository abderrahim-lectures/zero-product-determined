#!/usr/bin/env python3
"""Coverage tests for the site's PDF and ordered-proof viewers."""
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

    def test_correction_without_a_node_names_the_data_gap(self):
        page = self.site.proof_page_html(
            "refuted", "**A correction.** The printed direction is reversed.",
            {"slug": "direction-correction", "roots": [], "gap": "No node records this source correction."}, {}, {},
        )
        self.assertIn("No node records this source correction", page)
        self.assertIn("No completed proof chain", page)


if __name__ == "__main__":
    unittest.main()
