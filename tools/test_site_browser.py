#!/usr/bin/env python3
"""Real-browser checks for the PDF and proof-chain site interactions."""
import functools
import importlib.util
import json
import threading
import time
import unittest
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse
from playwright.sync_api import sync_playwright

REPO = Path(__file__).resolve().parent.parent
VIEWPORTS = (
    ("desktop", {"width": 1280, "height": 900}),
    ("phone", {"width": 390, "height": 844},),
)


class QuietHandler(SimpleHTTPRequestHandler):
    def log_message(self, *_args):
        pass


class SiteBrowserTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        handler = functools.partial(QuietHandler, directory=str(REPO / "docs"))
        cls.server = ThreadingHTTPServer(("127.0.0.1", 0), handler)
        cls.thread = threading.Thread(target=cls.server.serve_forever, daemon=True)
        cls.thread.start()
        cls.base = f"http://127.0.0.1:{cls.server.server_port}"
        cls.playwright = sync_playwright().start()
        cls.browser = cls.playwright.chromium.launch(headless=True)

    @classmethod
    def tearDownClass(cls):
        cls.browser.close()
        cls.playwright.stop()
        cls.server.shutdown()
        cls.thread.join()
        cls.server.server_close()

    def new_page(self, context):
        page = context.new_page()
        errors = []
        page.on("pageerror", lambda error: errors.append(str(error)))
        page.on("console", lambda message: errors.append(message.text) if message.type == "error" else None)

        def request_failed(request):
            # Closing the dialog deliberately removes the iframe and cancels its load.
            if request.url.startswith(self.base) and "ERR_ABORTED" not in (request.failure or ""):
                errors.append(request.url + ": " + (request.failure or "failed"))

        page.on("requestfailed", request_failed)
        page.on("response", lambda response: errors.append(f"{response.status} {response.url}")
                if response.status >= 400 else None)
        return page, errors

    def open_pdf(self, page, index):
        page.locator("a.pdf-link").nth(index).click()
        viewer = page.frame_locator("#pdf-frame")
        viewer.locator('.page[data-page-number="1"] > .textLayer .endOfContent').wait_for(
            state="attached", timeout=20000
        )
        return viewer

    def click_pdf_item(self, page, link):
        link.scroll_into_view_if_needed()
        box = link.bounding_box()
        self.assertIsNotNone(box)
        page.mouse.click(box["x"] + box["width"] / 2, box["y"] + box["height"] / 2)

    def wait_for_saved(self, page):
        page.wait_for_function(
            "() => { const state = document.getElementById('pdf-frame').contentWindow.zpdAnnotationState(); "
            "return state.revision > 0 && state.revision === state.savedRevision && !state.saveError; }",
            timeout=20000,
        )

    def create_highlight(self, page, viewer, text):
        target = viewer.locator(
            '.page[data-page-number="1"] > .textLayer span:not(:has(> span))'
        ).filter(has_text=text).first
        target.dblclick(delay=100)
        self.wait_for_saved(page)

    def annotation_geometry(self, page):
        return page.evaluate(
            "() => { const app = document.getElementById('pdf-frame').contentWindow.PDFViewerApplication; "
            "return [...app.pdfDocument.annotationStorage.serializable.map.values()]"
            ".filter(value => value.annotationType === 9 && !value.deleted)"
            ".map(value => ({annotationType: value.annotationType, pageIndex: value.pageIndex, "
            "color: Array.from(value.color || []), quadPoints: Array.from(value.quadPoints || []), "
            "outlines: value.outlines})); }"
        )

    def highlight_svg(self, viewer):
        return viewer.locator('.page[data-page-number="1"] svg.highlight').evaluate_all(
            "nodes => nodes.map(node => node.outerHTML.toLowerCase().replace(/path_\\d+/g, 'path'))"
        )

    def saved_pdf_info(self, page):
        return page.evaluate(
            "() => new Promise((resolve, reject) => {"
            " const request = indexedDB.open('zpd-pdf-annotations', 1);"
            " request.onerror = () => reject(request.error);"
            " request.onsuccess = () => {"
            "   const database = request.result;"
            "   const read = database.transaction('documents', 'readonly').objectStore('documents').getAll();"
            "   read.onerror = () => reject(read.error);"
            "   read.onsuccess = () => { database.close(); resolve(read.result.map(value => ({"
            "     url: value.url, cleared: value.cleared, bytes: value.bytes ? value.bytes.byteLength : 0,"
            "     highlights: value.bytes ? (new TextDecoder('latin1').decode(value.bytes).match(/\\/Highlight/g) || []).length : 0"
            "   }))); };"
            " }; })"
        )

    def wait_for_restored_highlight(self, page, viewer, errors):
        try:
            viewer.locator(".highlightEditor").first.wait_for(timeout=60000)
        except Exception:
            state = page.evaluate(
                "() => { const frame = document.getElementById('pdf-frame'); "
                "const app = frame.contentWindow.PDFViewerApplication; "
                "return {annotationState: frame.contentWindow.zpdAnnotationState(), "
                "status: document.getElementById('pdf-storage-status').textContent, "
                "storageSize: app.pdfDocument ? app.pdfDocument.annotationStorage.size : null, "
                "pages: app.pdfDocument ? app.pdfDocument.numPages : null}; }"
            )
            print("ANNOTATION RESTORE DIAGNOSTICS", state, "SAVED PDF", self.saved_pdf_info(page),
                  "BROWSER ERRORS", errors, flush=True)
            raise

    def annotation_keys(self, page):
        return page.evaluate(
            "() => new Promise((resolve, reject) => {"
            " const request = indexedDB.open('zpd-pdf-annotations', 1);"
            " request.onerror = () => reject(request.error);"
            " request.onsuccess = () => {"
            "   const database = request.result;"
            "   const read = database.transaction('documents', 'readonly').objectStore('documents').getAll();"
            "   read.onsuccess = () => { database.close(); resolve(read.result.filter(value => !value.cleared).map(value => value.url).sort()); };"
            "   read.onerror = () => { database.close(); reject(read.error); };"
            " }; })"
        )

    def test_every_pdf_link_opens_and_closes_the_viewer(self):
        for label, viewport in VIEWPORTS:
            with self.subTest(viewport=label):
                context = self.browser.new_context(
                    viewport=viewport,
                    is_mobile=label == "phone",
                    has_touch=label == "phone",
                    device_scale_factor=1,
                )
                page, errors = self.new_page(context)
                page.goto(self.base + "/index.html")
                links = page.locator("a.pdf-link")
                self.assertEqual(links.count(), 20)
                for index in range(links.count()):
                    link = links.nth(index)
                    expected = link.get_attribute("data-pdf")
                    if index == 0:
                        link.focus()
                        page.keyboard.press("Enter")
                    else:
                        link.click()
                    dialog = page.locator("#pdf-dialog")
                    self.assertTrue(dialog.is_visible())
                    viewer_src = page.locator("#pdf-frame").get_attribute("src")
                    self.assertTrue(urlparse(viewer_src).path.endswith("/pdfjs/web/viewer.html"))
                    self.assertEqual(parse_qs(urlparse(viewer_src).query)["file"][0], self.base + "/" + expected)
                    self.assertTrue(page.locator("#pdf-direct").get_attribute("href").endswith(expected))
                    viewer = page.frame_locator("#pdf-frame")
                    viewer.locator('.page[data-page-number="1"] > .textLayer .endOfContent').wait_for(
                        state="attached", timeout=20000
                    )
                    response = page.request.get(self.base + "/" + expected)
                    self.assertEqual(response.status, 200)
                    self.assertIn("application/pdf", response.headers.get("content-type", ""))
                    self.assertLessEqual(
                        page.evaluate("document.documentElement.scrollWidth"),
                        viewport["width"],
                    )
                    page.locator("#pdf-frame").click(position={"x": 40, "y": 40})
                    page.keyboard.press("Escape")
                    dialog.wait_for(state="hidden", timeout=15000)
                    self.assertTrue(link.evaluate("element => document.activeElement === element"))
                self.assertEqual(errors, [])
                context.close()

    def test_every_pdf_has_a_readable_lean_code_link(self):
        for label, viewport in VIEWPORTS:
            with self.subTest(viewport=label):
                context = self.browser.new_context(
                    viewport=viewport,
                    is_mobile=label == "phone",
                    has_touch=label == "phone",
                    device_scale_factor=1,
                )
                page, errors = self.new_page(context)
                page.goto(self.base + "/index.html")
                self.assertEqual(page.locator("li:has(a.pdf-link):has(a.lean-code-link)").count(), 20)
                links = page.locator("a.lean-code-link")
                self.assertEqual(links.count(), 20)
                for index in range(links.count()):
                    link = links.nth(index)
                    href = link.get_attribute("href")
                    with page.expect_navigation():
                        if index == 0:
                            link.focus()
                            page.keyboard.press("Enter")
                        else:
                            link.click()
                    self.assertTrue(page.url.endswith(href), page.url)
                    self.assertIn("Lean code", page.get_by_role("heading", level=1).text_content())
                    declarations = page.locator("a.lean-declaration-link")
                    self.assertGreater(declarations.count(), 0)
                    declaration_href = declarations.first.evaluate("element => element.href")
                    with page.expect_navigation():
                        declarations.first.click()
                    self.assertTrue(page.url.endswith(declaration_href), page.url)
                    self.assertGreater(page.locator(".code-line").count(), 0)
                    self.assertLessEqual(page.evaluate("document.documentElement.scrollWidth"), viewport["width"])
                    page.go_back()
                    page.wait_for_load_state("domcontentloaded")
                    page.go_back()
                    page.wait_for_load_state("domcontentloaded")
                self.assertEqual(errors, [])
                context.close()

    def test_pdf_items_open_direct_lean_anchors_and_labeled_fallbacks(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, 0)
        link = viewer.locator('.page[data-page-number="1"] .paper-pdf-link').first
        link.wait_for(state="attached", timeout=20000)
        with page.expect_popup() as popup_info:
            self.click_pdf_item(page, link)
        popup = popup_info.value
        popup.wait_for_load_state("domcontentloaded")
        self.assertTrue(popup.url.endswith("code/source/Foundation.lean.html#decl-0b8165cc1a4ba4a5f54a"), popup.url)
        popup.close()

        items = json.loads((REPO / "docs" / "code" / "paper-items.json").read_text(encoding="utf-8"))["items"]
        fallback = next(item for item in items if not item["declarations"])
        spec = importlib.util.spec_from_file_location("site_data", REPO / "tools" / "site_data.py")
        data = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(data)
        pdf_index = [paper[2] for paper in data.PAPERS].index(fallback["pdf"])
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, pdf_index)
        pdf_page = viewer.locator(f'.page[data-page-number="{fallback["page"]}"]')
        pdf_page.scroll_into_view_if_needed()
        link = pdf_page.locator(".paper-pdf-link").first
        link.wait_for(state="attached", timeout=20000)
        self.assertIn("No direct Lean declaration", link.get_attribute("title"))
        with page.expect_popup() as popup_info:
            self.click_pdf_item(page, link)
        popup = popup_info.value
        popup.wait_for_load_state("domcontentloaded")
        self.assertTrue(popup.url.endswith(fallback["fallback"]), popup.url)
        popup.close()
        self.assertEqual(errors, [])
        context.close()

    def test_pdf_item_links_follow_zoom_and_survive_delayed_index(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        def delayed_index(route):
            time.sleep(1.0)
            route.continue_()
        page.route("**/code/paper-items.json", delayed_index)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, 0)
        link = viewer.locator('.page[data-page-number="1"] .paper-pdf-link').first
        link.wait_for(state="attached", timeout=20000)
        before = link.bounding_box()
        page.evaluate(
            "() => { const app = document.getElementById('pdf-frame').contentWindow.PDFViewerApplication; "
            "app.pdfViewer.currentScale = 1.5; }"
        )
        page.wait_for_function(
            "oldWidth => { const doc = document.getElementById('pdf-frame').contentDocument; "
            "const link = doc.querySelector('.paper-pdf-link'); "
            "return link && link.getBoundingClientRect().width > oldWidth * 1.2; }",
            arg=before["width"], timeout=20000,
        )
        with page.expect_popup() as popup_info:
            self.click_pdf_item(page, link)
        popup = popup_info.value
        popup.wait_for_load_state("domcontentloaded")
        self.assertTrue(popup.url.endswith("code/source/Foundation.lean.html#decl-0b8165cc1a4ba4a5f54a"), popup.url)
        popup.close()
        self.assertEqual(errors, [])
        context.close()

    def test_pdf_item_targets_heading_and_follows_rotation(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, 8)
        pdf_page = viewer.locator('.page[data-page-number="11"]')
        pdf_page.scroll_into_view_if_needed()
        pdf_page.locator(".endOfContent").wait_for(state="attached", timeout=20000)
        link = pdf_page.locator('[data-paper-label="cor:examples"]').first
        link.wait_for(state="attached", timeout=20000)
        heading = pdf_page.locator(".textLayer span").filter(has_text="Corollary 3.5.").last

        def assert_geometry():
            actual = link.bounding_box()
            expected = heading.bounding_box()
            for key in ("x", "y", "width", "height"):
                self.assertAlmostEqual(actual[key], expected[key], delta=3.0, msg=key)

        assert_geometry()
        page.evaluate(
            "() => { const app = document.getElementById('pdf-frame').contentWindow.PDFViewerApplication; "
            "app.pdfViewer.pagesRotation = 90; }"
        )
        page.wait_for_timeout(500)
        assert_geometry()
        self.assertEqual(errors, [])
        context.close()

    def test_slow_double_click_selects_without_opening_pdf_item(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        popups = []
        page.on("popup", lambda popup: popups.append(popup))
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, 0)
        link = viewer.locator('.page[data-page-number="1"] .paper-pdf-link').first
        link.wait_for(state="attached", timeout=20000)
        link.scroll_into_view_if_needed()
        box = link.bounding_box()
        page.mouse.move(box["x"] + box["width"] / 2, box["y"] + box["height"] / 2)
        page.mouse.down()
        page.mouse.up()
        page.wait_for_timeout(350)
        page.mouse.down()
        page.mouse.up()
        page.wait_for_timeout(600)
        self.assertEqual(popups, [])
        self.assertEqual(errors, [])
        context.close()

    def test_pdf_item_heading_remains_highlightable(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        popups = []
        page.on("popup", lambda popup: popups.append(popup))
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, 0)
        viewer.locator('.page[data-page-number="1"] .paper-pdf-link').first.wait_for(
            state="attached", timeout=20000
        )
        self.create_highlight(page, viewer, "Definition 1.1")
        annotations = self.annotation_geometry(page)
        self.assertTrue(any(value["quadPoints"] for value in annotations), annotations)
        self.assertEqual(popups, [])
        self.assertEqual(errors, [])
        context.close()

    def test_every_numbered_pdf_item_gets_its_recorded_link(self):
        items = json.loads((REPO / "docs" / "code" / "paper-items.json").read_text(encoding="utf-8"))["items"]
        spec = importlib.util.spec_from_file_location("site_data", REPO / "tools" / "site_data.py")
        data = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(data)
        for pdf_index, paper in enumerate(data.PAPERS):
            records = [item for item in items if item["pdf"] == paper[2]]
            with self.subTest(pdf=paper[2], items=len(records)):
                context = self.browser.new_context(viewport={"width": 1280, "height": 900})
                page, errors = self.new_page(context)
                page.goto(self.base + "/index.html")
                viewer = self.open_pdf(page, pdf_index)
                pages = {}
                for item in records:
                    pages.setdefault(item["page"], []).append(item)
                for page_number, expected in pages.items():
                    pdf_page = viewer.locator(f'.page[data-page-number="{page_number}"]')
                    pdf_page.scroll_into_view_if_needed()
                    pdf_page.locator(".endOfContent").wait_for(state="attached", timeout=20000)
                    for item in expected:
                        link = pdf_page.locator(f'[data-paper-label="{item["label"]}"]').first
                        link.wait_for(state="attached", timeout=20000)
                        if item["declarations"]:
                            self.assertEqual(link.get_attribute("href"), "../../" + item["declarations"][0]["url"])
                        else:
                            self.assertEqual(link.get_attribute("href"), "../../" + item["fallback"])
                            self.assertIn("No direct Lean declaration", link.get_attribute("title"))
                self.assertEqual(errors, [])
                context.close()

    def test_every_result_link_opens_its_ordered_proof_page(self):
        for label, viewport in VIEWPORTS:
            with self.subTest(viewport=label):
                context = self.browser.new_context(
                    viewport=viewport,
                    is_mobile=label == "phone",
                    has_touch=label == "phone",
                    device_scale_factor=1,
                )
                page, errors = self.new_page(context)
                page.goto(self.base + "/index.html")
                links = page.locator("a.proof-chain-link")
                self.assertEqual(links.count(), 44)
                for index in range(links.count()):
                    link = links.nth(index)
                    href = link.get_attribute("href")
                    with page.expect_navigation():
                        if index == 0:
                            link.focus()
                            page.keyboard.press("Enter")
                        else:
                            link.click()
                    self.assertTrue(page.url.endswith(href), page.url)
                    self.assertTrue(page.get_by_role("heading", name="Proofs involved, in order").is_visible())
                    result_id = "result-" + href.rsplit("/", 1)[-1][:-5]
                    self.assertTrue(page.locator(f'a[href$="#{result_id}"]').first.is_visible())
                    self.assertTrue(page.locator("ol.proof-steps, p.proof-empty").count() >= 1)
                    self.assertLessEqual(
                        page.evaluate("document.documentElement.scrollWidth"),
                        viewport["width"],
                    )
                    page.go_back()
                    page.wait_for_load_state("domcontentloaded")
                self.assertEqual(errors, [])
                context.close()

    def test_highlights_persist_by_document_and_clear_independently(self):
        for label, viewport in VIEWPORTS:
            with self.subTest(viewport=label):
                context = self.browser.new_context(
                    viewport=viewport,
                    is_mobile=label == "phone",
                    has_touch=label == "phone",
                    device_scale_factor=1,
                )
                page, errors = self.new_page(context)
                page.goto(self.base + "/index.html")
                viewer = self.open_pdf(page, 0)
                self.create_highlight(page, viewer, "ABSTRACT")
                self.create_highlight(page, viewer, "KEYWORDS")
                self.assertEqual(viewer.locator(".highlightEditor").count(), 2)

                viewer.locator(".highlightEditor").first.focus()
                page.keyboard.press("Enter")
                delete = viewer.locator(".highlightEditor.selectedEditor button.deleteButton")
                delete.wait_for(state="visible")
                delete.focus()
                page.keyboard.press("Space")
                self.wait_for_saved(page)
                self.assertEqual(viewer.locator(".highlightEditor").count(), 1)
                geometry = self.annotation_geometry(page)
                self.assertEqual(len(geometry), 1)
                self.assertEqual(geometry[0]["annotationType"], 9)
                self.assertEqual(geometry[0]["pageIndex"], 0)
                self.assertEqual(len(geometry[0]["quadPoints"]), 8)
                self.assertTrue(all(isinstance(point, (int, float)) for point in geometry[0]["quadPoints"]))
                self.assertTrue(geometry[0]["outlines"])
                svg = self.highlight_svg(viewer)

                page.locator("#pdf-close").click()
                viewer = self.open_pdf(page, 0)
                self.wait_for_restored_highlight(page, viewer, errors)
                self.assertEqual(self.highlight_svg(viewer), svg)
                page.reload()
                viewer = self.open_pdf(page, 0)
                self.wait_for_restored_highlight(page, viewer, errors)
                self.assertEqual(self.highlight_svg(viewer), svg)
                page.locator("#pdf-close").click()

                second = self.open_pdf(page, 1)
                self.assertEqual(second.locator(".highlightEditor").count(), 0)
                self.create_highlight(page, second, "KEYWORDS")
                self.assertEqual(len(self.annotation_keys(page)), 2)
                page.locator("#pdf-clear").click()
                page.locator("#pdf-storage-status").filter(has_text="cleared").wait_for()
                second.locator('.page[data-page-number="1"] > .textLayer .endOfContent').wait_for(state="attached")
                self.assertEqual(second.locator(".highlightEditor").count(), 0)
                self.assertEqual(len(self.annotation_keys(page)), 1)
                page.locator("#pdf-close").click()

                viewer = self.open_pdf(page, 0)
                self.wait_for_restored_highlight(page, viewer, errors)
                self.assertEqual(self.highlight_svg(viewer), svg)
                page.locator("#pdf-clear").click()
                page.locator("#pdf-storage-status").filter(has_text="cleared").wait_for()
                viewer.locator('.page[data-page-number="1"] > .textLayer .endOfContent').wait_for(state="attached")
                self.assertEqual(viewer.locator(".highlightEditor").count(), 0)
                self.assertEqual(self.annotation_keys(page), [])
                self.assertEqual(errors, [])
                context.close()

    def test_internal_pdf_dialog_escape_precedes_parent_close(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, 0)
        viewer.locator("#viewFindButton").click()
        viewer.locator("#findInput").focus()
        page.keyboard.press("Escape")
        self.assertTrue(viewer.locator("#findbar").is_hidden())
        self.assertTrue(page.locator("#pdf-dialog").is_visible())
        page.keyboard.press("Escape")
        page.locator("#pdf-dialog").wait_for(state="hidden", timeout=15000)
        self.assertEqual(errors, [])
        context.close()

    def test_stale_tabs_cannot_overwrite_or_resurrect_annotations(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        first, _ = self.new_page(context)
        second, _ = self.new_page(context)
        first.goto(self.base + "/index.html")
        second.goto(self.base + "/index.html")
        first_viewer = self.open_pdf(first, 0)
        second_viewer = self.open_pdf(second, 0)
        self.create_highlight(first, first_viewer, "ABSTRACT")
        second_viewer.locator('.page[data-page-number="1"] > .textLayer span:not(:has(> span))').filter(has_text="KEYWORDS").first.dblclick(delay=100)
        second.locator("#pdf-storage-status").filter(has_text="Could not save").wait_for()
        self.assertEqual(len(self.annotation_geometry(first)), 1)
        self.assertIn("another tab", second.evaluate("document.getElementById('pdf-frame').contentWindow.zpdAnnotationState().saveError.message"))
        self.assertEqual(len(self.annotation_keys(first)), 1)

        second.locator("#pdf-clear").click()
        second.locator("#pdf-storage-status").filter(has_text="Could not clear").wait_for()
        self.assertEqual(len(self.annotation_keys(first)), 1)

        first.locator("#pdf-clear").click()
        first.locator("#pdf-storage-status").filter(has_text="cleared").wait_for()
        second.evaluate("document.getElementById('pdf-frame').contentWindow.zpdFlushAnnotations().catch(() => {})")
        self.assertEqual(self.annotation_keys(first), [])
        self.assertIn("another tab", second.evaluate("document.getElementById('pdf-frame').contentWindow.zpdAnnotationState().saveError.message"))
        context.close()

    def test_restore_read_failure_cannot_overwrite_saved_annotations(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        first, _ = self.new_page(context)
        first.goto(self.base + "/index.html")
        viewer = self.open_pdf(first, 0)
        self.create_highlight(first, viewer, "ABSTRACT")
        geometry = self.annotation_geometry(first)
        svg = self.highlight_svg(viewer)
        second, _ = self.new_page(context)
        second.add_init_script(
            "IDBObjectStore.prototype.get = function () { throw new Error('Read blocked'); };"
        )
        second.goto(self.base + "/index.html")
        second_viewer = self.open_pdf(second, 0)
        second.locator("#pdf-storage-status").filter(has_text="Could not restore").wait_for()
        second_viewer.locator('.page[data-page-number="1"] > .textLayer span:not(:has(> span))').filter(has_text="KEYWORDS").first.dblclick(delay=100)
        second.locator("#pdf-storage-status").filter(has_text="Could not save").wait_for()
        self.assertEqual(self.annotation_geometry(first), geometry)
        third, _ = self.new_page(context)
        third.goto(self.base + "/index.html")
        third_viewer = self.open_pdf(third, 0)
        self.wait_for_restored_highlight(third, third_viewer, [])
        self.assertEqual(self.highlight_svg(third_viewer), svg)
        context.close()

    def test_invalid_external_pdf_url_is_rejected(self):
        context = self.browser.new_context()
        page, _ = self.new_page(context)
        external = []
        page.on("request", lambda request: external.append(request.url) if request.url.startswith("https://example.com") else None)
        page.goto(self.base + "/pdfjs/web/viewer.html?file=https%3A%2F%2Fexample.com%2Finvalid.pdf")
        page.wait_for_timeout(500)
        self.assertEqual(page.evaluate("typeof window.zpdFlushAnnotations"), "undefined")
        self.assertEqual(external, [])
        for query in ("", "?file="):
            page.goto(self.base + "/pdfjs/web/viewer.html" + query)
            self.assertEqual(page.evaluate("typeof window.zpdFlushAnnotations"), "undefined")
        context.close()

    def test_inline_editor_escape_precedes_parent_close(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, 0)
        self.create_highlight(page, viewer, "ABSTRACT")
        viewer.locator(".highlightEditor").first.focus()
        page.keyboard.press("Escape")
        self.assertTrue(page.locator("#pdf-dialog").is_visible())
        page.keyboard.press("Escape")
        page.locator("#pdf-dialog").wait_for(state="hidden", timeout=15000)
        self.assertEqual(errors, [])
        context.close()

    def test_open_file_and_drop_paths_are_disabled(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        page, errors = self.new_page(context)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, 0)
        self.assertTrue(viewer.locator("#secondaryOpenFile").is_hidden())
        viewer.locator("#fileInput").set_input_files(
            str(REPO / "docs" / "pdf" / "zpd-connected-space-v2.pdf")
        )
        self.assertEqual(page.evaluate("document.getElementById('pdf-frame').contentWindow.PDFViewerApplication.pdfDocument.numPages"), 8)
        page.evaluate("document.getElementById('pdf-frame').contentDocument.dispatchEvent(new Event('drop', { bubbles: true }))")
        page.locator("#pdf-storage-status").filter(has_text="Open file is disabled").wait_for()

        def parent_file_drop():
            return page.evaluate(
                "() => { const transfer = new DataTransfer();"
                " transfer.items.add(new File(['%PDF-1.4'], 'local.pdf', {type: 'application/pdf'}));"
                " const event = new DragEvent('drop', {bubbles: true, cancelable: true, dataTransfer: transfer});"
                " document.dispatchEvent(event); return event.defaultPrevented; }"
            )

        self.assertTrue(parent_file_drop())
        page.locator("#pdf-close").click()
        page.locator("#pdf-dialog").wait_for(state="hidden")
        viewer = self.open_pdf(page, 0)
        self.assertTrue(parent_file_drop())

        page.locator("#pdf-frame").evaluate(
            "frame => new Promise(resolve => {"
            " frame.addEventListener('load', () => resolve(true), {once: true});"
            " frame.contentWindow.location.reload(); })"
        )
        viewer.locator('.page[data-page-number="1"] > .textLayer .endOfContent').wait_for(state="attached")
        self.assertTrue(parent_file_drop())
        self.assertTrue(page.url.endswith("/index.html"))
        self.assertIn("Open file is disabled", page.locator("#pdf-storage-status").text_content())
        self.assertEqual(page.evaluate("document.getElementById('pdf-frame').contentWindow.PDFViewerApplication.pdfDocument.numPages"), 8)
        self.assertEqual(errors, [])
        context.close()

    def test_annotations_work_on_plain_http_origins(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        origin = "http://insecure.test"

        def serve_local(route):
            response = route.fetch(url=route.request.url.replace(origin, self.base, 1))
            route.fulfill(response=response)

        context.route(origin + "/**", serve_local)
        page, errors = self.new_page(context)
        page.goto(origin + "/index.html")
        self.assertFalse(page.evaluate("window.isSecureContext"))
        viewer = self.open_pdf(page, 0)
        self.create_highlight(page, viewer, "ABSTRACT")
        self.assertEqual(viewer.locator(".highlightEditor").count(), 1)
        page.locator("#pdf-clear").click()
        page.locator("#pdf-storage-status").filter(has_text="cleared").wait_for()
        self.assertEqual(self.annotation_keys(page), [])
        self.assertEqual(errors, [])
        context.close()

    def test_storage_failure_requires_an_explicit_discard_close(self):
        context = self.browser.new_context(viewport={"width": 1280, "height": 900})
        context.add_init_script(
            "Object.defineProperty(window, 'indexedDB', { get() { throw new Error('IndexedDB blocked'); } });"
        )
        page, _errors = self.new_page(context)
        page.goto(self.base + "/index.html")
        viewer = self.open_pdf(page, 0)
        target = viewer.locator('.page[data-page-number="1"] > .textLayer span:not(:has(> span))').filter(has_text="ABSTRACT").first
        target.dblclick(delay=100)
        page.locator("#pdf-storage-status").filter(has_text="Could not").wait_for()
        page.locator("#pdf-close").click()
        self.assertTrue(page.locator("#pdf-dialog").is_visible())
        self.assertIn("Save failed", page.locator("#pdf-storage-status").text_content())
        page.locator("#pdf-close").click()
        page.locator("#pdf-dialog").wait_for(state="hidden")
        context.close()

    def test_static_fallbacks_work_without_javascript(self):
        context = self.browser.new_context(
            viewport={"width": 390, "height": 844},
            is_mobile=True,
            has_touch=True,
            java_script_enabled=False,
        )
        page, errors = self.new_page(context)
        page.goto(self.base + "/index.html")
        pdf_href = page.locator("a.pdf-link").first.get_attribute("href")
        response = page.request.get(self.base + "/" + pdf_href)
        self.assertEqual(response.status, 200)
        self.assertIn("application/pdf", response.headers.get("content-type", ""))
        with page.expect_navigation():
            page.locator("a.proof-chain-link").first.click()
        self.assertTrue(page.get_by_role("heading", name="Proofs involved, in order").is_visible())
        self.assertGreater(page.locator("ol.proof-steps > li").count(), 0)
        page.go_back()
        page.wait_for_load_state("domcontentloaded")
        with page.expect_navigation():
            page.locator("a.lean-code-link").first.click()
        self.assertIn("Lean code", page.get_by_role("heading", level=1).text_content())
        with page.expect_navigation():
            page.locator("a.lean-declaration-link").first.click()
        self.assertGreater(page.locator(".code-line").count(), 0)
        self.assertEqual(errors, [])
        context.close()
    def test_supporting_declaration_text_does_not_overlap_code(self):
        for label, viewport in VIEWPORTS:
            with self.subTest(viewport=label):
                context = self.browser.new_context(viewport=viewport)
                page, errors = self.new_page(context)
                page.goto(self.base + "/code/source/Foundation.lean.html")
                overlaps = page.evaluate(
                    "() => { const collides = (a, b) => !(a.right <= b.left || b.right <= a.left || "
                    "a.bottom <= b.top || b.bottom <= a.top); "
                    "const rects = element => { const range = document.createRange(); "
                    "range.selectNodeContents(element); return [...range.getClientRects()]; }; "
                    "const labels = [...document.querySelectorAll('.supporting-declaration,.paper-item-links,.declaration-note,.lean-reading')];"
                    " const others = [...document.querySelectorAll('.line-text,.declaration-note,.lean-reading,.line-number,.paper-item-links,.supporting-declaration')];"
                    " return labels.flatMap(label => rects(label).flatMap(rect => "
                    "others.filter(other => other !== label && rects(other).some(otherRect => collides(rect, otherRect)))"
                    ".map(other => ({line: label.closest('.code-line').id, label: rect.toJSON(),"
                    " otherClass: other.className})))); }"
                )
                outside = page.evaluate(
                    "() => { const bounds = document.querySelector('pre.source-code').getBoundingClientRect(); "
                    "const labels = [...document.querySelectorAll('.supporting-declaration,.paper-item-links,.declaration-note,.lean-reading')];"
                    "return labels.flatMap(element => { const range = document.createRange(); "
                    "range.selectNodeContents(element); return [...range.getClientRects()]"
                    ".filter(rect => rect.left < bounds.left - 1 || rect.right > bounds.right + 1)"
                    ".map(rect => ({line: element.closest('.code-line').id, className: element.className})); }); }"
                )
                self.assertEqual(overlaps, [])
                self.assertEqual(outside, [])
                self.assertEqual(errors, [])
                context.close()


if __name__ == "__main__":
    unittest.main()
