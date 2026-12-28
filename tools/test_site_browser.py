#!/usr/bin/env python3
"""Real-browser checks for the PDF and proof-chain site interactions."""
import functools
import threading
import unittest
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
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
        return page, errors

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
                    self.assertEqual(page.locator("#pdf-frame").get_attribute("src"), expected)
                    self.assertTrue(page.locator("#pdf-direct").get_attribute("href").endswith(expected))
                    response = page.request.get(self.base + "/" + expected)
                    self.assertEqual(response.status, 200)
                    self.assertIn("application/pdf", response.headers.get("content-type", ""))
                    self.assertLessEqual(
                        page.evaluate("document.documentElement.scrollWidth"),
                        viewport["width"],
                    )
                    page.keyboard.press("Escape")
                    self.assertFalse(dialog.is_visible())
                    self.assertTrue(link.evaluate("element => document.activeElement === element"))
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
        self.assertEqual(errors, [])
        context.close()


if __name__ == "__main__":
    unittest.main()
