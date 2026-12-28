#!/usr/bin/env python3
"""Check checked-in Lean pages against source files without rebuilding them."""
import sys
from html.parser import HTMLParser
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lean_metadata import EXPECTED_MODULE_COUNT


class SourceTextParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.lines = []
        self.current = None

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if tag == "span" and "line-text" in values.get("class", "").split():
            self.current = []

    def handle_endtag(self, tag):
        if tag == "span" and self.current is not None:
            self.lines.append("".join(self.current))
            self.current = None

    def handle_data(self, data):
        if self.current is not None:
            self.current.append(data)


def main():
    repo = Path(__file__).resolve().parent.parent
    pages = sorted((repo / "docs" / "code" / "source").glob("**/*.html"))
    if len(pages) != EXPECTED_MODULE_COUNT:
        raise SystemExit(f"source-pages: expected {EXPECTED_MODULE_COUNT}, found {len(pages)}")
    for page in pages:
        relative = page.relative_to(repo / "docs" / "code" / "source").as_posix()[:-len(".html")]
        source = repo / "lean" / "Research" / "Zpd" / relative
        if not source.is_file():
            raise SystemExit(f"source-pages: stale page has no Lean source: {relative}")
        parser = SourceTextParser()
        parser.feed(page.read_text(encoding="utf-8"))
        if parser.lines != source.read_text(encoding="utf-8").splitlines():
            raise SystemExit(f"source-pages: checked-in page is stale: {relative}; run make_site.py")
    print(f"source-pages: {len(pages)} checked-in pages match their Lean sources")


if __name__ == "__main__":
    main()
