#!/usr/bin/env python3
"""Build the public ZPD site. Run with python3 -I tools/make_site.py."""
import html
import json
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from home_page import home_page_html
from lean_code import (LeanCodeSite, PAPER_ADDITIONS, PROGRAM_RESULTS,
                       breadcrumb_html, page_head, schema_breadcrumbs)
from paper_code import prepare_paper_code_data
from proof_pages import proof_metadata, proof_page_html
from publish import publish_site
from site_assets import CSS, PDF_JS, THEME_JS
from site_data import *  # re-export the existing content API
from site_render import (check_katex_output, cite_tokens, collect_math, esc,
                         load_proof_nodes, md_text, plain_text, proof_chain,
                         render_all, render_mixed, render_proof_text, result_list, table)


def main():
    proof_nodes = load_proof_nodes(REPO / "tools" / "proof-data.json")
    proof_mappings = json.loads((REPO / "tools" / "result-proofs.json").read_text(encoding="utf-8"))
    texts = [IDEA] + SIMPLE_PROVED + SIMPLE_REFUTED + SIMPLE_OPEN + TRIAL_LOG + [p[0] for p in PAPERS]
    texts += [n.get("name", "") + " " + n.get("statement", "") + " " + n.get("task", "")
              for n in proof_nodes.values()]
    texts += [t[1] + " " + t[2] for t in TIMELINE]
    texts += [c[0] + " " + c[3] for c in CONJECTURES]
    texts += [d[0] + " " + d[1] for d in DEFS]
    texts += [r["cite"] for r in REFERENCES]
    formulas = collect_math(texts)
    rendered = render_all(formulas)
    cache = {(tex, disp): h for (tex, disp), h in zip(formulas, rendered)}

    mapping_entries = {}
    for group, items in (("proved", SIMPLE_PROVED), ("refuted", SIMPLE_REFUTED), ("open", SIMPLE_OPEN)):
        for item_text, entry in zip(items, proof_mappings[group]):
            mapping_entries[group, entry["slug"]] = (entry, item_text)
    paper_code_data = prepare_paper_code_data(mapping_entries, proof_nodes, cache)
    code_site = LeanCodeSite(REPO, proof_nodes, CSS, THEME_JS)
    code_site.build(paper_code_data)
    proof_pages = []
    for group, items in (("proved", SIMPLE_PROVED), ("refuted", SIMPLE_REFUTED), ("open", SIMPLE_OPEN)):
        for item_text, entry in zip(items, proof_mappings[group]):
            filename = f"{group}-{entry['slug']}.html"
            proof_page = proof_page_html(group, item_text, entry, proof_nodes, cache, code_site)
            proof_pages.append((filename, proof_page))
    page = home_page_html(cache, proof_mappings)
    publish_site(page, code_site, proof_pages)


if __name__ == "__main__":
    main()
