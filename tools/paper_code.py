"""Classify programme results by paper."""
import re

from lean_metadata import PAPER_ADDITIONS, PROGRAM_RESULTS
from site_data import FORMALIZATION, PAPERS
from site_render import proof_chain, render_mixed


def prepare_paper_code_data(mapping_entries, proof_nodes, cache):
    paper_code_data = {}
    classified_results = set()
    for title, axurl, pdf in PAPERS:
        slug = re.sub(r"-v\d+\.pdf$", "", pdf)
        state, status = FORMALIZATION.get(slug, ("partial", "not recorded"))
        results = []
        for group, result_slug in [("proved", slug)] + PAPER_ADDITIONS.get(slug, []):
            entry, item_text = mapping_entries[group, result_slug]
            match = re.match(r"^\*\*(.+?)\*\*:?\s*(.*)$", item_text, re.S)
            lead = match.group(1) if match else "Program result"
            results.append({
                "group": group,
                "slug": result_slug,
                "lead_html": render_mixed(lead, cache),
                "chain": proof_chain(entry["roots"], proof_nodes),
            })
            classified_results.add((group, result_slug))
        paper_code_data[slug] = {
            "title_html": render_mixed(title, cache),
            "pdf": pdf,
            "alpha_url": axurl,
            "state": state,
            "status": status,
            "results": results,
        }
    if classified_results | PROGRAM_RESULTS != set(mapping_entries):
        raise SystemExit("make_site: paper/result classification is incomplete")
    return paper_code_data
