#!/usr/bin/env python3
"""Build or verify the numbered paper-item and physical-PDF-page index."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from paper_docs import PaperDocumentation, heading_pattern
from site_data import PAPERS

KIND = {"theorem": "Theorem", "lemma": "Lemma", "proposition": "Proposition",
        "corollary": "Corollary", "definition": "Definition", "example": "Example", "remark": "Remark"}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def aux_file(root, slug, stem):
    candidates = [root / slug / "build" / f"{stem}.aux", root / slug / f"{stem}.aux"]
    for candidate in candidates:
        if candidate.is_file():
            return candidate
    raise SystemExit(f"paper-items: missing LaTeX auxiliary file for {slug} under {root}")


def paper_record(repo, aux_root, _title, _alpha, pdf_name):
    slug = re.sub(r"-v\d+\.pdf$", "", pdf_name)
    stem = pdf_name[:-4]
    tex_path = repo / "paper" / slug / f"{slug}.tex"
    pdf_path = repo / "pdf" / pdf_name
    tex = tex_path.read_text(encoding="utf-8")
    kinds = {}
    for match in re.finditer(
            r"\\begin\{(theorem|lemma|proposition|corollary|definition|example|remark)\}"
            r"[^\n]*?\\label\{([^}]+)\}", tex):
        kinds[match.group(2)] = KIND[match.group(1)]
    aux = aux_file(aux_root, slug, stem).read_text(encoding="utf-8")
    labels = {}
    for match in re.finditer(r"\\newlabel\{([^}]+)\}\{\{([^{}]+)\}\{(\d+)\}", aux):
        label, number, page = match.groups()
        if label in kinds:
            labels[label] = {"label": label, "kind": kinds[label],
                             "number": number, "page": int(page)}
    result = subprocess.run(["pdftotext", "-layout", str(pdf_path), "-"],
                            check=True, capture_output=True, text=True)
    pages = result.stdout.split("\f")
    hits_by_label = {}
    offsets = []
    for label, item in labels.items():
        hits = [number for number, text in enumerate(pages, 1) if heading_pattern(item).search(text)]
        hits_by_label[label] = hits
        if len(hits) == 1:
            offsets.append(hits[0] - item["page"])
    if not offsets:
        raise SystemExit(f"paper-items: no unique PDF item headings in {slug}")
    offset, count = Counter(offsets).most_common(1)[0]
    if count < max(1, len(offsets) // 2):
        raise SystemExit(f"paper-items: no consistent PDF page offset in {slug}")
    items = []
    for label, item in labels.items():
        expected = item["page"] + offset
        hits = hits_by_label[label]
        if len(hits) == 1:
            item["page"] = hits[0]
        elif expected in hits:
            item["page"] = expected
        else:
            raise SystemExit(f"paper-items: {slug}:{label} is on pages {hits}, expected {expected}")
        items.append(item)
    return {"slug": slug, "pdf": pdf_name, "pdf_sha256": sha256(pdf_path),
            "tex_sha256": sha256(tex_path),
            "items": sorted(items, key=lambda item: (item["page"], item["number"], item["label"]))}


def build_index(repo, aux_root):
    records = [paper_record(repo, aux_root, *paper) for paper in PAPERS]
    target = repo / "tools" / "paper-items.json"
    target.write_text(json.dumps({"papers": records}, ensure_ascii=False, indent=2) + "\n",
                      encoding="utf-8")
    return sum(len(paper["items"]) for paper in records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--aux-root", type=Path,
                        help="directory holding <slug>/build/<paper>.aux or <slug>/<paper>.aux")
    args = parser.parse_args()
    repo = Path(__file__).resolve().parent.parent
    if args.aux_root:
        count = build_index(repo, args.aux_root)
        print(f"Wrote {count} numbered paper items")
    documentation = PaperDocumentation(repo)
    count = documentation.verify_pdf_pages()
    print(f"Verified {count} paper items against their source labels and physical PDF pages")


if __name__ == "__main__":
    main()
