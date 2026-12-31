#!/usr/bin/env python3
"""Build the LaTeX program report for the zero-product-determined program.

Reads the same site data as the public page (tools/site_data.py and the paper
files) and writes report/zero-product-determined-report.tex.  Run with
--update to bump the version when the content changed, compile the PDF and,
with --publish, upload a new version on alphaXiv.  Run through update_report.sh.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
REPO = TOOLS.parent
sys.path.insert(0, str(TOOLS))

import report_tex as T  # noqa: E402
import report_publish as P  # noqa: E402
import site_data as D  # noqa: E402

KEY = "zero-product-determined"
REPORT_TITLE = "Zero Product Determined Algebras: program report"
REPORT_SLUG = "zero-product-determined-programme-report"
AUTHORS = ["Abderrahim Adrabi"]
SOURCE_URL = "https://github.com/abderrahim-lectures/zero-product-determined"
AFFILIATION = ("Faculty of Sciences, Mohammed V University in Rabat, Morocco; "
               "Faculty of Educational Sciences, Mohammed V University in Rabat, Morocco")
REFS = {r["key"] for r in D.REFERENCES}


def _r(text: str) -> str:
    return T.render_mixed(T.strip_internal(text), REFS)


def _paper_slug(pdf: str) -> str:
    return re.sub(r"-v\d+\.pdf$", "", pdf)


def _proof_stats() -> dict:
    nodes = json.loads((REPO / "tools" / "proof-data.json").read_text(encoding="utf-8"))["nodes"]
    return {
        "nodes": len(nodes),
        "kinds": Counter(n.get("kind") for n in nodes),
        "statuses": Counter(n.get("status") for n in nodes),
        "lean": sum(1 for n in nodes if n.get("lean")),
        "lean_files": len(list((REPO / "lean" / "Research").glob("**/*.lean"))),
    }


def _abstract(papers: list, proof: dict) -> str:
    formal = Counter(s for s, _ in D.FORMALIZATION.values())
    st = proof["statuses"]
    statuses = ", ".join(f"{k} {st[k]}" for k in
                         ("proved", "cited", "open", "refuted") if st.get(k))
    return (
        f"This report records the state of the algebraic program on zero product determined "
        f"algebras and its progress. The program consists of {len(papers)} papers. "
        f"This version lists {len(D.SIMPLE_PROVED)} proved entries, {len(D.SIMPLE_REFUTED)} refuted "
        f"or corrected entries and {len(D.SIMPLE_OPEN)} still open entries in simple terms, "
        f"{len(D.CONJECTURES)} conjectures of other authors with their state, the trial log, "
        f"the Lean formalization status ({formal['complete']} complete, {formal['partial']} partial), "
        f"and {len(D.REFERENCES)} references. "
        f"The proof graph has {proof['nodes']} nodes: {statuses}. "
        f"The program website {D.SITE_URL} holds the live version of this content."
    )


def _problem() -> str:
    rows = [[_r(a), _r(b)] for a, b in D.DEFS]
    defs = T.longtable(["Symbol", "Meaning"], rows,
                       r">{\raggedright\arraybackslash}p{4.0cm} "
                       r">{\raggedright\arraybackslash}p{11.0cm}")
    return "\n".join([
        r"\section{The problem and notation}",
        r"\noindent " + T.escape_text(D.SUBTITLE),
        "",
        _r(D.IDEA),
        "",
        r"\subsection*{Notation}",
        r"{\small",
        defs,
        r"}",
        "",
        r"\subsection*{The formal core}",
        _r(D.FORMAL),
        "",
        r"\subsection*{Methods}",
        _r(D.METHODS),
    ])


def _papers() -> str:
    rows = []
    formal_complete = 0
    for title, axurl, pdf in D.PAPERS:
        slug = _paper_slug(pdf)
        state, status = D.FORMALIZATION.get(slug, ("partial", "not recorded"))
        if state == "complete":
            formal_complete += 1
        links = []
        if axurl:
            links.append("\\href{" + axurl + "}{alphaXiv}")
        links.append("\\href{" + D.SITE_URL + "pdf/" + pdf + "}{PDF}")
        rows.append("\\textbf{" + _r(title) + "}. Abderrahim Adrabi. "
                    + ", ".join(links) + ". \\emph{Lean formalization:} " + T.escape_text(status) + ".")
    return "\n".join([
        r"\section{Papers}",
        r"\noindent The program papers with their alphaXiv and PDF links and their Lean "
        r"formalization status.",
        "",
        f"{formal_complete} of {len(D.PAPERS)} papers are fully formalized in Lean. "
        f"The status after each paper lists the formalized theorem, proposition and corollary "
        f"(T/P/C) items.",
        "",
        T.items(rows, "enumerate"),
    ])


def _timeline() -> str:
    rows = []
    for date, title, text in D.TIMELINE:
        rows.append("\\textbf{" + T.escape_text(date) + " --- " + _r(title) + ".} " + _r(text))
    return "\n".join([
        r"\section{Timeline}",
        r"\noindent The algebraic zpd literature and the start of the program.",
        "",
        T.items(rows, "enumerate"),
    ])


def _results() -> str:
    return "\n".join([
        r"\section{Results in simple terms}",
        r"\noindent Program results in one bullet per paper.",
        "",
        r"\subsection*{Proved (" + str(len(D.SIMPLE_PROVED)) + ")}",
        T.items([_r(t) for t in D.SIMPLE_PROVED]),
        "",
        r"\subsection*{Refuted or corrected (" + str(len(D.SIMPLE_REFUTED)) + ")}",
        T.items([_r(t) for t in D.SIMPLE_REFUTED]),
        "",
        r"\subsection*{Still open (" + str(len(D.SIMPLE_OPEN)) + ")}",
        T.items([_r(t) for t in D.SIMPLE_OPEN]),
    ])


def _conjectures() -> str:
    rows = []
    for stmt, who, state, ours in D.CONJECTURES:
        rows.append(_r(stmt) + " \\emph{State:} " + _r(state) + " (" + _r(who) + "). "
                    + "\\emph{The program:} " + _r(ours))
    return "\n".join([
        r"\section{Conjectures of other authors and their state}",
        r"\noindent Problems stated in the algebraic literature, one bullet each: the statement, "
        r"its source, its present state, and the place of the question in this program.",
        "",
        T.items(rows),
    ])


def _progress(proof: dict) -> str:
    st = proof["statuses"]
    statuses = ", ".join(f"{k} {st[k]}" for k in
                         ("proved", "cited", "open", "refuted") if st.get(k))
    return "\n".join([
        r"\section{Progress}",
        r"\noindent A short log of each OMM trial and its result, and the proof graph of the "
        r"program.",
        "",
        f"The proof graph has {proof['nodes']} nodes, and {proof['lean']} of them name a Lean "
        f"declaration. The node status is: {statuses}.",
        "",
        r"\subsection*{Trial log}",
        T.items([_r(t) for t in D.TRIAL_LOG]),
    ])


def _lean(proof: dict) -> str:
    rows = []
    for i, (title, _, pdf) in enumerate(D.PAPERS, 1):
        slug = _paper_slug(pdf)
        state, status = D.FORMALIZATION.get(slug, ("partial", "not recorded"))
        rows.append(["Paper " + str(i), T.escape_text(state), T.escape_text(status)])
    table = T.longtable(["Paper", "State", "Formalized items"], rows,
                        r">{\raggedright\arraybackslash}p{1.5cm} "
                        r">{\raggedright\arraybackslash}p{2.6cm} "
                        r">{\raggedright\arraybackslash}p{10.7cm}")
    return "\n".join([
        r"\section{Lean checks}",
        r"\noindent The algebraic foundation is formalized over Mathlib, and the program "
        r"papers publish exact Lean certificates that run with the Lean toolchain alone.",
        "",
        f"The repository has {proof['lean_files']} Lean source files under lean/Research/, and "
        f"{proof['lean']} statements of the proof graph name a Lean declaration. "
        f"The folders under checks/ hold exact certificates and standalone checkers; each "
        f"folder lists one reproduction command.",
        "",
        r"\subsection*{Formalization status}",
        r"{\small",
        table,
        r"}",
    ])


def _references() -> str:
    entries = []
    for ref in D.REFERENCES:
        text = _r(ref["cite"])
        if ref.get("url"):
            text += " \\url{" + ref["url"] + "}"
        if ref.get("simple"):
            text += "\\\\ \\emph{" + _r(ref["simple"]) + "}"
        entries.append((ref["key"], text))
    return "\n".join([
        r"\section{References}",
        T.bibliography(entries),
    ])


def _cite() -> str:
    return "\n".join([
        r"\section{Cite this work}",
        r"\noindent Please cite the program page; each paper carries its own bib entry in its "
        r"LaTeX source.",
        "",
        r"\begin{lstlisting}",
        D.BIBTEX.strip(),
        r"\end{lstlisting}",
        "",
        r"\noindent This report is version \reportversion, compiled \reportdate. "
        r"It mirrors the program page at \url{" + D.SITE_URL + r"}.",
    ])


def build_document() -> dict:
    proof = _proof_stats()
    body = "\n\n".join([
        _problem(), _papers(), _timeline(), _results(), _conjectures(),
        _progress(proof), _lean(proof), _references(), _cite(),
    ])
    abstract = _abstract(D.PAPERS, proof)
    T.assert_us_english(abstract)
    T.assert_us_english(body)
    return {
        "title": REPORT_TITLE,
        "slug": REPORT_SLUG,
        "authors": AUTHORS,
        "author_tex": "Abderrahim Adrabi",
        "affil_tex": T.escape_text(AFFILIATION),
        "abstract_tex": T.escape_text(abstract),
        "abstract_plain": abstract,
        "body_tex": body,
        "website": D.SITE_URL,
        "source": SOURCE_URL,
        "pdf_title": REPORT_TITLE,
        "pdf_author": "Abderrahim Adrabi",
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--update", action="store_true", help="write the report when changed and build it")
    ap.add_argument("--publish", action="store_true", help="publish a new alphaXiv version when needed")
    ap.add_argument("--force", action="store_true", help="write a new version even without a change")
    args = ap.parse_args()
    doc = build_document()
    if args.update:
        out = P.update(REPO, KEY, doc, publish=args.publish, force=args.force)
    else:
        out = {"programme": KEY, "content_sha256": P.content_hash(doc)}
    print(json.dumps(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
