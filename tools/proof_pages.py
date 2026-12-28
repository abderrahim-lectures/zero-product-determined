"""Render ordered proof-chain pages."""
import re

from lean_html import breadcrumb_html, page_head, schema_breadcrumbs
from site_assets import CSS, THEME_JS
from site_data import SITE_URL
from site_render import esc, plain_text, proof_chain, render_mixed, render_proof_text


def proof_metadata(group, slug, lead):
    short = plain_text(re.split(r"\s+\(\*", lead, maxsplit=1)[0]).rstrip(".")
    suffix = {"proved": "proof chain", "refuted": "correction record", "open": "open question"}[group]
    title = f"{short} — Lean {suffix} | ZPD"
    description = {
        "proved": f"Ordered proof chain for {short}, with dependencies, Lean declarations and source links.",
        "refuted": f"Proof and correction record for {short}, with dependencies, Lean declarations and source links.",
        "open": f"Open-question record for {short}: current statement, missing steps and related Lean sources.",
    }[group]
    canonical = SITE_URL + f"proofs/{group}-{slug}.html"
    crumbs = [("Home", SITE_URL), ("Results", SITE_URL + "#results"), (short, canonical)]
    schemas = [
        {"@type": "WebPage", "@id": canonical, "url": canonical, "name": title,
         "description": description, "isPartOf": {"@id": SITE_URL + "#website"},
         "breadcrumb": {"@id": canonical + "#breadcrumb"}},
        schema_breadcrumbs(crumbs),
    ]
    return title, description, canonical, crumbs, schemas


def proof_page_html(group, item_text, entry, nodes, cache, code_site=None):
    slug, roots = entry["slug"], entry["roots"]
    question_id = entry.get("question")
    scope = entry.get("scope", "")
    if not re.fullmatch(r"[a-z0-9][a-z0-9-]*", slug):
        raise SystemExit("make_site: invalid result slug " + slug)
    if entry.get("gap"):
        raise SystemExit(f"make_site: {group}/{slug} has an unresolved proof data gap")
    if group != "open" and not roots:
        raise SystemExit(f"make_site: {group}/{slug} has no proof roots")
    match = re.match(r"^\*\*(.+?)\*\*:?\s*(.*)$", item_text, re.S)
    lead = match.group(1) if match else "Program result"
    body = match.group(2) if match else item_text
    chain = proof_chain(roots, nodes)
    question_html = ""
    if question_id:
        question = nodes.get(question_id)
        if question is None or question.get("kind") != "conjecture":
            raise SystemExit(f"make_site: {group}/{slug} has invalid question {question_id}")
        question_label = "Open question" if question.get("status") == "open" else "Original question"
        question_html = (f'<p class="proof-question"><strong>{question_label}.</strong> '
                         f'{render_proof_text(question["statement"], cache)}</p>')
        if question.get("task"):
            question_html += (f'<p class="proof-task"><strong>Missing step.</strong> '
                              f'{render_proof_text(question["task"], cache)}</p>')
    steps = []
    for node in chain:
        status = node.get("status", "open")
        badge = "proved" if status == "proved" else "refuted" if status == "refuted" else "open"
        lean = ""
        if node.get("lean"):
            lean_html = code_site.lean_html(node["lean"], "../code/source/") if code_site else esc(node["lean"])
            lean = f'<div class="proof-lean"><code>{lean_html}</code></div>'
        source = (f'<div class="proof-source"><code>{esc(node["source"])}</code></div>'
                  if node.get("source") else "")
        task = (f'<p class="proof-task"><strong>Missing step.</strong> '
                f'{render_proof_text(node["task"], cache)}</p>' if node.get("task") else "")
        steps.append(
            f'<li id="step-{esc(node["id"])}"><div class="proof-step-head">'
            f'<span class="proof-kind">{esc(node.get("kind", "result"))}</span> '
            f'<strong>{render_proof_text(node.get("name", node["id"]), cache)}</strong> '
            f'<span class="badge {badge}">{esc(status)}</span></div>'
            f'<p>{render_proof_text(node.get("statement", ""), cache)}</p>{lean}{source}{task}</li>'
        )
    if not steps and group != "open":
        raise SystemExit(f"make_site: {group}/{slug} has no completed proof steps")
    chain_html = ('<ol class="proof-steps">' + "".join(steps) + "</ol>") if steps else (
        '<p class="proof-empty">No completed proof chain is recorded for this open question.</p>')
    scope_html = (f'<p class="proof-scope"><strong>Scope.</strong> '
                  f'{render_mixed(scope, cache)}</p>') if scope else ""
    seo_title, description, canonical, crumbs, schemas = proof_metadata(group, slug, lead)
    head = page_head(seo_title, description, canonical, schemas, CSS)
    head = head.replace("<style>", '<link rel="stylesheet" href="../assets/katex/katex.min.css"><style>', 1)
    page = head + f"""<body><nav><div class="wrap"><a class="brand" href="../index.html#top"><span class="prompt">❯</span> zpd <span class="brand-dim">/ proof chain</span></a>
<div class="navlinks"><a href="../index.html#result-{group}-{slug}">Back to result</a><button class="theme-toggle" id="theme-toggle" type="button" aria-label="Switch to light theme">light</button></div></div></nav>
<main class="proof-page" id="top"><section><div class="wrap">{breadcrumb_html(crumbs)}
<span class="eyebrow">{esc(group)} · program dependency order</span>
<h1>{render_mixed(lead, cache)}</h1>
<div class="prose proof-result"><p><strong>{render_mixed(lead, cache)}</strong> {render_mixed(body, cache)}</p></div>
{question_html}
{scope_html}
<h2>Proofs involved, in order</h2>
<p class="sec-sub">Dependencies come before the results that use them. Shared steps appear once. This is the recorded program order.</p>
{chain_html}
<p><a class="btn" href="../index.html#result-{group}-{slug}">Back to the result</a></p>
</div></section></main><script>{THEME_JS}</script></body></html>"""
    return page.replace('href="#ref-', 'href="../index.html#ref-')
