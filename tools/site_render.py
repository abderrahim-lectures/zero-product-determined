"""Text, mathematics, citations and proof-data rendering."""
import html
import json
import re
import subprocess
from pathlib import Path

from site_data import CITE_RE, KATEX_JS, MATH_RE, REF_BY_KEY


def esc(s):
    return html.escape(s, quote=True)


def cite_tokens(text, cache=None):
    def repl(m):
        keys = m.group(1).split(",")
        parts = []
        for k in keys:
            r = REF_BY_KEY.get(k)
            if not r:
                parts.append(f"[{esc(k)}]")
                continue
            title = esc(plain_text(re.sub(r"<[^>]+>", "", r["cite"])))
            label = render_mixed(r["label"], cache) if cache is not None else esc(r["label"])
            if r.get("url"):
                parts.append(f'<a class="cite" href="{esc(r["url"])}" target="_blank" rel="noopener" title="{title}">[{label}]</a>')
            else:
                parts.append(f'<span class="cite" title="{title}">[{label}]</span>')
        return " ".join(parts)
    return CITE_RE.sub(repl, text)


def collect_math(texts):
    out = []
    for t in texts:
        for m in MATH_RE.finditer(t):
            out.append([m.group(1) if m.group(1) is not None else m.group(2), m.group(1) is not None])
    return out


def render_all(formulas):
    if not formulas:
        return []
    node_src = r"""
const katex = require(process.argv[1]);
let data = '';
process.stdin.on('data', c => data += c);
process.stdin.on('end', () => {
  const items = JSON.parse(data);
  const out = items.map(([tex, display]) => {
    try { return katex.renderToString(tex, {displayMode: display, throwOnError: false, strict: 'ignore', trust: false}); }
    catch (e) { return '<code>' + String(tex).replace(/[&<>]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;'}[c])) + '</code>'; }
  });
  process.stdout.write(JSON.stringify(out));
});
"""
    p = subprocess.run(["node", "-e", node_src, str(KATEX_JS)], input=json.dumps(formulas), capture_output=True, text=True)
    if p.returncode != 0:
        raise SystemExit("node katex failed: " + p.stderr[:500])
    return json.loads(p.stdout)


def render_mixed(text, cache):
    math_parts = []

    def mask_math(match):
        token = f"\x00{len(math_parts)}\x00"
        math_parts.append((token, match.group(0)))
        return token

    masked = MATH_RE.sub(mask_math, text)
    masked = re.sub(r"(?<!\*)\*([^*\n]+)\*(?!\*)", r"\1", masked)
    for token, formula in math_parts:
        masked = masked.replace(token, formula, 1)
    text = masked
    out, last = [], 0
    for m in MATH_RE.finditer(text):
        out.append(cite_tokens(md_text(text[last:m.start()]), cache))
        tex = m.group(1) if m.group(1) is not None else m.group(2)
        disp = m.group(1) is not None
        h = cache.get((tex, disp), esc(tex))
        out.append(('<div class="math-display">' + h + "</div>") if disp else h)
        last = m.end()
    out.append(cite_tokens(md_text(text[last:]), cache))
    return "".join(out).strip()


def md_text(seg, allow_emphasis=True):
    seg = esc(seg)
    seg = seg.replace("&lt;em&gt;", "<em>").replace("&lt;/em&gt;", "</em>")
    seg = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", seg)
    if allow_emphasis:
        seg = re.sub(r"(?<!\*)\*([^*\n]+)\*(?!\*)", r"<em>\1</em>", seg)
    seg = re.sub(r"`([^`]+)`", r"<code>\1</code>", seg)
    return seg


def table(headers, rows, cls="tbl"):
    th = "".join(f"<th>{h}</th>" for h in headers)
    trs = "".join("<tr>" + "".join(f"<td>{c}</td>" for c in r) + "</tr>" for r in rows)
    return f'<div class="table-wrap"><table class="{cls}"><thead><tr>{th}</tr></thead><tbody>{trs}</tbody></table></div>'


def load_proof_nodes(path):
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    nodes = {}
    for node in data["nodes"]:
        node_id = node["id"]
        if node_id in nodes:
            raise SystemExit("make_site: duplicate proof node " + node_id)
        nodes[node_id] = node
    for node in nodes.values():
        for dependency in node.get("depends_on", []) or []:
            if dependency not in nodes:
                raise SystemExit(f"make_site: {node['id']} depends on missing {dependency}")
    return nodes


def proof_chain(roots, nodes):
    """Return the dependency closure in deterministic dependencies-first order."""
    seen, active, ordered = set(), set(), []

    def visit(node_id):
        if node_id in seen:
            return
        if node_id in active:
            raise SystemExit("make_site: dependency cycle at " + node_id)
        node = nodes.get(node_id)
        if node is None:
            raise SystemExit("make_site: unknown proof node " + node_id)
        if node.get("kind") == "reference":
            return
        active.add(node_id)
        for dependency in node.get("depends_on", []) or []:
            visit(dependency)
        active.discard(node_id)
        seen.add(node_id)
        ordered.append(node)

    for root in roots:
        visit(root)
    return ordered


def check_katex_output(page, label):
    control = [c for c in page if ord(c) < 32 and c not in "\n\r"]
    if control:
        raise SystemExit(f"make_site: {len(control)} control character(s) in {label}")
    bad = page.count("katex-error") + page.count('<mspace linebreak="newline"></mspace>')
    if bad:
        raise SystemExit(f"make_site: {bad} KaTeX error(s) in {label}")


def plain_text(text, allow_emphasis=True):
    """Turn a result lead into readable text for titles and accessibility labels."""
    text = re.sub(r"\*\*(.+?)\*\*", r"\1", text)
    if allow_emphasis:
        text = re.sub(r"(?<!\*)\*([^*\n]+)\*(?!\*)", r"\1", text)
    text = re.sub(r"`([^`]+)`", r"\1", text)
    text = re.sub(r"\[\[([^\]]+)\]\]", r"[\1]", text)
    text = re.sub(r"\\(?:operatorname|mathrm|text|mathcal)\s*\{([^{}]*)\}", r"\1", text)
    for letter, symbol in (("F", "𝔽"), ("R", "ℝ"), ("C", "ℂ"), ("Q", "ℚ"), ("Z", "ℤ")):
        text = re.sub(r"(?:\\mathbb|\bmathbb)\s*\{?" + letter + r"\}?", symbol, text)
    replacements = {
        r"\dim": "dim", r"\ker": "ker", r"\oplus": "⊕", r"\otimes": "⊗",
        r"\times": "×", r"\ge": "≥", r"\le": "≤", r"\to": "→",
        r"\Rightarrow": "⇒", r"\lambda": "λ", r"\varphi": "φ", r"\alpha": "α",
        r"\beta": "β", r"\tau": "τ", r"\pi": "π", r"\infty": "∞",
    }
    for source, replacement in replacements.items():
        text = text.replace(source, replacement)
    subscript = str.maketrans("0123456789+-=()n", "₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₙ")
    superscript = str.maketrans("0123456789+-=()n", "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿ")

    def convert_script(match):
        table = subscript if match.group(1) == "_" else superscript
        return match.group(2).translate(table)

    text = re.sub(r"([_^])\{?([A-Za-z0-9,+\-=]+)\}?", convert_script, text)
    text = re.sub(r"\\([A-Za-z]+)", r"\1", text)
    text = text.replace("{", "").replace("}", "").replace("\\", "")
    text = text.replace("_", "").replace("^", "")
    return re.sub(r"\s+", " ", text.replace("$", "")).strip()


def render_proof_text(text, cache):
    plain = plain_text(text, allow_emphasis=False)
    return cite_tokens(md_text(plain, allow_emphasis=False), cache)


def result_list(items, cls, cache, mappings):
    if len(items) != len(mappings):
        raise SystemExit(f"make_site: {cls} has {len(items)} results but {len(mappings)} mappings")
    slugs = [entry["slug"] for entry in mappings]
    if len(set(slugs)) != len(slugs):
        raise SystemExit("make_site: duplicate result slug in " + cls)
    out = []
    for text, entry in zip(items, mappings):
        slug = entry["slug"]
        match = re.match(r"^\*\*(.+?)\*\*:?\s*(.*)$", text, re.S)
        lead, body = (match.group(1), match.group(2)) if match else ("", text)
        if lead != entry.get("lead"):
            raise SystemExit(f"make_site: {cls}/{slug} is attached to the wrong result lead")
        target = f"proofs/{cls}-{slug}.html"
        lead_html = ""
        if lead:
            lead_html = (f'<strong class="res-lead"><a class="result-lead-link" '
                         f'href="{target}">{render_mixed(lead, cache)}</a></strong> ')
        out.append(
            f'<li id="result-{cls}-{slug}">{lead_html}{render_mixed(body, cache)} '
            f'<a class="proof-chain-link" href="{target}" aria-label="Proof chain: {esc(plain_text(lead or slug))}">proof chain</a></li>'
        )
    return f'<ul class="res-list {cls}">' + "".join(out) + "</ul>"
