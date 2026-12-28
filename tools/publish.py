"""Write generated pages, PDFs, robots rules and the sitemap."""
import html
import re
import shutil

from site_data import REFERENCES, REPO, SITE_URL
from site_render import check_katex_output


def publish_site(page, code_site, proof_pages):
    proof_dir = REPO / "docs" / "proofs"
    proof_dir.mkdir(parents=True, exist_ok=True)
    expected_proof_pages = {filename for filename, _page in proof_pages}
    for filename, proof_page in proof_pages:
        check_katex_output(proof_page, "docs/proofs/" + filename)
        (proof_dir / filename).write_text(proof_page, encoding="utf-8")
    for stale in proof_dir.glob("*.html"):
        if stale.name not in expected_proof_pages:
            stale.unlink()

    out = REPO / "docs" / "index.html"
    out.write_text(page, encoding="utf-8")
    published_pdf = REPO / "docs" / "pdf"
    published_pdf.mkdir(parents=True, exist_ok=True)
    source_pdf_names = {source.name for source in (REPO / "pdf").glob("*.pdf")}
    for stale in published_pdf.glob("*.pdf"):
        if stale.name not in source_pdf_names:
            stale.unlink()
    for source in sorted((REPO / "pdf").glob("*.pdf")):
        shutil.copyfile(source, published_pdf / source.name)
    (REPO / "docs" / "robots.txt").write_text(
        f"User-agent: *\nAllow: /\nSitemap: {SITE_URL}sitemap.xml\n", encoding="utf-8")
    pdf_urls = [SITE_URL + "pdf/" + f.name for f in sorted((REPO / "pdf").glob("*.pdf"))]
    proof_urls = [SITE_URL + "proofs/" + name for name in sorted(expected_proof_pages)]
    sitemap_urls = "".join(f"<url><loc>{html.escape(u)}</loc></url>"
                           for u in [SITE_URL] + pdf_urls + proof_urls + code_site.sitemap_urls)
    (REPO / "docs" / "sitemap.xml").write_text(
        '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">'
        + sitemap_urls + "</urlset>\n", encoding="utf-8")
    n_papers = len(list((REPO / "paper").glob("**/*.tex")))
    n_lean = len(list((REPO / "lean" / "Research").glob("**/*.lean")))
    print("wrote", out, f"{out.stat().st_size/1024:.0f} KB",
          "refs", len(REFERENCES), "papers", n_papers, "lean", n_lean)

    check_katex_output(page, "docs/index.html")
    banned = ['class="card', 'class="cell', 'res-card', 'conc-card', 'taskbox', 'leanbox',
              'axiom path', 'axiom-path', 'recorded nodes', 'open nodes']
    found = [x for x in banned if x in page.lower()]
    if found:
        raise SystemExit("make_site: banned card/block markup in docs/index.html: " + ", ".join(found))
    uk = ['programme', 'acknowledgements', 'characterise', 'formalise', 'formalised', 'analogue', 'normalisation']
    hits = [w for w in uk if re.search(r'\b' + w + r'\b', page, re.I)]
    if hits:
        raise SystemExit("make_site: UK spelling in docs/index.html: " + ", ".join(hits))
    return out
