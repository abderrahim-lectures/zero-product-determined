# Site development guide

This guide covers the static site generator, the Lean browser, paper links, and the PDF viewer.
Run commands from the repository root unless the command names another directory.
Edit source files under `tools/` and content under `paper/` or `lean/`.
Files under `docs/` are generated.

## Build and test

Build every page and copy every published PDF:

```bash
python3 -I tools/make_site.py
```

Check the paper-item index without changing it:

```bash
python3 -I tools/build_paper_items.py
```

The current index has 504 numbered items. The checker compares source labels, file hashes, item headings, and physical PDF pages.

Run the static tests:

```bash
python3 -I tools/check_source_pages.py
python3 -I tools/test_site_viewers.py
```

The first command checks checked-in source text without rebuilding it.

Run the browser tests with the Python environment that contains Playwright:

```bash
/home/adrabi/dev/research-ideas/tools/graph-env/.venv/bin/python -I tools/test_site_browser.py
```

The browser tests start a local HTTP server. They cover desktop, mobile, JavaScript-disabled operation, annotations, storage conflicts, and navigation.

Run the layout check on a generated page:

```bash
node /home/adrabi/dev/research-ideas/tools/scripts/check-page-layout.mjs docs/index.html
```

Run the research-repository governance checks from that repository:

```bash
python3 -I tools/scripts/openmathos/check-site-structure.py --public-repo /home/adrabi/dev/zero-product-determined
python3 -I tools/scripts/openmathos/check-site-axiom-counts.py --public-repo /home/adrabi/dev/zero-product-determined
```

## Module map

The generator has small modules with one main responsibility each.

| File | Responsibility |
|---|---|
| `tools/make_site.py` | Orchestrates loading, rendering, and publication. It also keeps the old test imports working. |
| `tools/site_data.py` | Holds programme text, references, paper metadata, timelines, and result lists. |
| `tools/site_render.py` | Renders citations and mathematics. It loads proof nodes and orders proof chains. |
| `tools/site_assets.py` | Holds shared CSS, theme behavior, and the PDF-dialog controller. |
| `tools/paper_code.py` | Assigns programme results to papers. |
| `tools/home_page.py` | Renders the homepage and its structured data. |
| `tools/proof_pages.py` | Renders ordered result and proof-chain pages. |
| `tools/publish.py` | Writes pages, PDFs, robots rules, and the sitemap. It removes stale outputs. |
| `tools/lean_metadata.py` | Declares paper entry modules, source patterns, and result classification. |
| `tools/lean_parser.py` | Scans imports, namespaces, declarations, and source text. |
| `tools/lean_html.py` | Provides HTML escaping, declaration anchors, breadcrumbs, and page headers. |
| `tools/lean_code.py` | Generates paper code indexes and line-numbered Lean source pages. |
| `tools/paper_docs.py` | Resolves declaration labels to paper items and PDF pages. It reports coverage. |
| `tools/build_paper_items.py` | Builds and verifies the numbered paper-item index. |

Keep each Python file below 800 lines. Split a file when it gains a second clear responsibility.

## Data flow

1. `make_site.py` loads `proof-data.json` and `result-proofs.json`.
2. `site_render.py` renders all mathematical formulas through the vendored KaTeX script.
3. `paper_code.py` checks that every result belongs to its intended paper or programme group.
4. `lean_parser.py` scans every Lean source and resolves each import closure.
5. `paper_docs.py` reads declaration doc comments and checked override records.
6. `lean_code.py` writes source pages, paper code indexes, and `docs/code/coverage.json`.
7. `proof_pages.py` writes each dependency chain in dependency-first order.
8. `home_page.py` writes the homepage.
9. `publish.py` writes shared assets, robots rules, and the sitemap. It removes stale pages and PDFs.

## Add a paper

1. Add `paper/<slug>/<slug>.tex` and its `latexmkrc` file.
2. Build the paper and place the current PDF in `pdf/<slug>-vN.pdf`.
3. Add the title, alphaXiv URL when present, and PDF name to `PAPERS` in `site_data.py`.
4. Add the formalization state to `FORMALIZATION`.
5. Add the short title and entry modules to `PAPER_SHORT` and `PAPER_ENTRIES` in `lean_metadata.py`.
6. Add result mappings under `PAPER_ADDITIONS` when one paper has several programme result entries.
7. Add the new paper-item records with `build_paper_items.py`, as described below.
8. Add source and declaration documentation. Then run every test and review the module count.

A paper with no alphaXiv URL uses an empty string in its metadata. Add the URL after submission.

## Add or change a result mapping

`tools/proof-data.json` holds one record per definition, result, reference, example, or question.
Each record has a unique `id`, a `kind`, a `statement`, and optional dependencies, Lean references, source notes, and tasks.

`tools/result-proofs.json` maps each displayed result to its proof roots.
A proved or refuted entry needs nonempty roots and a completed chain.
An open entry may name its question and its missing step.
Use `scope` for a specific limitation of the recorded evidence.

The generator rejects duplicate node identifiers, missing dependencies, cycles, empty settled-result chains, and generic `gap` entries.
Keep every proof reference in the form `path/File.lean:Namespace.declaration`.
The generator checks every target before publication.

## Register Lean entry modules

`PAPER_ENTRIES` names the top-level modules for each paper.
The generator follows imports recursively and includes the full closure.

Two papers need special handling:

- `zpd-nullstellensatz-m2` uses the checked family of `PaperNullstellensatzM2*.lean` entry files.
- `zpd-fzpd-m2` takes entry files from its proof records and the named assembly modules in `lean_metadata.py`.

The generated set currently contains 2,992 source modules. The guard in `EXPECTED_MODULE_COUNT` prevents accidental scope changes.
When new canonical modules are added, review the per-paper closure counts before changing this number.
Exclude superseded table files through the entry-point selection rather than deleting their source history.

## Declaration and import scanning

The scanner tracks nested namespaces and sections. It supports Unicode identifiers, dotted declaration names, local and scoped modifiers, and anonymous instances and examples.
Anonymous declarations receive a source-page identity with their line number. This identity is for navigation; it does not claim to be a name generated by Lean.
Each declaration anchor is the first 20 hexadecimal characters of the SHA-256 hash of its full name.
Every source line also has a stable `L<n>` anchor.

Nested block comments and strings are blanked before declaration and import scanning. Original source lines remain unchanged in the generated HTML.
This prevents comment text from becoming a false declaration.

Imports starting with `Mathlib`, `TauCeti`, `Init`, or `Lean` remain external.
A `Research.Zpd.*` import maps to the matching source path.
A bare import prefers a file in the importer's own directory. This rule handles duplicate basenames in separate proof packages.
An unresolved or genuinely ambiguous import stops the build.

## Connect Lean declarations to the paper

The best mapping is an exact LaTeX label in the declaration's immediate doc comment:

```lean
/-- Theorem `thm:a01-main`: the unitization is zero product determined. -/
theorem paper_thm_a01_main ...
```

The scanner accepts labels beginning with `thm`, `lem`, `prop`, `cor`, `def`, `ex`, or `rem`.
The immediate doc block must begin with a result kind and contain exactly one label.
This rule prevents an assumption from becoming the declaration's paper item.
Other comments need an explicit override or remain supporting.
The label must occur in the paper source and in `tools/paper-items.json`.
A label shared by several relevant papers is skipped when its target is unclear.

Use `tools/paper-declarations.json` for a mapping that has clear evidence but no immediate label in the doc comment.
Its key is `<relative Lean path>::<full declaration name>`.
Its value names the paper slug and exact label.
An optional `note` gives a short human-language explanation from the paper or Lean source.
The connected-space records use this file because their per-paper Lean README gives the exact result mapping.

Every declaration also has a visible note. It comes from an override, the immediate source comment, or a supporting-role description.
`tools/lean_notes.py` reads each code line literally and adds a plain-language reading of its syntax.
These readings describe the source text and do not infer a new proof reason.

Every declaration receives one of two displays:

- **Paper: Kind Number, p. N** links to the exact PDF page.
- **supporting declaration** means that no one-to-one numbered item is recorded for that declaration.

`docs/code/coverage.json` counts both groups.
A missing mapping must never be replaced by a guessed theorem number or page.

## Rebuild the paper-item index

Build every changed paper first. Keep the LaTeX auxiliary files from the same source version as the published PDF.
The auxiliary file supplies the item number. The PDF text supplies the physical page.

Run:

```bash
python3 -I tools/build_paper_items.py --aux-root /path/to/aux-root
```

The auxiliary root may use either layout:

```text
<slug>/build/<slug>-vN.aux
<slug>/<slug>-vN.aux
```

The command rewrites `tools/paper-items.json` and verifies every item.
It stores source and PDF hashes so a later paper change stops the site build.
Run the command without `--aux-root` for verification only.

## PDF viewing and browser-local annotations

`site_assets.py` opens each paper through the PDF.js viewer under `docs/pdfjs/`.
The direct PDF link remains available when JavaScript or the dialog API is unavailable.

`docs/code/paper-items.json` lists every numbered paper item and its checked declaration anchors.
`docs/pdfjs/web/paper-links.js` makes the item heading clickable.
A direct declaration opens at its exact anchor. Navigation prefers the paper entry module and then the exact `paper_<label>` declaration.
An item without a direct declaration opens its paper code index with an explanatory title.
Link rectangles refresh after zoom and rotation with the inverse layer transform. A heading must start at the start of its PDF text span, so a body reference does not receive the link.
Pages rendered before the index arrives are replayed. A short click opens after 500 ms. A second click within 600 ms cancels navigation and preserves selection.
The browser suite checks every numbered item in every published PDF, delayed index loading, zoom, rotation, body-reference rejection, slow double-clicks and heading highlights.

`docs/pdfjs/web/highlights.js` stores annotated PDF bytes in IndexedDB.
The database key is the paper URL. Each paper has separate state.
A write ID detects stale tabs. Saves and clears use one read-write transaction.
Clear operations leave a tombstone so another tab cannot restore deleted work.
A failed restore blocks later writes and shows an error.
Closing without a successful save needs a second confirmation.
The viewer disables opening a different local file under the current paper's storage key.

Test changes to this code in two tabs and on plain HTTP.
Include reload, clear, restore failure, stale save, stale clear, and close behavior.

`docs/pdfjs/UPSTREAM.md` records the PDF.js version, source commit, archive hash, and local changes.
Update it whenever the viewer assets change.

## SEO and publication files

Every HTML page has one title, one description, one canonical URL, and a robots rule.
Proof and code pages have visible breadcrumbs and matching `BreadcrumbList` data.
Paper code indexes use `CollectionPage`.
Source pages use `WebPage` and `SoftwareSourceCode`.
The PDF.js viewer uses `noindex,follow` and stays outside the sitemap.

`publish.py` writes `robots.txt` and `sitemap.xml`.
The sitemap includes the homepage, all published PDFs, proof pages, paper code indexes, and Lean source pages.
Keep titles and descriptions unique and readable without raw LaTeX.

## Common failures

| Message or symptom | Cause and fix |
|---|---|
| `paper/result classification is incomplete` | A result is missing from its paper assignment or `PROGRAM_RESULTS`. Update `paper_code.py` metadata. |
| `unknown proof node` or `dependency cycle` | Repair the roots or dependencies in the proof JSON. |
| `reference outside generated source set` | Add the owning entry module or correct the Lean reference path. |
| `unresolved or ambiguous declaration` | Use the full namespace and check that the declaration exists outside comments. |
| `ambiguous or missing bare import` | Use a qualified `Research.Zpd.*` import or place the dependency beside its importer. |
| `expected 1517 modules` | Review every entry closure and the canonical source inventory before updating the expected count. |
| `stale paper index` | Rebuild the paper and `paper-items.json` after a source or PDF change. |
| `PDF page mismatch` | Check that the auxiliary files and PDF belong to the same version. Review the extracted item heading. |
| `invalid override` or `overrides name missing declarations` | Correct the full declaration name, paper slug, and label in `paper-declarations.json`. |
| `KaTeX error` | Fix the formula in source data. The generated HTML must contain no KaTeX error marker. |
| A proof link returns 404 | Rebuild the site and check the relative path from that page's directory. |
| An annotation fails to save | Read the visible status, reload in a fresh tab, and run the storage-conflict browser tests. |
