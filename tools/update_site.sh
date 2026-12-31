#!/usr/bin/env bash
# Rebuild the zero-product-determined program site.
# Usage: bash tools/update_site.sh [--push]
set -euo pipefail

REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RESEARCH_IDEAS="${RESEARCH_IDEAS:-/home/adrabi/dev/ri-worktrees/zpd-loop}"
LAYOUT="$RESEARCH_IDEAS/tools/scripts/check-page-layout.mjs"
PROOF_SOURCE="$RESEARCH_IDEAS/ledger/projects/zero-product-determined/axiom-path.json"

cd "$REPO"

# The layout check is mandatory; fail before rebuilding if its helper is missing.
if [ ! -f "$LAYOUT" ]; then
  echo "update_site.sh: layout checker not found at $LAYOUT; set RESEARCH_IDEAS to a checkout that contains tools/scripts/check-page-layout.mjs" >&2
  exit 1
fi

if [ -f "$PROOF_SOURCE" ]; then
  cp "$PROOF_SOURCE" tools/proof-data.json
fi
python3 -I tools/build_paper_items.py
python3 -I tools/make_site.py
python3 -I tools/check_source_pages.py
PYTHONDONTWRITEBYTECODE=1 python3 -I -B tools/test_site_viewers.py
node "$LAYOUT" docs/index.html
node "$LAYOUT" docs/code/zpd-fzpd-m2/index.html
node "$LAYOUT" docs/code/source/Foundation.lean.html
node "$LAYOUT" docs/code/source/FzpdM2ExamplesF3Stack/M11FS6Factor1.lean.html

if [ "${1:-}" = "--push" ]; then
  bash "$REPO/tools/update_report.sh" --publish || echo "update_site: programme report update failed" >&2
  PLAYWRIGHT_PYTHON="${PLAYWRIGHT_PYTHON:-/home/adrabi/dev/research-ideas/tools/graph-env/.venv/bin/python}"
  if [ ! -x "$PLAYWRIGHT_PYTHON" ]; then
    echo "update_site: Playwright Python is required before --push: $PLAYWRIGHT_PYTHON" >&2
    exit 1
  fi
  PLAYWRIGHT_BROWSERS_PATH="${PLAYWRIGHT_BROWSERS_PATH:-$HOME/.cache/ms-playwright}" \
    PYTHONDONTWRITEBYTECODE=1 "$PLAYWRIGHT_PYTHON" -I -B tools/test_site_browser.py
  if [ -n "$(git status --porcelain)" ]; then
    git add README.md DEVELOPMENT.md CONTRIBUTORS.md docs tools paper pdf checks lean report
    if ! git diff --cached --quiet; then
      git -c user.name="Abderrahim Adrabi" \
          -c user.email="184391033+abderrahim-lectures@users.noreply.github.com" \
          commit -m "site: rebuild program page"
      git push origin main
    fi
  fi
fi

if [ "${1:-}" != "--push" ]; then
  bash "$REPO/tools/update_report.sh" || echo "update_site: programme report update failed" >&2
fi
