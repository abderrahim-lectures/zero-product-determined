#!/usr/bin/env bash
# Rebuild the zero-product-determined program site.
# Usage: bash tools/update_site.sh [--push]
set -euo pipefail

REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RESEARCH_IDEAS="${RESEARCH_IDEAS:-/home/adrabi/dev/ri-worktrees/zpd-loop}"
LEDGER="$RESEARCH_IDEAS/ledger/projects/zero-product-determined/axiom-path.json"
LAYOUT="$RESEARCH_IDEAS/tools/scripts/check-page-layout.mjs"

cd "$REPO"
if [ -f "$LEDGER" ]; then
  cp "$LEDGER" axiom-path.json
fi

python3 -I tools/make_site.py

if [ -f "$LAYOUT" ]; then
  node "$LAYOUT" docs/index.html
fi

if [ "${1:-}" = "--push" ]; then
  if [ -n "$(git status --porcelain)" ]; then
    git add README.md CONTRIBUTORS.md docs axiom-path.json tools paper pdf checks lean-omm
    if ! git diff --cached --quiet; then
      git -c user.name="Abderrahim Adrabi" \
          -c user.email="184391033+abderrahim-lectures@users.noreply.github.com" \
          commit -m "site: rebuild program page"
      git push origin main
    fi
  fi
fi
