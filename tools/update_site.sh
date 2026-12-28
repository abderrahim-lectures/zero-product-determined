#!/usr/bin/env bash
# Rebuild the zero-product-determined program site.
# Usage: bash tools/update_site.sh [--push]
set -euo pipefail

REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RESEARCH_IDEAS="${RESEARCH_IDEAS:-/home/adrabi/dev/ri-worktrees/zpd-loop}"
LAYOUT="$RESEARCH_IDEAS/tools/scripts/check-page-layout.mjs"

cd "$REPO"

# The layout check is mandatory; fail before rebuilding if its helper is missing.
if [ ! -f "$LAYOUT" ]; then
  echo "update_site.sh: layout checker not found at $LAYOUT; set RESEARCH_IDEAS to a checkout that contains tools/scripts/check-page-layout.mjs" >&2
  exit 1
fi

python3 -I tools/make_site.py
node "$LAYOUT" docs/index.html

if [ "${1:-}" = "--push" ]; then
  if [ -n "$(git status --porcelain)" ]; then
    git add README.md CONTRIBUTORS.md docs tools paper pdf checks lean
    if ! git diff --cached --quiet; then
      git -c user.name="Abderrahim Adrabi" \
          -c user.email="184391033+abderrahim-lectures@users.noreply.github.com" \
          commit -m "site: rebuild program page"
      git push origin main
    fi
  fi
fi
