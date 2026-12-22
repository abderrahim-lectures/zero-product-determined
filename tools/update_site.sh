#!/usr/bin/env bash
# Rebuild the zero-product-determined programme site and axiom path.
# Usage: bash tools/update_site.sh [--push]
set -euo pipefail

REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RESEARCH_IDEAS="${RESEARCH_IDEAS:-/home/adrabi/dev/ri-worktrees/zpd-loop}"
LEDGER="$RESEARCH_IDEAS/ledger/projects/zero-product-determined/axiom-path.json"
AXIOM_TOOL="$RESEARCH_IDEAS/tools/scripts/axiom-path.py"
LAYOUT="$RESEARCH_IDEAS/tools/scripts/check-page-layout.mjs"

cd "$REPO"
if [ -f "$LEDGER" ]; then
  cp "$LEDGER" axiom-path.json
fi

if [ -f "$AXIOM_TOOL" ]; then
  python3 -I "$AXIOM_TOOL" build axiom-path.json
  cp axiom-path.html docs/axiom-path.html
fi

python3 -I - <<'PY'
from pathlib import Path
add = '<style>@media(max-width:820px){#facets:not(.open){display:none}}</style>\n'
for name in ("axiom-path.html", "docs/axiom-path.html"):
    p = Path(name)
    if not p.exists():
        continue
    s = p.read_text(encoding="utf-8")
    if add not in s:
        p.write_text(s.replace("</head>", add + "</head>"), encoding="utf-8")
PY

python3 -I tools/make_site.py

if [ -f "$LAYOUT" ]; then
  node "$LAYOUT" docs/index.html
  node "$LAYOUT" docs/axiom-path.html
fi

if [ "${1:-}" = "--push" ]; then
  if [ -n "$(git status --porcelain)" ]; then
    git add README.md CONTRIBUTORS.md docs axiom-path.json axiom-path.html tools paper pdf checks lean-omm
    if ! git diff --cached --quiet; then
      git -c user.name="Abderrahim Adrabi" \
          -c user.email="184391033+abderrahim-lectures@users.noreply.github.com" \
          commit -m "site: rebuild programme page and axiom path"
      git push origin main
    fi
  fi
fi
