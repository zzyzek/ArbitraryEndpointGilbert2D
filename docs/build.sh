#!/usr/bin/env bash
# Build docs/ALGORITHM.html from docs/ALGORITHM.md and regenerate SVG figures.
#
# Uses pandoc with native HTML5 MathML (--mathml), so the output is completely
# self-contained offline with no MathJax or CDN dependency.
#
# Options:
#   --no-figs   Skip regenerating docs/figs/*.svg (compile Markdown -> HTML only)
#
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

REGEN_FIGS=1
for arg in "$@"; do
  if [ "$arg" = "--no-figs" ]; then
    REGEN_FIGS=0
  fi
done

if [ "$REGEN_FIGS" -eq 1 ]; then
  if [ ! -x "$REPO_ROOT/ref/c/stgfull" ]; then
    echo "Building ref/c/stgfull..."
    make -C "$REPO_ROOT/ref/c"
  fi
  echo "Generating SVG figures in docs/figs/..."
  python3 "$SCRIPT_DIR/gen_figures.py"
fi

echo "Building docs/ALGORITHM.html via pandoc (--mathml)..."
(
  cd "$SCRIPT_DIR"
  pandoc ALGORITHM.md \
    --from=markdown+tex_math_dollars+pipe_tables+fenced_code_blocks+implicit_figures \
    --to=html5 \
    --standalone \
    --mathml \
    --toc \
    --toc-depth=2 \
    --template=template.html \
    --css=style.css \
    -o ALGORITHM.html
)

echo "Built $SCRIPT_DIR/ALGORITHM.html"
