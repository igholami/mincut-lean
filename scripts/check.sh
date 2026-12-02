#!/usr/bin/env bash
# Build the given Lean files (as modules, with their dependencies) and summarize diagnostics.
# Usage: scripts/check.sh ExactMinCut/Foo.lean [more files...]
cd "$(dirname "$0")/.."
targets=()
for f in "$@"; do m=${f%.lean}; targets+=("${m//\//.}"); done
log=.lake/check.log
timeout 3000 lake build "${targets[@]}" > "$log" 2>&1
status=$?
grep -E "^(error|warning: .*sorry)|error:|✖|Build completed|build failed" "$log" | head -${MAXLINES:-60}
grep -B2 -A12 "error:" "$log" | head -${MAXLINES2:-200}
echo "lake exit status: $status"
