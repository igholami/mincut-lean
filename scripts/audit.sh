#!/usr/bin/env bash
# Trust audit: fails if the source contains forbidden placeholders or unsafe mechanisms, or if any
# declaration listed in scripts/audit_decls.txt depends on an axiom other than
# propext, Classical.choice, Quot.sound.
set -euo pipefail
cd "$(dirname "$0")/.."
fail=0
echo "== forbidden tokens"
if grep -rnE '\b(sorry|admit|native_decide|sorryAx)\b|^\s*axiom |^\s*@\[extern|\bunsafe\b|implemented_by|decide := true' \
    --include='*.lean' ExactMinCut ExactMinCut.lean | grep -v '^\s*--'; then
  echo "FAIL: forbidden token found"; fail=1
else echo "ok"; fi
echo "== axioms of audited declarations"
tmp=$(mktemp --suffix=.lean -p .)
{ echo "import ExactMinCut"; while read -r d; do [ -n "$d" ] && echo "#print axioms $d"; done < scripts/audit_decls.txt; } > "$tmp"
out=$(lake env lean "$tmp" 2>&1 || true); rm -f "$tmp"
echo "$out"
bad=$(echo "$out" | grep -oE "\[[^]]*\]" | tr -d '[]' | tr ',' '\n' | sed 's/ //g' | grep -vE '^(propext|Classical.choice|Quot.sound)?$' || true)
if [ -n "$bad" ]; then echo "FAIL: unauthorized axioms: $bad"; fail=1; fi
if echo "$out" | grep -qE ":[0-9]+:[0-9]+: error|^error"; then echo "FAIL: audit file did not elaborate"; fail=1; fi
exit $fail
