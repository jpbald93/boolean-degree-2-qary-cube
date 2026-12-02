#!/usr/bin/env bash
# Build the development and check the axiom footprint of the main theorem.
set -euo pipefail
cd "$(dirname "$0")"

echo "== lake build"
lake build

echo "== axioms of R2Q.main_bound"
tmp="$(mktemp /tmp/r2q_axioms_XXXXXX.lean)"
printf 'import R2Q\nopen R2Q\n#print axioms R2Q.main_bound\n' > "$tmp"
out="$(lake env lean "$tmp")" || { rm -f "$tmp"; echo "CHECK FAIL: axiom print did not elaborate"; exit 1; }
rm -f "$tmp"
echo "$out"

if echo "$out" | grep -qF "[propext, Classical.choice, Quot.sound]"; then
  echo "CHECK PASS (main_bound, standard axioms only)"
else
  echo "CHECK FAIL: unexpected axiom footprint"
  exit 1
fi

if grep -rn --include='*.lean' -E '\b(sorry|admit)\b|native_decide' R2Q/ ; then
  echo "CHECK FAIL: forbidden construct found"
  exit 1
fi
echo "CHECK PASS (no sorry, admit or native_decide under R2Q/)"
