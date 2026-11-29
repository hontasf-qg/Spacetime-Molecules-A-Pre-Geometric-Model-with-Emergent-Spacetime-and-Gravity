#!/usr/bin/env bash
# Compile both formal files and check their axiom reports.
#   Lean 4 (>= 4.22, for the `grind` tactic; tested with 4.33.0), core only
#   Coq/Rocq (tested with Coq 8.18.0), standard library only
# Override the binaries with LEAN_BIN and COQC_BIN.
set -euo pipefail
cd "$(dirname "$0")"
LEAN=${LEAN_BIN:-lean}; COQC=${COQC_BIN:-coqc}

echo "== Lean: $("$LEAN" --version)"
out=$("$LEAN" MolecularWDW.lean 2>&1) || { echo "$out"; echo "FAIL: Lean compilation"; exit 1; }
if grep -qE "error|declaration uses 'sorry'" <<<"$out"; then echo "$out"; echo "FAIL: errors or sorry"; exit 1; fi
bad=$(grep "depends on axioms" <<<"$out" | sed 's/.*\[\(.*\)\]/\1/' | tr ',' '\n' | tr -d ' ' \
      | grep -v -x -e propext -e Classical.choice -e Quot.sound || true)
if [ -n "$bad" ]; then echo "FAIL: non-standard Lean axioms: $bad"; exit 1; fi
nlean=$(grep -cE "depends on axioms|does not depend on any axioms" <<<"$out")
echo "Lean: compiled; $nlean main theorems audited; axioms within {propext, Classical.choice, Quot.sound}"

echo "== Rocq: $("$COQC" --version | head -1)"
outv=$("$COQC" MolecularWDW.v 2>&1) || { echo "$outv"; echo "FAIL: Rocq compilation"; exit 1; }
closed=$(grep -c "Closed under the global context" <<<"$outv")
axioms=$(awk '/^Axioms:/{inblk=1; next} /^Closed under/{inblk=0} inblk && /^[A-Za-z_][A-Za-z0-9_.]*$/{print}' <<<"$outv" | sort -u)
allowed=" ClassicalDedekindReals.sig_forall_dec FunctionalExtensionality.functional_extensionality_dep "
for a in $axioms; do
  case "$allowed" in *" $a "*) ;; *) echo "FAIL: unexpected Rocq axiom: $a"; exit 1;; esac
done
naud=$(grep -c "^Print Assumptions" MolecularWDW.v)
nax=$(grep -c "^Axioms:" <<<"$outv" || true)
if [ "$((closed + nax))" -ne "$naud" ]; then echo "FAIL: $naud audited, $closed closed + $nax with axioms"; exit 1; fi
echo "Rocq: compiled; $closed theorems closed under the global context; $nax real-number theorems use only:" $axioms
echo "All formal checks passed."
