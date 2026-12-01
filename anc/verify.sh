#!/usr/bin/env bash
# verify.sh -- compile both formal files and check their axiom reports.
#   Rocq: coqc >= 8.18 (standard library only)
#   Lean: lean >= 4.22 (core only; the `grind` tactic is required)
# Usage: ./verify.sh            (from the directory holding the two files)
#        RUN_NOTEBOOK=1 ./verify.sh   also executes the companion and dynamics notebooks
set -u
status=0

echo "== Rocq =="
if command -v coqc >/dev/null 2>&1; then
  coqc --version | head -1
  if coqc MolecularSpacetime.v > rocq.log 2>&1; then
    n_print=$(grep -c '^Print Assumptions' MolecularSpacetime.v)
    n_closed=$(grep -c 'Closed under the global context' rocq.log)
    bad=$(grep -E '^[A-Za-z_.]+ *:' rocq.log | awk '{print $1}' | sort -u \
          | grep -v '^Axioms' | grep -v -E '^(ClassicalDedekindReals\.sig_forall_dec|ClassicalDedekindReals\.sig_not_dec|FunctionalExtensionality\.functional_extensionality_dep)$' || true)
    echo "audited theorems: $n_print; closed under the global context: $n_closed"
    if [ -n "$bad" ]; then echo "UNEXPECTED AXIOMS:"; echo "$bad"; status=1; else echo "other theorems use only real-library axioms: OK"; fi
  else
    echo "coqc FAILED (see rocq.log)"; tail -20 rocq.log; status=1
  fi
  if grep -nE '\bAdmitted\b|\badmit\b' MolecularSpacetime.v; then echo "Admitted/admit found"; status=1; fi
else
  echo "coqc not found: SKIPPED"; status=2
fi

echo "== Lean =="
if command -v lean >/dev/null 2>&1; then
  lean --version
  if lean MolecularSpacetime.lean > lean.log 2>&1; then
    n_print=$(grep -c '^#print axioms' MolecularSpacetime.lean)
    if grep -q 'sorryAx' lean.log; then echo "sorryAx found"; status=1; fi
    extra=$(grep -oE "'[A-Za-z_.]+'" lean.log | tr -d "'" | sort -u | grep -v -E '^(propext|Quot\.sound|Classical\.choice)$' | grep -v -E '^[A-Z][A-Za-z]+\.[a-z_A-Z0-9]+$' || true)
    echo "audited theorems: $n_print; lean.log holds the axiom report of each"
    grep -E "depends on axioms|does not depend on any axioms" lean.log | sed -E "s/'[^']*' //" | sort | uniq -c
  else
    echo "lean FAILED (see lean.log)"; grep -E "error" lean.log | head -20; status=1
  fi
else
  echo "lean not found: SKIPPED"; [ $status -eq 0 ] && status=2
fi

echo "== Theorem-name parity =="
python3 - <<'EOF'
import re
v=open('MolecularSpacetime.v').read(); l=open('MolecularSpacetime.lean').read()
rn=sorted(x.split('.')[-1] for x in re.findall(r'Print Assumptions (\S+)\.',v))
ln=sorted(x.split('.')[-1] for x in re.findall(r'#print axioms (\S+)',l))
print(len(rn),'Rocq,',len(ln),'Lean; identical name sets:',rn==ln)
EOF

if [ "${RUN_NOTEBOOK:-0}" = "1" ]; then
  echo "== Notebook =="
  for nb in spacetime_molecules_companion.ipynb spacetime_molecules_dynamics.ipynb; do
    jupyter nbconvert --to notebook --execute --inplace --ExecutePreprocessor.timeout=3600 "$nb" || status=1
  done
fi
exit $status
