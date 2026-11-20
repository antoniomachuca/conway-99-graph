#!/bin/bash
# Mac recheck of Zenodo draft 23763227 DRAT proofs (2026-10-29), drat-trim commit 2e3b2dc
cd "$(dirname "$0")"
DT=~/conway_scratch/tools/drat-trim/drat-trim
for r in 18 19; do
  start=$(date +%s)
  nice -n 10 "$DT" Z2K_r$r.cnf Z2K_r$r.drat -t 50000 -c Z2K_r$r.mac.core.cnf > Z2K_r$r.mac.check.log 2>&1
  rc=$?
  echo "Z2K_r$r rc=$rc wall=$(( $(date +%s) - start ))s" >> status.log
done
echo DONE >> status.log
