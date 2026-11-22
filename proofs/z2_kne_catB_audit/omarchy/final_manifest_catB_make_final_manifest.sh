#!/usr/bin/env bash
# Final catB manifest (Claude, 2026-11-22). Waits for the Engine A catB driver (PID 297417),
# then hashes binaries, shared library, sources, inputs, shards, survivors, logs, provenance.
set -uo pipefail
cd "$(dirname "$0")/.."
while kill -0 297417 2>/dev/null; do sleep 120; done
OUT=final_manifest_catB/FINAL_CATB_SHA256SUMS.txt
{
  ls k_nonempty_engineA_v2 k_nonempty_engineA_v2.cpp \
     indep_engine_B/engineB_exact_dfs indep_engine_B/engineB_exact_dfs.cpp \
     indep_engine_B/libcd08_exact_13.so indep_engine_B/cd08_exact_13.cpp indep_engine_B/engineB_farkas.py \
     indep_engine_B/test_engineB_controls.cpp test_engineA_controls.cpp run_full_kne_dual.sh
  find indep_catB_run engineA_catB_run engineA_catB_smoke provenance_20261122 -type f
  ls full_run_logs/gate0_engineA.log full_run_logs/gate0_engineB.log GENERATORS_SHA256SUMS.txt
} 2>/dev/null | sort -u | grep -v "^final_manifest_catB/" | xargs sha256sum > "$OUT"
sha256sum -c "$OUT" > final_manifest_catB/FINAL_CATB_VERIFY.log 2>&1; echo "verify rc=$?" >> final_manifest_catB/FINAL_CATB_VERIFY.log
{ echo "date $(date -Iseconds)"; echo "entries $(wc -l < "$OUT")";
  grep -h "COMPLETE" indep_catB_run/*stage2*.log engineA_catB_run/engineA_catB_sols.log 2>/dev/null | tail -3; } > final_manifest_catB/SUMMARY.txt
