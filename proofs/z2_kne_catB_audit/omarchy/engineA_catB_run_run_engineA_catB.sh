#!/usr/bin/env bash
# Engine A (unchanged binary from run 1) on catalog-B inputs, queued by Claude 2026-11-22.
# Waits for the catB Engine B driver (PID 293984) to exit, then runs Engine A on the
# same 9 cases (catB_9cases.txt = Lean cases9Data) and 259111 blocks.
set -euo pipefail
cd "$(dirname "$0")"
K=..
while kill -0 293984 2>/dev/null; do sleep 120; done
echo "start $(date -Iseconds) host $(hostname)"
echo "619847129995ce102a889912e8bbf8747f932da2175ef4a8021fbbc1162c1ac4  $K/k_nonempty_engineA_v2" | sha256sum -c
echo "7314492575df9f9dfcfc7eb65e9d6da92a4e779b33b4774c388bab08bcdc5e65  $K/k_nonempty_engineA_v2.cpp" | sha256sum -c
N=$(wc -l < $K/indep_catB_run/catB_catalog.txt | tr -d " ")
[[ "$N" -eq 259111 ]] || { echo "FATAL N=$N"; exit 1; }
$K/k_nonempty_engineA_v2 --cases $K/indep_catB_run/catB_9cases.txt --run $K/indep_catB_run/catB_catalog.txt 0 "$N" 16 engineA_catB_sols.log > engineA_catB.log 2>&1
grep "^COMPLETE " engineA_catB_sols.log | tail -1
sha256sum $K/k_nonempty_engineA_v2 $K/k_nonempty_engineA_v2.cpp $K/indep_catB_run/catB_9cases.txt $K/indep_catB_run/catB_catalog.txt run_engineA_catB.sh engineA_catB.log engineA_catB_sols.log > ENGINEA_CATB_SHA256SUMS.txt
echo "done $(date -Iseconds)"
