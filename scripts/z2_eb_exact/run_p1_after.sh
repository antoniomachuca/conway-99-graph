#!/bin/bash
# Prompt 44: P1 for M2 and flat M1 once no foreign solver runs.  From the worktree root.
R=~/conway_scratch/cutting_planes_20261031/rs; O=~/conway_scratch/eb_exact_p44; G=$O/gate0
foreign() { ps -axo command | grep -E '^(/opt/homebrew/bin/)?(kissat|cadical)' | grep -v eb_exact_p44 | grep -c . ; }
waitfree() { while [ "$(foreign)" -gt 0 ]; do sleep 60; done; date; }
waitfree; caffeinate -i python3 -I -B scripts/z2_eb_exact/gate_run.py m2 P1_gamma $R/gamma.opb - 1800 - $G
waitfree; caffeinate -i python3 -I -B scripts/z2_eb_exact/gate_run.py m1 P1_gamma $R/gamma.opb $O/cnf/gamma.cnf 1800 nodrat $G
