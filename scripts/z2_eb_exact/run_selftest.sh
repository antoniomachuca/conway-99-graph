#!/bin/bash
# Prompt 44 §5.1 self-test runner.  Run from the worktree root.
R=~/conway_scratch/cutting_planes_20261031/rs; O=~/conway_scratch/eb_exact_p44; S=$O/selftest
RC="caffeinate -i python3 -I scripts/z2_q0_parity/run_child.py 3000 -- python3 -I -B scripts/z2_eb_exact/selftest.py"
rm -f $S/gamma_mut.jsonl $S/k3_rand.jsonl $S/c000_rand.jsonl
$RC $R/gamma.opb $O/cnf/gamma.cnf mutate 1000 44 $S/gamma_mut.jsonl $R/gamma.opb.point 3
$RC $R/k3_00.opb $O/cnf/k3_00.cnf random 100 45 $S/k3_rand.jsonl - 3
$RC $R/c000.opb $O/cnf/c000.cnf random 100 46 $S/c000_rand.jsonl - 3
