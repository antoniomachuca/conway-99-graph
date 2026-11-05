#!/bin/bash
# Prompt 44 §5.1 self-test of the orbit-value encoding.  Run from the worktree root.
R=~/conway_scratch/cutting_planes_20261031/rs; O=~/conway_scratch/eb_exact_p44; S=$O/selftest
RC="caffeinate -i python3 -I scripts/z2_q0_parity/run_child.py 3000 -- python3 -I -B scripts/z2_eb_exact/selftest.py"
rm -f $S/ov_*.jsonl
$RC $R/gamma.opb $O/cnf/ov_gamma.cnf point 1 0 $S/ov_gamma_point.jsonl $R/gamma.opb.point 1
$RC $R/gamma.opb $O/cnf/ov_gamma.cnf mutate 1000 44 $S/ov_gamma_mut.jsonl $R/gamma.opb.point 3
$RC $R/k3_00.opb $O/cnf/ov_k3_00.cnf random 100 45 $S/ov_k3_rand.jsonl - 3
$RC $R/c000.opb $O/cnf/ov_c000.cnf random 100 46 $S/ov_c000_rand.jsonl - 3
