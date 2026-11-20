#!/bin/bash
# Prompt 44 §5.3 Gate 0.  Usage: run_gate0.sh m1|m2   (from the worktree root)
R=~/conway_scratch/cutting_planes_20261031/rs; O=~/conway_scratch/eb_exact_p44; G=$O/gate0
GR="caffeinate -i python3 -I -B scripts/z2_eb_exact/gate_run.py"
if [ "$1" = m1 ]; then
  $GR m1 N2_c012  $R/c012.opb  $O/cnf/c012.cnf  1800 drat   $G
  $GR m1 N1_k3_00 $R/k3_00.opb $O/cnf/k3_00.cnf 1800 drat   $G
  $GR m1 N3_t2c0  $O/opb/t2_case0.opb $O/cnf/t2_case0.cnf 1800 drat $G
  $GR m1 P1_gamma $R/gamma.opb $O/cnf/gamma.cnf 1800 nodrat $G
else
  $GR m2 N2_c012  $R/c012.opb  - 1800 - $G
  $GR m2 N1_k3_00 $R/k3_00.opb - 1800 - $G
  $GR m2 N3_t2c0  $O/opb/t2_case0.opb - 1800 - $G
  $GR m2 P1_gamma $R/gamma.opb - 1800 - $G
fi
