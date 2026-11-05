#!/bin/bash
# Prompt 44 §5.3 Gate 0 for M1 with the orbit-value encoding.  Run from the worktree root.
R=~/conway_scratch/cutting_planes_20261031/rs; O=~/conway_scratch/eb_exact_p44; G=$O/gate0
GR="caffeinate -i python3 -I -B scripts/z2_eb_exact/gate_run.py"
$GR m1 ovN1_k3_00 $R/k3_00.opb $O/cnf/ov_k3_00.cnf 1800 drat   $G
$GR m1 ovN2_c012  $R/c012.opb  $O/cnf/ov_c012.cnf  1800 drat   $G
$GR m1 ovN3_t2c0  $O/opb/t2_case0.opb $O/cnf/ov_t2_case0.cnf 1800 drat $G
$GR m1 ovP1_gamma $R/gamma.opb $O/cnf/ov_gamma.cnf 1800 nodrat $G
