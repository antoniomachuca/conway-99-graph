/-
  Track F audit (scratch, not production): exact statements and transitive axioms of the
  hZ2 baseline theorems at commit 3c9c665.  Run through the shared serial wrapper:
    python3 ".../scratch/hz2_serial.py" lake env lean -M2048 -j1 scratch/hz2_verify/AuditZ2Baseline.lean
-/
import Conway.Z2Cube

open Matrix99

-- Definitions the hZ2 statements depend on
#print Matrix99.ConwayAdj
#print HasExactlyOneFixedPoint
#print Matrix99.targetRHS
#print Matrix99.Z2Block.FlipConway
#print Matrix99.Z2Block.PartnerAt
#print Matrix99.Z2Block.PairAt
#print Matrix99.Z2Block.Cnf.cnfZ2
#print Matrix99.Z2Block.cnfZ2b
#print ConwayCNF.Satisfiable

-- Z2Block
#check @Matrix99.Z2Block.alpha1_eq_14
#check @Matrix99.Z2Block.t_swaps
#check @Matrix99.Z2Block.t_comm
#check @Matrix99.Z2Block.involution_block
#check @Matrix99.Z2Block.noInvolution_iff_noFlipResidual
#print axioms Matrix99.Z2Block.alpha1_eq_14
#print axioms Matrix99.Z2Block.t_swaps
#print axioms Matrix99.Z2Block.t_comm
#print axioms Matrix99.Z2Block.X_flip_inv
#print axioms Matrix99.Z2Block.involution_block
#print axioms Matrix99.Z2Block.noInvolution_iff_noFlipResidual
#print axioms Matrix99.Z2Block.far_check
#print axioms Matrix99.Z2Block.nf_check

-- Z2Partner
#check @Matrix99.Z2Block.X_self_flip
#check @Matrix99.Z2Block.partner
#print axioms Matrix99.Z2Block.X_self_flip
#print axioms Matrix99.Z2Block.partner
#print axioms Matrix99.Z2Block.disj_check

-- Z2Cases
#check @Matrix99.Z2Block.relabel
#check @Matrix99.Z2Block.three_cases
#check @Matrix99.Z2Block.noInvolution_iff_three_cases
#check Matrix99.Z2Block.cases_pairs
#print axioms Matrix99.Z2Block.relabel
#print axioms Matrix99.Z2Block.three_cases
#print axioms Matrix99.Z2Block.noInvolution_iff_three_cases
#print axioms Matrix99.Z2Block.z_check

-- Z2CNF
#check @Matrix99.Z2Block.Cnf.cnfZ2_sound
#check @Matrix99.Z2Block.noInvolution_of_cnf
#print axioms Matrix99.Z2Block.Cnf.spec_counts
#print axioms Matrix99.Z2Block.Cnf.cnfZ2_eval
#print axioms Matrix99.Z2Block.Cnf.cnfZ2_sound
#print axioms Matrix99.Z2Block.noInvolution_of_cnf

-- Z2Cases2
#check @Matrix99.Z2Block.level2
#check @Matrix99.Z2Block.cnfZ2b_sound
#check @Matrix99.Z2Block.noInvolution_of_cnf2
#print axioms Matrix99.Z2Block.level2
#print axioms Matrix99.Z2Block.l2_check2
#print axioms Matrix99.Z2Block.l2_check1
#print axioms Matrix99.Z2Block.l2_check0
#print axioms Matrix99.Z2Block.cnfZ2b_sound
#print axioms Matrix99.Z2Block.subcases_length
#print axioms Matrix99.Z2Block.noInvolution_of_cnf2

-- CnfCube / Z2Cube
#check @ConwayCNF.unsat_of_cubes
#check @Matrix99.Z2Block.Cube.z2_c2_s2_of_cubes1
#check @Matrix99.Z2Block.Cube.z2_c2_s2_of_cubes2
#print axioms ConwayCNF.unsat_of_cubes
#print axioms Matrix99.Z2Block.Cube.treeA1_wf
#print axioms Matrix99.Z2Block.Cube.treeA2_wf
#print axioms Matrix99.Z2Block.Cube.z2_c2_s2_of_cubes1
#print axioms Matrix99.Z2Block.Cube.z2_c2_s2_of_cubes2

-- Data sanity (cheap evaluations)
#eval (Matrix99.Z2Block.cy0, Matrix99.nePair Matrix99.Z2Block.cy0,
  Matrix99.nePair (Matrix99.Z2Block.flip84 Matrix99.Z2Block.cy0))
#eval [Matrix99.Z2Block.cn2, Matrix99.Z2Block.cn1, Matrix99.Z2Block.cn0].map fun n =>
  (n.val, Matrix99.nePair n, (Matrix99.Z2Block.flip84 n).val, Matrix99.nePair (Matrix99.Z2Block.flip84 n))
#eval Matrix99.Z2Block.subcases.map fun c => (c.1.val, c.2.1.val, c.2.2.val,
  Matrix99.nePair c.2.1, Matrix99.nePair c.2.2)
#eval (Matrix99.Z2Block.Cube.y2a.val, Matrix99.nePair Matrix99.Z2Block.Cube.y2a,
  Matrix99.Z2Block.Cube.y3a.val, Matrix99.nePair Matrix99.Z2Block.Cube.y3a,
  Matrix99.Z2Block.Cube.treeA1.size, Matrix99.Z2Block.Cube.treeA2.size)
