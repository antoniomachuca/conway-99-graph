import Conway.Z11Kernel
import Conway.Z11Kernel.L141
import Conway.Z11Kernel.L142
import Conway.Z11Kernel.L143
import Conway.Z11Kernel.L144
import Conway.Z11Kernel.E145

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_140 : rowOpen [112014] 6 9543 6 18 [8] = true := by
  decide +kernel

theorem step_140_0 : step 0 [112014] 6 9543 6 18 5 [8] = some (7, 9543, 6, 18, 5, [8]) := by
  decide +kernel

theorem step_140_1 : step 1 [112014] 6 9543 6 18 5 [8] = some (7, 56199, 5, 17, 5, [6]) := by
  decide +kernel

theorem step_140_2 : step 2 [112014] 6 9543 6 18 5 [8] = some (7, 102855, 4, 14, 5, [4]) := by
  decide +kernel

theorem step_140_3 : step 3 [112014] 6 9543 6 18 5 [8] = some (7, 149511, 3, 9, 5, [2]) := by
  decide +kernel

theorem step_140_4 : step 4 [112014] 6 9543 6 18 5 [8] = some (7, 196167, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_140_5 : step 5 [112014] 6 9543 6 18 5 [8] = none := by
  decide +kernel

theorem shape_140 : search 185 [112014] 6 9543 6 18 5 9 [8] =
    (((((search 184 [112014] 7 9543 6 18 5 9 [8] ++ search 184 [112014] 7 56199 5 17 5 9 [6]) ++ search 184 [112014] 7 102855 4 14 5 9 [4]) ++ search 184 [112014] 7 149511 3 9 5 9 [2]) ++ search 184 [112014] 7 196167 2 2 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_140]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_140_0, step_140_1, step_140_2, step_140_3, step_140_4, step_140_5]

theorem empty_140 : search 185 [112014] 6 9543 6 18 5 9 [8] = [] := by
  rw [shape_140]
  rw [leaf_141, leaf_142, leaf_143, leaf_144, empty_145]
  rfl
