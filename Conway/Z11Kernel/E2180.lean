import Conway.Z11Kernel
import Conway.Z11Kernel.L2181
import Conway.Z11Kernel.E2182
import Conway.Z11Kernel.L2188
import Conway.Z11Kernel.L2189
import Conway.Z11Kernel.L2190

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2180 : rowOpen [336194, 3710704] 3 80 9 23 [8, 11] = true := by
  decide +kernel

theorem step_2180_0 : step 0 [336194, 3710704] 3 80 9 23 5 [8, 11] = some (4, 80, 9, 23, 5, [8, 11]) := by
  decide +kernel

theorem step_2180_1 : step 1 [336194, 3710704] 3 80 9 23 5 [8, 11] = some (4, 296, 8, 22, 5, [6, 10]) := by
  decide +kernel

theorem step_2180_2 : step 2 [336194, 3710704] 3 80 9 23 5 [8, 11] = some (4, 512, 7, 19, 5, [4, 9]) := by
  decide +kernel

theorem step_2180_3 : step 3 [336194, 3710704] 3 80 9 23 5 [8, 11] = some (4, 728, 6, 14, 5, [2, 8]) := by
  decide +kernel

theorem step_2180_4 : step 4 [336194, 3710704] 3 80 9 23 5 [8, 11] = some (4, 944, 5, 7, 5, [0, 7]) := by
  decide +kernel

theorem step_2180_5 : step 5 [336194, 3710704] 3 80 9 23 5 [8, 11] = none := by
  decide +kernel

theorem shape_2180 : search 180 [336194, 3710704] 3 80 9 23 5 9 [8, 11] =
    (((((search 179 [336194, 3710704] 4 80 9 23 5 9 [8, 11] ++ search 179 [336194, 3710704] 4 296 8 22 5 9 [6, 10]) ++ search 179 [336194, 3710704] 4 512 7 19 5 9 [4, 9]) ++ search 179 [336194, 3710704] 4 728 6 14 5 9 [2, 8]) ++ search 179 [336194, 3710704] 4 944 5 7 5 9 [0, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2180]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2180_0, step_2180_1, step_2180_2, step_2180_3, step_2180_4, step_2180_5]

theorem empty_2180 : search 180 [336194, 3710704] 3 80 9 23 5 9 [8, 11] = [] := by
  rw [shape_2180]
  rw [leaf_2181, empty_2182, leaf_2188, leaf_2189, leaf_2190]
  rfl
