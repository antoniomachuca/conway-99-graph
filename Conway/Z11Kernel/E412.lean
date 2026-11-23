import Conway.Z11Kernel
import Conway.Z11Kernel.L413
import Conway.Z11Kernel.L414
import Conway.Z11Kernel.E415
import Conway.Z11Kernel.L436
import Conway.Z11Kernel.L437

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_412 : rowOpen [112014] 5 267 7 17 [8] = true := by
  decide +kernel

theorem step_412_0 : step 0 [112014] 5 267 7 17 5 [8] = some (6, 267, 7, 17, 5, [8]) := by
  decide +kernel

theorem step_412_1 : step 1 [112014] 5 267 7 17 5 [8] = some (6, 8043, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_412_2 : step 2 [112014] 5 267 7 17 5 [8] = some (6, 15819, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_412_3 : step 3 [112014] 5 267 7 17 5 [8] = some (6, 23595, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_412_4 : step 4 [112014] 5 267 7 17 5 [8] = some (6, 31371, 3, 1, 5, [0]) := by
  decide +kernel

theorem step_412_5 : step 5 [112014] 5 267 7 17 5 [8] = none := by
  decide +kernel

theorem shape_412 : search 186 [112014] 5 267 7 17 5 9 [8] =
    (((((search 185 [112014] 6 267 7 17 5 9 [8] ++ search 185 [112014] 6 8043 6 16 5 9 [6]) ++ search 185 [112014] 6 15819 5 13 5 9 [4]) ++ search 185 [112014] 6 23595 4 8 5 9 [2]) ++ search 185 [112014] 6 31371 3 1 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_412]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_412_0, step_412_1, step_412_2, step_412_3, step_412_4, step_412_5]

theorem empty_412 : search 186 [112014] 5 267 7 17 5 9 [8] = [] := by
  rw [shape_412]
  rw [leaf_413, leaf_414, empty_415, leaf_436, leaf_437]
  rfl
