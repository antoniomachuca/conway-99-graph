import Conway.Z11Kernel
import Conway.Z11Kernel.E412
import Conway.Z11Kernel.L438
import Conway.Z11Kernel.E439
import Conway.Z11Kernel.L481
import Conway.Z11Kernel.L482

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_411 : rowOpen [112014] 4 267 7 17 [8] = true := by
  decide +kernel

theorem step_411_0 : step 0 [112014] 4 267 7 17 5 [8] = some (5, 267, 7, 17, 5, [8]) := by
  decide +kernel

theorem step_411_1 : step 1 [112014] 4 267 7 17 5 [8] = some (5, 1563, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_411_2 : step 2 [112014] 4 267 7 17 5 [8] = some (5, 2859, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_411_3 : step 3 [112014] 4 267 7 17 5 [8] = some (5, 4155, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_411_4 : step 4 [112014] 4 267 7 17 5 [8] = some (5, 5451, 3, 1, 5, [0]) := by
  decide +kernel

theorem step_411_5 : step 5 [112014] 4 267 7 17 5 [8] = none := by
  decide +kernel

theorem shape_411 : search 187 [112014] 4 267 7 17 5 9 [8] =
    (((((search 186 [112014] 5 267 7 17 5 9 [8] ++ search 186 [112014] 5 1563 6 16 5 9 [6]) ++ search 186 [112014] 5 2859 5 13 5 9 [4]) ++ search 186 [112014] 5 4155 4 8 5 9 [2]) ++ search 186 [112014] 5 5451 3 1 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_411]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_411_0, step_411_1, step_411_2, step_411_3, step_411_4, step_411_5]

theorem empty_411 : search 187 [112014] 4 267 7 17 5 9 [8] = [] := by
  rw [shape_411]
  rw [empty_412, leaf_438, empty_439, leaf_481, leaf_482]
  rfl
