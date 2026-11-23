import Conway.Z11Kernel
import Conway.Z11Kernel.L2643
import Conway.Z11Kernel.E2644
import Conway.Z11Kernel.E3048
import Conway.Z11Kernel.E3626
import Conway.Z11Kernel.E3968
import Conway.Z11Kernel.L4174

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2642 : rowOpen [2015584] 4 218 11 29 [11] = true := by
  decide +kernel

theorem step_2642_0 : step 0 [2015584] 4 218 11 29 5 [11] = some (5, 218, 11, 29, 5, [11]) := by
  decide +kernel

theorem step_2642_1 : step 1 [2015584] 4 218 11 29 5 [11] = some (5, 1514, 10, 28, 5, [10]) := by
  decide +kernel

theorem step_2642_2 : step 2 [2015584] 4 218 11 29 5 [11] = some (5, 2810, 9, 25, 5, [9]) := by
  decide +kernel

theorem step_2642_3 : step 3 [2015584] 4 218 11 29 5 [11] = some (5, 4106, 8, 20, 5, [8]) := by
  decide +kernel

theorem step_2642_4 : step 4 [2015584] 4 218 11 29 5 [11] = some (5, 5402, 7, 13, 5, [7]) := by
  decide +kernel

theorem step_2642_5 : step 5 [2015584] 4 218 11 29 5 [11] = some (5, 6698, 6, 4, 5, [6]) := by
  decide +kernel

theorem shape_2642 : search 187 [2015584] 4 218 11 29 5 9 [11] =
    (((((search 186 [2015584] 5 218 11 29 5 9 [11] ++ search 186 [2015584] 5 1514 10 28 5 9 [10]) ++ search 186 [2015584] 5 2810 9 25 5 9 [9]) ++ search 186 [2015584] 5 4106 8 20 5 9 [8]) ++ search 186 [2015584] 5 5402 7 13 5 9 [7]) ++ search 186 [2015584] 5 6698 6 4 5 9 [6]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2642]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2642_0, step_2642_1, step_2642_2, step_2642_3, step_2642_4, step_2642_5]

theorem empty_2642 : search 187 [2015584] 4 218 11 29 5 9 [11] = [] := by
  rw [shape_2642]
  rw [leaf_2643, empty_2644, empty_3048, empty_3626, empty_3968, leaf_4174]
  rfl
