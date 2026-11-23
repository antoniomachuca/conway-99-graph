import Conway.Z11Kernel
import Conway.Z11Kernel.E5033
import Conway.Z11Kernel.E5179
import Conway.Z11Kernel.E5454
import Conway.Z11Kernel.E5719
import Conway.Z11Kernel.E5992

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5032 : rowOpen [2015584] 5 3026 8 22 [8] = true := by
  decide +kernel

theorem step_5032_0 : step 0 [2015584] 5 3026 8 22 5 [8] = some (6, 3026, 8, 22, 5, [8]) := by
  decide +kernel

theorem step_5032_1 : step 1 [2015584] 5 3026 8 22 5 [8] = some (6, 10802, 7, 21, 5, [7]) := by
  decide +kernel

theorem step_5032_2 : step 2 [2015584] 5 3026 8 22 5 [8] = some (6, 18578, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_5032_3 : step 3 [2015584] 5 3026 8 22 5 [8] = some (6, 26354, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_5032_4 : step 4 [2015584] 5 3026 8 22 5 [8] = some (6, 34130, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_5032_5 : step 5 [2015584] 5 3026 8 22 5 [8] = none := by
  decide +kernel

theorem shape_5032 : search 186 [2015584] 5 3026 8 22 5 9 [8] =
    (((((search 185 [2015584] 6 3026 8 22 5 9 [8] ++ search 185 [2015584] 6 10802 7 21 5 9 [7]) ++ search 185 [2015584] 6 18578 6 18 5 9 [6]) ++ search 185 [2015584] 6 26354 5 13 5 9 [5]) ++ search 185 [2015584] 6 34130 4 6 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5032]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5032_0, step_5032_1, step_5032_2, step_5032_3, step_5032_4, step_5032_5]

theorem empty_5032 : search 186 [2015584] 5 3026 8 22 5 9 [8] = [] := by
  rw [shape_5032]
  rw [empty_5033, empty_5179, empty_5454, empty_5719, empty_5992]
  rfl
