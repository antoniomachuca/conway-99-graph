import Conway.Z11Kernel
import Conway.Z11Kernel.L3049
import Conway.Z11Kernel.E3050
import Conway.Z11Kernel.E3196
import Conway.Z11Kernel.L3478
import Conway.Z11Kernel.E3479
import Conway.Z11Kernel.L3625

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3048 : rowOpen [2015584] 5 2810 9 25 [9] = true := by
  decide +kernel

theorem step_3048_0 : step 0 [2015584] 5 2810 9 25 5 [9] = some (6, 2810, 9, 25, 5, [9]) := by
  decide +kernel

theorem step_3048_1 : step 1 [2015584] 5 2810 9 25 5 [9] = some (6, 10586, 8, 24, 5, [8]) := by
  decide +kernel

theorem step_3048_2 : step 2 [2015584] 5 2810 9 25 5 [9] = some (6, 18362, 7, 21, 5, [7]) := by
  decide +kernel

theorem step_3048_3 : step 3 [2015584] 5 2810 9 25 5 [9] = some (6, 26138, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_3048_4 : step 4 [2015584] 5 2810 9 25 5 [9] = some (6, 33914, 5, 9, 5, [5]) := by
  decide +kernel

theorem step_3048_5 : step 5 [2015584] 5 2810 9 25 5 [9] = some (6, 41690, 4, 0, 5, [4]) := by
  decide +kernel

theorem shape_3048 : search 186 [2015584] 5 2810 9 25 5 9 [9] =
    (((((search 185 [2015584] 6 2810 9 25 5 9 [9] ++ search 185 [2015584] 6 10586 8 24 5 9 [8]) ++ search 185 [2015584] 6 18362 7 21 5 9 [7]) ++ search 185 [2015584] 6 26138 6 16 5 9 [6]) ++ search 185 [2015584] 6 33914 5 9 5 9 [5]) ++ search 185 [2015584] 6 41690 4 0 5 9 [4]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3048]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3048_0, step_3048_1, step_3048_2, step_3048_3, step_3048_4, step_3048_5]

theorem empty_3048 : search 186 [2015584] 5 2810 9 25 5 9 [9] = [] := by
  rw [shape_3048]
  rw [leaf_3049, empty_3050, empty_3196, leaf_3478, empty_3479, leaf_3625]
  rfl
