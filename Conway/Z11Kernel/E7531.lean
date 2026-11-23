import Conway.Z11Kernel
import Conway.Z11Kernel.E7532
import Conway.Z11Kernel.L7692
import Conway.Z11Kernel.E7693
import Conway.Z11Kernel.E7991
import Conway.Z11Kernel.L8137

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7531 : rowOpen [2015584] 5 3242 7 17 [7] = true := by
  decide +kernel

theorem step_7531_0 : step 0 [2015584] 5 3242 7 17 5 [7] = some (6, 3242, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_7531_1 : step 1 [2015584] 5 3242 7 17 5 [7] = some (6, 11018, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_7531_2 : step 2 [2015584] 5 3242 7 17 5 [7] = some (6, 18794, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_7531_3 : step 3 [2015584] 5 3242 7 17 5 [7] = some (6, 26570, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_7531_4 : step 4 [2015584] 5 3242 7 17 5 [7] = some (6, 34346, 3, 1, 5, [3]) := by
  decide +kernel

theorem step_7531_5 : step 5 [2015584] 5 3242 7 17 5 [7] = none := by
  decide +kernel

theorem shape_7531 : search 186 [2015584] 5 3242 7 17 5 9 [7] =
    (((((search 185 [2015584] 6 3242 7 17 5 9 [7] ++ search 185 [2015584] 6 11018 6 16 5 9 [6]) ++ search 185 [2015584] 6 18794 5 13 5 9 [5]) ++ search 185 [2015584] 6 26570 4 8 5 9 [4]) ++ search 185 [2015584] 6 34346 3 1 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7531]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7531_0, step_7531_1, step_7531_2, step_7531_3, step_7531_4, step_7531_5]

theorem empty_7531 : search 186 [2015584] 5 3242 7 17 5 9 [7] = [] := by
  rw [shape_7531]
  rw [empty_7532, leaf_7692, empty_7693, empty_7991, leaf_8137]
  rfl
