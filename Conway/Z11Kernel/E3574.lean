import Conway.Z11Kernel
import Conway.Z11Kernel.L3575
import Conway.Z11Kernel.L3576
import Conway.Z11Kernel.L3577
import Conway.Z11Kernel.L3578
import Conway.Z11Kernel.L3579

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3574 : rowOpen [2015584, 3766394] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_3574_0 : step 0 [2015584, 3766394] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_3574_1 : step 1 [2015584, 3766394] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 17]) := by
  decide +kernel

theorem step_3574_2 : step 2 [2015584, 3766394] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 16]) := by
  decide +kernel

theorem step_3574_3 : step 3 [2015584, 3766394] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 15]) := by
  decide +kernel

theorem step_3574_4 : step 4 [2015584, 3766394] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 14]) := by
  decide +kernel

theorem step_3574_5 : step 5 [2015584, 3766394] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_3574 : search 180 [2015584, 3766394] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 3766394] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 3766394] 4 290 9 23 5 9 [7, 17]) ++ search 179 [2015584, 3766394] 4 506 8 20 5 9 [6, 16]) ++ search 179 [2015584, 3766394] 4 722 7 15 5 9 [5, 15]) ++ search 179 [2015584, 3766394] 4 938 6 8 5 9 [4, 14]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3574]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3574_0, step_3574_1, step_3574_2, step_3574_3, step_3574_4, step_3574_5]

theorem empty_3574 : search 180 [2015584, 3766394] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_3574]
  rw [leaf_3575, leaf_3576, leaf_3577, leaf_3578, leaf_3579]
  rfl
