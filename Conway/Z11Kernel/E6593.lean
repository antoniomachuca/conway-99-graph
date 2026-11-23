import Conway.Z11Kernel
import Conway.Z11Kernel.L6594
import Conway.Z11Kernel.L6595
import Conway.Z11Kernel.L6596
import Conway.Z11Kernel.L6597
import Conway.Z11Kernel.L6598

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6593 : rowOpen [2015584, 3946754] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_6593_0 : step 0 [2015584, 3946754] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_6593_1 : step 1 [2015584, 3946754] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 16]) := by
  decide +kernel

theorem step_6593_2 : step 2 [2015584, 3946754] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 14]) := by
  decide +kernel

theorem step_6593_3 : step 3 [2015584, 3946754] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 12]) := by
  decide +kernel

theorem step_6593_4 : step 4 [2015584, 3946754] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 10]) := by
  decide +kernel

theorem step_6593_5 : step 5 [2015584, 3946754] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_6593 : search 180 [2015584, 3946754] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 3946754] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 3946754] 4 290 9 23 5 9 [7, 16]) ++ search 179 [2015584, 3946754] 4 506 8 20 5 9 [6, 14]) ++ search 179 [2015584, 3946754] 4 722 7 15 5 9 [5, 12]) ++ search 179 [2015584, 3946754] 4 938 6 8 5 9 [4, 10]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6593]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6593_0, step_6593_1, step_6593_2, step_6593_3, step_6593_4, step_6593_5]

theorem empty_6593 : search 180 [2015584, 3946754] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_6593]
  rw [leaf_6594, leaf_6595, leaf_6596, leaf_6597, leaf_6598]
  rfl
