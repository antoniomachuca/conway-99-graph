import Conway.Z11Kernel
import Conway.Z11Kernel.L2792
import Conway.Z11Kernel.L2793
import Conway.Z11Kernel.L2794
import Conway.Z11Kernel.E2795
import Conway.Z11Kernel.L2818

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2791 : rowOpen [2015584, 4122794] 4 650 9 21 [9, 15] = true := by
  decide +kernel

theorem step_2791_0 : step 0 [2015584, 4122794] 4 650 9 21 5 [9, 15] = some (5, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_2791_1 : step 1 [2015584, 4122794] 4 650 9 21 5 [9, 15] = some (5, 1946, 8, 20, 5, [8, 14]) := by
  decide +kernel

theorem step_2791_2 : step 2 [2015584, 4122794] 4 650 9 21 5 [9, 15] = some (5, 3242, 7, 17, 5, [7, 13]) := by
  decide +kernel

theorem step_2791_3 : step 3 [2015584, 4122794] 4 650 9 21 5 [9, 15] = some (5, 4538, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_2791_4 : step 4 [2015584, 4122794] 4 650 9 21 5 [9, 15] = some (5, 5834, 5, 5, 5, [5, 11]) := by
  decide +kernel

theorem step_2791_5 : step 5 [2015584, 4122794] 4 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem shape_2791 : search 179 [2015584, 4122794] 4 650 9 21 5 9 [9, 15] =
    (((((search 178 [2015584, 4122794] 5 650 9 21 5 9 [9, 15] ++ search 178 [2015584, 4122794] 5 1946 8 20 5 9 [8, 14]) ++ search 178 [2015584, 4122794] 5 3242 7 17 5 9 [7, 13]) ++ search 178 [2015584, 4122794] 5 4538 6 12 5 9 [6, 12]) ++ search 178 [2015584, 4122794] 5 5834 5 5 5 9 [5, 11]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2791]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2791_0, step_2791_1, step_2791_2, step_2791_3, step_2791_4, step_2791_5]

theorem empty_2791 : search 179 [2015584, 4122794] 4 650 9 21 5 9 [9, 15] = [] := by
  rw [shape_2791]
  rw [leaf_2792, leaf_2793, leaf_2794, empty_2795, leaf_2818]
  rfl
