import Conway.Z11Kernel
import Conway.Z11Kernel.L7434
import Conway.Z11Kernel.L7435
import Conway.Z11Kernel.L7436
import Conway.Z11Kernel.E7437
import Conway.Z11Kernel.L7459

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7433 : rowOpen [2015584, 2591354] 6 11882 7 19 [7, 9] = true := by
  decide +kernel

theorem step_7433_0 : step 0 [2015584, 2591354] 6 11882 7 19 5 [7, 9] = some (7, 11882, 7, 19, 5, [7, 9]) := by
  decide +kernel

theorem step_7433_1 : step 1 [2015584, 2591354] 6 11882 7 19 5 [7, 9] = some (7, 58538, 6, 18, 5, [6, 8]) := by
  decide +kernel

theorem step_7433_2 : step 2 [2015584, 2591354] 6 11882 7 19 5 [7, 9] = some (7, 105194, 5, 15, 5, [5, 7]) := by
  decide +kernel

theorem step_7433_3 : step 3 [2015584, 2591354] 6 11882 7 19 5 [7, 9] = some (7, 151850, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_7433_4 : step 4 [2015584, 2591354] 6 11882 7 19 5 [7, 9] = some (7, 198506, 3, 3, 5, [3, 5]) := by
  decide +kernel

theorem step_7433_5 : step 5 [2015584, 2591354] 6 11882 7 19 5 [7, 9] = none := by
  decide +kernel

theorem shape_7433 : search 177 [2015584, 2591354] 6 11882 7 19 5 9 [7, 9] =
    (((((search 176 [2015584, 2591354] 7 11882 7 19 5 9 [7, 9] ++ search 176 [2015584, 2591354] 7 58538 6 18 5 9 [6, 8]) ++ search 176 [2015584, 2591354] 7 105194 5 15 5 9 [5, 7]) ++ search 176 [2015584, 2591354] 7 151850 4 10 5 9 [4, 6]) ++ search 176 [2015584, 2591354] 7 198506 3 3 5 9 [3, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7433]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7433_0, step_7433_1, step_7433_2, step_7433_3, step_7433_4, step_7433_5]

theorem empty_7433 : search 177 [2015584, 2591354] 6 11882 7 19 5 9 [7, 9] = [] := by
  rw [shape_7433]
  rw [leaf_7434, leaf_7435, leaf_7436, empty_7437, leaf_7459]
  rfl
