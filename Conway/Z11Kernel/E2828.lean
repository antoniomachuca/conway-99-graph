import Conway.Z11Kernel
import Conway.Z11Kernel.L2829
import Conway.Z11Kernel.E2830
import Conway.Z11Kernel.L2885
import Conway.Z11Kernel.E2886
import Conway.Z11Kernel.L2992

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2828 : rowOpen [2015584] 6 24842 7 19 [7] = true := by
  decide +kernel

theorem step_2828_0 : step 0 [2015584] 6 24842 7 19 5 [7] = some (7, 24842, 7, 19, 5, [7]) := by
  decide +kernel

theorem step_2828_1 : step 1 [2015584] 6 24842 7 19 5 [7] = some (7, 71498, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_2828_2 : step 2 [2015584] 6 24842 7 19 5 [7] = some (7, 118154, 5, 15, 5, [5]) := by
  decide +kernel

theorem step_2828_3 : step 3 [2015584] 6 24842 7 19 5 [7] = some (7, 164810, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_2828_4 : step 4 [2015584] 6 24842 7 19 5 [7] = some (7, 211466, 3, 3, 5, [3]) := by
  decide +kernel

theorem step_2828_5 : step 5 [2015584] 6 24842 7 19 5 [7] = none := by
  decide +kernel

theorem shape_2828 : search 185 [2015584] 6 24842 7 19 5 9 [7] =
    (((((search 184 [2015584] 7 24842 7 19 5 9 [7] ++ search 184 [2015584] 7 71498 6 18 5 9 [6]) ++ search 184 [2015584] 7 118154 5 15 5 9 [5]) ++ search 184 [2015584] 7 164810 4 10 5 9 [4]) ++ search 184 [2015584] 7 211466 3 3 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2828]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2828_0, step_2828_1, step_2828_2, step_2828_3, step_2828_4, step_2828_5]

theorem empty_2828 : search 185 [2015584] 6 24842 7 19 5 9 [7] = [] := by
  rw [shape_2828]
  rw [leaf_2829, empty_2830, leaf_2885, empty_2886, leaf_2992]
  rfl
