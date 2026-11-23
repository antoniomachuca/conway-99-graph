import Conway.Z11Kernel
import Conway.Z11Kernel.L4141
import Conway.Z11Kernel.L4142
import Conway.Z11Kernel.E4143
import Conway.Z11Kernel.L4161
import Conway.Z11Kernel.L4162

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4140 : rowOpen [2015584, 2353754] 6 16202 7 17 [7, 11] = true := by
  decide +kernel

theorem step_4140_0 : step 0 [2015584, 2353754] 6 16202 7 17 5 [7, 11] = some (7, 16202, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_4140_1 : step 1 [2015584, 2353754] 6 16202 7 17 5 [7, 11] = some (7, 62858, 6, 16, 5, [6, 9]) := by
  decide +kernel

theorem step_4140_2 : step 2 [2015584, 2353754] 6 16202 7 17 5 [7, 11] = some (7, 109514, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_4140_3 : step 3 [2015584, 2353754] 6 16202 7 17 5 [7, 11] = some (7, 156170, 4, 8, 5, [4, 5]) := by
  decide +kernel

theorem step_4140_4 : step 4 [2015584, 2353754] 6 16202 7 17 5 [7, 11] = some (7, 202826, 3, 1, 5, [3, 3]) := by
  decide +kernel

theorem step_4140_5 : step 5 [2015584, 2353754] 6 16202 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_4140 : search 177 [2015584, 2353754] 6 16202 7 17 5 9 [7, 11] =
    (((((search 176 [2015584, 2353754] 7 16202 7 17 5 9 [7, 11] ++ search 176 [2015584, 2353754] 7 62858 6 16 5 9 [6, 9]) ++ search 176 [2015584, 2353754] 7 109514 5 13 5 9 [5, 7]) ++ search 176 [2015584, 2353754] 7 156170 4 8 5 9 [4, 5]) ++ search 176 [2015584, 2353754] 7 202826 3 1 5 9 [3, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4140]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4140_0, step_4140_1, step_4140_2, step_4140_3, step_4140_4, step_4140_5]

theorem empty_4140 : search 177 [2015584, 2353754] 6 16202 7 17 5 9 [7, 11] = [] := by
  rw [shape_4140]
  rw [leaf_4141, leaf_4142, empty_4143, leaf_4161, leaf_4162]
  rfl
