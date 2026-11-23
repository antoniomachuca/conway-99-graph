import Conway.Z11Kernel
import Conway.Z11Kernel.L7802
import Conway.Z11Kernel.L7803
import Conway.Z11Kernel.L7804
import Conway.Z11Kernel.E7805

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7801 : rowOpen [2015584] 8 112106 3 9 [3] = true := by
  decide +kernel

theorem step_7801_0 : step 0 [2015584] 8 112106 3 9 5 [3] = some (9, 112106, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_7801_1 : step 1 [2015584] 8 112106 3 9 5 [3] = some (9, 1791722, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_7801_2 : step 2 [2015584] 8 112106 3 9 5 [3] = some (9, 3471338, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_7801_3 : step 3 [2015584] 8 112106 3 9 5 [3] = some (9, 5150954, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_7801_4 : step 4 [2015584] 8 112106 3 9 5 [3] = none := by
  decide +kernel

theorem step_7801_5 : step 5 [2015584] 8 112106 3 9 5 [3] = none := by
  decide +kernel

theorem shape_7801 : search 183 [2015584] 8 112106 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 112106 3 9 5 9 [3] ++ search 182 [2015584] 9 1791722 2 8 5 9 [2]) ++ search 182 [2015584] 9 3471338 1 5 5 9 [1]) ++ search 182 [2015584] 9 5150954 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7801]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7801_0, step_7801_1, step_7801_2, step_7801_3, step_7801_4, step_7801_5]

theorem empty_7801 : search 183 [2015584] 8 112106 3 9 5 9 [3] = [] := by
  rw [shape_7801]
  rw [leaf_7802, leaf_7803, leaf_7804, empty_7805]
  rfl
