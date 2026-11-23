import Conway.Z11Kernel
import Conway.Z11Kernel.L8197
import Conway.Z11Kernel.E8198
import Conway.Z11Kernel.L8312
import Conway.Z11Kernel.E8313

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8196 : rowOpen [2015584] 6 12314 5 11 [5] = true := by
  decide +kernel

theorem step_8196_0 : step 0 [2015584] 6 12314 5 11 5 [5] = some (7, 12314, 5, 11, 5, [5]) := by
  decide +kernel

theorem step_8196_1 : step 1 [2015584] 6 12314 5 11 5 [5] = some (7, 58970, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_8196_2 : step 2 [2015584] 6 12314 5 11 5 [5] = some (7, 105626, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_8196_3 : step 3 [2015584] 6 12314 5 11 5 [5] = some (7, 152282, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_8196_4 : step 4 [2015584] 6 12314 5 11 5 [5] = none := by
  decide +kernel

theorem step_8196_5 : step 5 [2015584] 6 12314 5 11 5 [5] = none := by
  decide +kernel

theorem shape_8196 : search 185 [2015584] 6 12314 5 11 5 9 [5] =
    (((((search 184 [2015584] 7 12314 5 11 5 9 [5] ++ search 184 [2015584] 7 58970 4 10 5 9 [4]) ++ search 184 [2015584] 7 105626 3 7 5 9 [3]) ++ search 184 [2015584] 7 152282 2 2 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8196]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8196_0, step_8196_1, step_8196_2, step_8196_3, step_8196_4, step_8196_5]

theorem empty_8196 : search 185 [2015584] 6 12314 5 11 5 9 [5] = [] := by
  rw [shape_8196]
  rw [leaf_8197, empty_8198, leaf_8312, empty_8313]
  rfl
