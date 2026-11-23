import Conway.Z11Kernel
import Conway.Z11Kernel.L8334
import Conway.Z11Kernel.L8335
import Conway.Z11Kernel.L8336
import Conway.Z11Kernel.E8337

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8333 : rowOpen [2015584, 2111834] 8 911306 3 9 [3, 3] = true := by
  decide +kernel

theorem step_8333_0 : step 0 [2015584, 2111834] 8 911306 3 9 5 [3, 3] = some (9, 911306, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_8333_1 : step 1 [2015584, 2111834] 8 911306 3 9 5 [3, 3] = some (9, 2590922, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_8333_2 : step 2 [2015584, 2111834] 8 911306 3 9 5 [3, 3] = some (9, 4270538, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_8333_3 : step 3 [2015584, 2111834] 8 911306 3 9 5 [3, 3] = some (9, 5950154, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_8333_4 : step 4 [2015584, 2111834] 8 911306 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_8333_5 : step 5 [2015584, 2111834] 8 911306 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_8333 : search 175 [2015584, 2111834] 8 911306 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2111834] 9 911306 3 9 5 9 [3, 3] ++ search 174 [2015584, 2111834] 9 2590922 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2111834] 9 4270538 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2111834] 9 5950154 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8333]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8333_0, step_8333_1, step_8333_2, step_8333_3, step_8333_4, step_8333_5]

theorem empty_8333 : search 175 [2015584, 2111834] 8 911306 3 9 5 9 [3, 3] = [] := by
  rw [shape_8333]
  rw [leaf_8334, leaf_8335, leaf_8336, empty_8337]
  rfl
