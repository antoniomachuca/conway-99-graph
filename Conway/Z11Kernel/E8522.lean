import Conway.Z11Kernel
import Conway.Z11Kernel.L8523
import Conway.Z11Kernel.E8524
import Conway.Z11Kernel.L8529

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8522 : rowOpen [2015584, 2034074, 6027914] 3 55 9 23 [9, 17, 19] = true := by
  decide +kernel

theorem step_8522_0 : step 0 [2015584, 2034074, 6027914] 3 55 9 23 5 [9, 17, 19] = some (4, 55, 9, 23, 5, [9, 17, 19]) := by
  decide +kernel

theorem step_8522_1 : step 1 [2015584, 2034074, 6027914] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem step_8522_2 : step 2 [2015584, 2034074, 6027914] 3 55 9 23 5 [9, 17, 19] = some (4, 487, 7, 17, 5, [7, 11, 17]) := by
  decide +kernel

theorem step_8522_3 : step 3 [2015584, 2034074, 6027914] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem step_8522_4 : step 4 [2015584, 2034074, 6027914] 3 55 9 23 5 [9, 17, 19] = some (4, 919, 5, 3, 5, [5, 5, 15]) := by
  decide +kernel

theorem step_8522_5 : step 5 [2015584, 2034074, 6027914] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem shape_8522 : search 173 [2015584, 2034074, 6027914] 3 55 9 23 5 9 [9, 17, 19] =
    (((((search 172 [2015584, 2034074, 6027914] 4 55 9 23 5 9 [9, 17, 19] ++ []) ++ search 172 [2015584, 2034074, 6027914] 4 487 7 17 5 9 [7, 11, 17]) ++ []) ++ search 172 [2015584, 2034074, 6027914] 4 919 5 3 5 9 [5, 5, 15]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8522]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8522_0, step_8522_1, step_8522_2, step_8522_3, step_8522_4, step_8522_5]

theorem empty_8522 : search 173 [2015584, 2034074, 6027914] 3 55 9 23 5 9 [9, 17, 19] = [] := by
  rw [shape_8522]
  rw [leaf_8523, empty_8524, leaf_8529]
  rfl
