import Conway.Z11Kernel
import Conway.Z11Kernel.L4292
import Conway.Z11Kernel.E4293
import Conway.Z11Kernel.L4306

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4291 : rowOpen [2015584, 4354994] 7 67826 3 5 [3, 7] = true := by
  decide +kernel

theorem step_4291_0 : step 0 [2015584, 4354994] 7 67826 3 5 5 [3, 7] = some (8, 67826, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_4291_1 : step 1 [2015584, 4354994] 7 67826 3 5 5 [3, 7] = some (8, 347762, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4291_2 : step 2 [2015584, 4354994] 7 67826 3 5 5 [3, 7] = some (8, 627698, 1, 1, 5, [1, 1]) := by
  decide +kernel

theorem step_4291_3 : step 3 [2015584, 4354994] 7 67826 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_4291_4 : step 4 [2015584, 4354994] 7 67826 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_4291_5 : step 5 [2015584, 4354994] 7 67826 3 5 5 [3, 7] = none := by
  decide +kernel

theorem shape_4291 : search 176 [2015584, 4354994] 7 67826 3 5 5 9 [3, 7] =
    (((((search 175 [2015584, 4354994] 8 67826 3 5 5 9 [3, 7] ++ search 175 [2015584, 4354994] 8 347762 2 4 5 9 [2, 4]) ++ search 175 [2015584, 4354994] 8 627698 1 1 5 9 [1, 1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4291]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4291_0, step_4291_1, step_4291_2, step_4291_3, step_4291_4, step_4291_5]

theorem empty_4291 : search 176 [2015584, 4354994] 7 67826 3 5 5 9 [3, 7] = [] := by
  rw [shape_4291]
  rw [leaf_4292, empty_4293, leaf_4306]
  rfl
