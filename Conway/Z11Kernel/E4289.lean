import Conway.Z11Kernel
import Conway.Z11Kernel.L4290
import Conway.Z11Kernel.E4291
import Conway.Z11Kernel.L4307

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4289 : rowOpen [2015584, 4354994] 6 21170 4 6 [4, 10] = true := by
  decide +kernel

theorem step_4289_0 : step 0 [2015584, 4354994] 6 21170 4 6 5 [4, 10] = some (7, 21170, 4, 6, 5, [4, 10]) := by
  decide +kernel

theorem step_4289_1 : step 1 [2015584, 4354994] 6 21170 4 6 5 [4, 10] = some (7, 67826, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_4289_2 : step 2 [2015584, 4354994] 6 21170 4 6 5 [4, 10] = some (7, 114482, 2, 2, 5, [2, 4]) := by
  decide +kernel

theorem step_4289_3 : step 3 [2015584, 4354994] 6 21170 4 6 5 [4, 10] = none := by
  decide +kernel

theorem step_4289_4 : step 4 [2015584, 4354994] 6 21170 4 6 5 [4, 10] = none := by
  decide +kernel

theorem step_4289_5 : step 5 [2015584, 4354994] 6 21170 4 6 5 [4, 10] = none := by
  decide +kernel

theorem shape_4289 : search 177 [2015584, 4354994] 6 21170 4 6 5 9 [4, 10] =
    (((((search 176 [2015584, 4354994] 7 21170 4 6 5 9 [4, 10] ++ search 176 [2015584, 4354994] 7 67826 3 5 5 9 [3, 7]) ++ search 176 [2015584, 4354994] 7 114482 2 2 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4289]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4289_0, step_4289_1, step_4289_2, step_4289_3, step_4289_4, step_4289_5]

theorem empty_4289 : search 177 [2015584, 4354994] 6 21170 4 6 5 9 [4, 10] = [] := by
  rw [shape_4289]
  rw [leaf_4290, empty_4291, leaf_4307]
  rfl
