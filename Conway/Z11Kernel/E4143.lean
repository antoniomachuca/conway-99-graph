import Conway.Z11Kernel
import Conway.Z11Kernel.L4144
import Conway.Z11Kernel.L4145
import Conway.Z11Kernel.E4146
import Conway.Z11Kernel.L4160

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4143 : rowOpen [2015584, 2353754] 7 109514 5 13 [5, 7] = true := by
  decide +kernel

theorem step_4143_0 : step 0 [2015584, 2353754] 7 109514 5 13 5 [5, 7] = some (8, 109514, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_4143_1 : step 1 [2015584, 2353754] 7 109514 5 13 5 [5, 7] = some (8, 389450, 4, 12, 5, [4, 5]) := by
  decide +kernel

theorem step_4143_2 : step 2 [2015584, 2353754] 7 109514 5 13 5 [5, 7] = some (8, 669386, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_4143_3 : step 3 [2015584, 2353754] 7 109514 5 13 5 [5, 7] = some (8, 949322, 2, 4, 5, [2, 1]) := by
  decide +kernel

theorem step_4143_4 : step 4 [2015584, 2353754] 7 109514 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_4143_5 : step 5 [2015584, 2353754] 7 109514 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_4143 : search 176 [2015584, 2353754] 7 109514 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 2353754] 8 109514 5 13 5 9 [5, 7] ++ search 175 [2015584, 2353754] 8 389450 4 12 5 9 [4, 5]) ++ search 175 [2015584, 2353754] 8 669386 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2353754] 8 949322 2 4 5 9 [2, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4143]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4143_0, step_4143_1, step_4143_2, step_4143_3, step_4143_4, step_4143_5]

theorem empty_4143 : search 176 [2015584, 2353754] 7 109514 5 13 5 9 [5, 7] = [] := by
  rw [shape_4143]
  rw [leaf_4144, leaf_4145, empty_4146, leaf_4160]
  rfl
