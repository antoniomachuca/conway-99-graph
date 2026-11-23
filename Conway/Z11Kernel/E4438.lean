import Conway.Z11Kernel
import Conway.Z11Kernel.L4439
import Conway.Z11Kernel.L4440
import Conway.Z11Kernel.E4441

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4438 : rowOpen [2015584, 4082834] 7 60050 4 8 [4, 8] = true := by
  decide +kernel

theorem step_4438_0 : step 0 [2015584, 4082834] 7 60050 4 8 5 [4, 8] = some (8, 60050, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_4438_1 : step 1 [2015584, 4082834] 7 60050 4 8 5 [4, 8] = some (8, 339986, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_4438_2 : step 2 [2015584, 4082834] 7 60050 4 8 5 [4, 8] = some (8, 619922, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4438_3 : step 3 [2015584, 4082834] 7 60050 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_4438_4 : step 4 [2015584, 4082834] 7 60050 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_4438_5 : step 5 [2015584, 4082834] 7 60050 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_4438 : search 176 [2015584, 4082834] 7 60050 4 8 5 9 [4, 8] =
    (((((search 175 [2015584, 4082834] 8 60050 4 8 5 9 [4, 8] ++ search 175 [2015584, 4082834] 8 339986 3 7 5 9 [3, 6]) ++ search 175 [2015584, 4082834] 8 619922 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4438]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4438_0, step_4438_1, step_4438_2, step_4438_3, step_4438_4, step_4438_5]

theorem empty_4438 : search 176 [2015584, 4082834] 7 60050 4 8 5 9 [4, 8] = [] := by
  rw [shape_4438]
  rw [leaf_4439, leaf_4440, empty_4441]
  rfl
