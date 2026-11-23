import Conway.Z11Kernel
import Conway.Z11Kernel.L4437
import Conway.Z11Kernel.E4438
import Conway.Z11Kernel.L4454
import Conway.Z11Kernel.L4455

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4436 : rowOpen [2015584, 4082834] 6 13394 5 9 [5, 11] = true := by
  decide +kernel

theorem step_4436_0 : step 0 [2015584, 4082834] 6 13394 5 9 5 [5, 11] = some (7, 13394, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_4436_1 : step 1 [2015584, 4082834] 6 13394 5 9 5 [5, 11] = some (7, 60050, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_4436_2 : step 2 [2015584, 4082834] 6 13394 5 9 5 [5, 11] = some (7, 106706, 3, 5, 5, [3, 5]) := by
  decide +kernel

theorem step_4436_3 : step 3 [2015584, 4082834] 6 13394 5 9 5 [5, 11] = some (7, 153362, 2, 0, 5, [2, 2]) := by
  decide +kernel

theorem step_4436_4 : step 4 [2015584, 4082834] 6 13394 5 9 5 [5, 11] = none := by
  decide +kernel

theorem step_4436_5 : step 5 [2015584, 4082834] 6 13394 5 9 5 [5, 11] = none := by
  decide +kernel

theorem shape_4436 : search 177 [2015584, 4082834] 6 13394 5 9 5 9 [5, 11] =
    (((((search 176 [2015584, 4082834] 7 13394 5 9 5 9 [5, 11] ++ search 176 [2015584, 4082834] 7 60050 4 8 5 9 [4, 8]) ++ search 176 [2015584, 4082834] 7 106706 3 5 5 9 [3, 5]) ++ search 176 [2015584, 4082834] 7 153362 2 0 5 9 [2, 2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4436]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4436_0, step_4436_1, step_4436_2, step_4436_3, step_4436_4, step_4436_5]

theorem empty_4436 : search 177 [2015584, 4082834] 6 13394 5 9 5 9 [5, 11] = [] := by
  rw [shape_4436]
  rw [leaf_4437, empty_4438, leaf_4454, leaf_4455]
  rfl
