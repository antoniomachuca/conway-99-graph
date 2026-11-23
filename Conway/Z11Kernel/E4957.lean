import Conway.Z11Kernel
import Conway.Z11Kernel.L4958
import Conway.Z11Kernel.L4959
import Conway.Z11Kernel.L4960
import Conway.Z11Kernel.E4961

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4957 : rowOpen [2015584, 3765314] 7 97634 5 13 [5, 7] = true := by
  decide +kernel

theorem step_4957_0 : step 0 [2015584, 3765314] 7 97634 5 13 5 [5, 7] = some (8, 97634, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_4957_1 : step 1 [2015584, 3765314] 7 97634 5 13 5 [5, 7] = some (8, 377570, 4, 12, 5, [4, 6]) := by
  decide +kernel

theorem step_4957_2 : step 2 [2015584, 3765314] 7 97634 5 13 5 [5, 7] = some (8, 657506, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_4957_3 : step 3 [2015584, 3765314] 7 97634 5 13 5 [5, 7] = some (8, 937442, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4957_4 : step 4 [2015584, 3765314] 7 97634 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_4957_5 : step 5 [2015584, 3765314] 7 97634 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_4957 : search 176 [2015584, 3765314] 7 97634 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 3765314] 8 97634 5 13 5 9 [5, 7] ++ search 175 [2015584, 3765314] 8 377570 4 12 5 9 [4, 6]) ++ search 175 [2015584, 3765314] 8 657506 3 9 5 9 [3, 5]) ++ search 175 [2015584, 3765314] 8 937442 2 4 5 9 [2, 4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4957]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4957_0, step_4957_1, step_4957_2, step_4957_3, step_4957_4, step_4957_5]

theorem empty_4957 : search 176 [2015584, 3765314] 7 97634 5 13 5 9 [5, 7] = [] := by
  rw [shape_4957]
  rw [leaf_4958, leaf_4959, leaf_4960, empty_4961]
  rfl
