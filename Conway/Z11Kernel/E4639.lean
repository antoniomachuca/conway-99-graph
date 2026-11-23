import Conway.Z11Kernel
import Conway.Z11Kernel.L4640
import Conway.Z11Kernel.L4641
import Conway.Z11Kernel.L4642
import Conway.Z11Kernel.L4643

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4639 : rowOpen [2015584, 7342274] 6 19874 5 13 [5, 7] = true := by
  decide +kernel

theorem step_4639_0 : step 0 [2015584, 7342274] 6 19874 5 13 5 [5, 7] = some (7, 19874, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_4639_1 : step 1 [2015584, 7342274] 6 19874 5 13 5 [5, 7] = some (7, 66530, 4, 12, 5, [4, 6]) := by
  decide +kernel

theorem step_4639_2 : step 2 [2015584, 7342274] 6 19874 5 13 5 [5, 7] = some (7, 113186, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_4639_3 : step 3 [2015584, 7342274] 6 19874 5 13 5 [5, 7] = some (7, 159842, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4639_4 : step 4 [2015584, 7342274] 6 19874 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_4639_5 : step 5 [2015584, 7342274] 6 19874 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_4639 : search 177 [2015584, 7342274] 6 19874 5 13 5 9 [5, 7] =
    (((((search 176 [2015584, 7342274] 7 19874 5 13 5 9 [5, 7] ++ search 176 [2015584, 7342274] 7 66530 4 12 5 9 [4, 6]) ++ search 176 [2015584, 7342274] 7 113186 3 9 5 9 [3, 5]) ++ search 176 [2015584, 7342274] 7 159842 2 4 5 9 [2, 4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4639]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4639_0, step_4639_1, step_4639_2, step_4639_3, step_4639_4, step_4639_5]

theorem empty_4639 : search 177 [2015584, 7342274] 6 19874 5 13 5 9 [5, 7] = [] := by
  rw [shape_4639]
  rw [leaf_4640, leaf_4641, leaf_4642, leaf_4643]
  rfl
