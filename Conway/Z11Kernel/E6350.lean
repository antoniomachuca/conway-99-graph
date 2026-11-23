import Conway.Z11Kernel
import Conway.Z11Kernel.L6351
import Conway.Z11Kernel.E6352
import Conway.Z11Kernel.L6366

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6350 : rowOpen [2015584, 4218914] 7 203906 3 5 [3, 7] = true := by
  decide +kernel

theorem step_6350_0 : step 0 [2015584, 4218914] 7 203906 3 5 5 [3, 7] = some (8, 203906, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_6350_1 : step 1 [2015584, 4218914] 7 203906 3 5 5 [3, 7] = some (8, 483842, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6350_2 : step 2 [2015584, 4218914] 7 203906 3 5 5 [3, 7] = some (8, 763778, 1, 1, 5, [1, 1]) := by
  decide +kernel

theorem step_6350_3 : step 3 [2015584, 4218914] 7 203906 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_6350_4 : step 4 [2015584, 4218914] 7 203906 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_6350_5 : step 5 [2015584, 4218914] 7 203906 3 5 5 [3, 7] = none := by
  decide +kernel

theorem shape_6350 : search 176 [2015584, 4218914] 7 203906 3 5 5 9 [3, 7] =
    (((((search 175 [2015584, 4218914] 8 203906 3 5 5 9 [3, 7] ++ search 175 [2015584, 4218914] 8 483842 2 4 5 9 [2, 4]) ++ search 175 [2015584, 4218914] 8 763778 1 1 5 9 [1, 1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6350]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6350_0, step_6350_1, step_6350_2, step_6350_3, step_6350_4, step_6350_5]

theorem empty_6350 : search 176 [2015584, 4218914] 7 203906 3 5 5 9 [3, 7] = [] := by
  rw [shape_6350]
  rw [leaf_6351, empty_6352, leaf_6366]
  rfl
