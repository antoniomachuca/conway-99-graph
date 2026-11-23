import Conway.Z11Kernel
import Conway.Z11Kernel.L3997
import Conway.Z11Kernel.L3998
import Conway.Z11Kernel.E3999

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3996 : rowOpen [2015584, 4025594] 8 677162 2 4 [2, 4] = true := by
  decide +kernel

theorem step_3996_0 : step 0 [2015584, 4025594] 8 677162 2 4 5 [2, 4] = some (9, 677162, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3996_1 : step 1 [2015584, 4025594] 8 677162 2 4 5 [2, 4] = some (9, 2356778, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_3996_2 : step 2 [2015584, 4025594] 8 677162 2 4 5 [2, 4] = some (9, 4036394, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3996_3 : step 3 [2015584, 4025594] 8 677162 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3996_4 : step 4 [2015584, 4025594] 8 677162 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3996_5 : step 5 [2015584, 4025594] 8 677162 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_3996 : search 175 [2015584, 4025594] 8 677162 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4025594] 9 677162 2 4 5 9 [2, 4] ++ search 174 [2015584, 4025594] 9 2356778 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4025594] 9 4036394 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3996]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3996_0, step_3996_1, step_3996_2, step_3996_3, step_3996_4, step_3996_5]

theorem empty_3996 : search 175 [2015584, 4025594] 8 677162 2 4 5 9 [2, 4] = [] := by
  rw [shape_3996]
  rw [leaf_3997, leaf_3998, empty_3999]
  rfl
