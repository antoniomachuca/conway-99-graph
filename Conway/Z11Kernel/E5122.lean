import Conway.Z11Kernel
import Conway.Z11Kernel.L5123
import Conway.Z11Kernel.L5124
import Conway.Z11Kernel.L5125
import Conway.Z11Kernel.L5126
import Conway.Z11Kernel.L5127

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5122 : rowOpen [2015584, 5741714] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_5122_0 : step 0 [2015584, 5741714] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_5122_1 : step 1 [2015584, 5741714] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 16]) := by
  decide +kernel

theorem step_5122_2 : step 2 [2015584, 5741714] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 14]) := by
  decide +kernel

theorem step_5122_3 : step 3 [2015584, 5741714] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 12]) := by
  decide +kernel

theorem step_5122_4 : step 4 [2015584, 5741714] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 10]) := by
  decide +kernel

theorem step_5122_5 : step 5 [2015584, 5741714] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_5122 : search 180 [2015584, 5741714] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 5741714] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 5741714] 4 290 9 23 5 9 [7, 16]) ++ search 179 [2015584, 5741714] 4 506 8 20 5 9 [6, 14]) ++ search 179 [2015584, 5741714] 4 722 7 15 5 9 [5, 12]) ++ search 179 [2015584, 5741714] 4 938 6 8 5 9 [4, 10]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5122]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5122_0, step_5122_1, step_5122_2, step_5122_3, step_5122_4, step_5122_5]

theorem empty_5122 : search 180 [2015584, 5741714] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_5122]
  rw [leaf_5123, leaf_5124, leaf_5125, leaf_5126, leaf_5127]
  rfl
