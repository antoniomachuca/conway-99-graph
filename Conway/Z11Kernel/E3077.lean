import Conway.Z11Kernel
import Conway.Z11Kernel.L3078
import Conway.Z11Kernel.L3079
import Conway.Z11Kernel.E3080

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3077 : rowOpen [2015584, 7382234] 7 119882 2 4 [2, 4] = true := by
  decide +kernel

theorem step_3077_0 : step 0 [2015584, 7382234] 7 119882 2 4 5 [2, 4] = some (8, 119882, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3077_1 : step 1 [2015584, 7382234] 7 119882 2 4 5 [2, 4] = some (8, 399818, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_3077_2 : step 2 [2015584, 7382234] 7 119882 2 4 5 [2, 4] = some (8, 679754, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3077_3 : step 3 [2015584, 7382234] 7 119882 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3077_4 : step 4 [2015584, 7382234] 7 119882 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3077_5 : step 5 [2015584, 7382234] 7 119882 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_3077 : search 176 [2015584, 7382234] 7 119882 2 4 5 9 [2, 4] =
    (((((search 175 [2015584, 7382234] 8 119882 2 4 5 9 [2, 4] ++ search 175 [2015584, 7382234] 8 399818 1 3 5 9 [1, 2]) ++ search 175 [2015584, 7382234] 8 679754 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3077]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3077_0, step_3077_1, step_3077_2, step_3077_3, step_3077_4, step_3077_5]

theorem empty_3077 : search 176 [2015584, 7382234] 7 119882 2 4 5 9 [2, 4] = [] := by
  rw [shape_3077]
  rw [leaf_3078, leaf_3079, empty_3080]
  rfl
