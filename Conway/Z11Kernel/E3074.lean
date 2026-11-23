import Conway.Z11Kernel
import Conway.Z11Kernel.L3075
import Conway.Z11Kernel.L3076
import Conway.Z11Kernel.E3077

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3074 : rowOpen [2015584, 7382234] 6 26570 4 8 [4, 8] = true := by
  decide +kernel

theorem step_3074_0 : step 0 [2015584, 7382234] 6 26570 4 8 5 [4, 8] = some (7, 26570, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_3074_1 : step 1 [2015584, 7382234] 6 26570 4 8 5 [4, 8] = some (7, 73226, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_3074_2 : step 2 [2015584, 7382234] 6 26570 4 8 5 [4, 8] = some (7, 119882, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3074_3 : step 3 [2015584, 7382234] 6 26570 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_3074_4 : step 4 [2015584, 7382234] 6 26570 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_3074_5 : step 5 [2015584, 7382234] 6 26570 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_3074 : search 177 [2015584, 7382234] 6 26570 4 8 5 9 [4, 8] =
    (((((search 176 [2015584, 7382234] 7 26570 4 8 5 9 [4, 8] ++ search 176 [2015584, 7382234] 7 73226 3 7 5 9 [3, 6]) ++ search 176 [2015584, 7382234] 7 119882 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3074]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3074_0, step_3074_1, step_3074_2, step_3074_3, step_3074_4, step_3074_5]

theorem empty_3074 : search 177 [2015584, 7382234] 6 26570 4 8 5 9 [4, 8] = [] := by
  rw [shape_3074]
  rw [leaf_3075, leaf_3076, empty_3077]
  rfl
