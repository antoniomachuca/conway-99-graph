import Conway.Z11Kernel
import Conway.Z11Kernel.L3071
import Conway.Z11Kernel.L3072
import Conway.Z11Kernel.L3073
import Conway.Z11Kernel.E3074
import Conway.Z11Kernel.L3086

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3070 : rowOpen [2015584, 7382234] 5 3242 7 17 [7, 11] = true := by
  decide +kernel

theorem step_3070_0 : step 0 [2015584, 7382234] 5 3242 7 17 5 [7, 11] = some (6, 3242, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_3070_1 : step 1 [2015584, 7382234] 5 3242 7 17 5 [7, 11] = some (6, 11018, 6, 16, 5, [6, 10]) := by
  decide +kernel

theorem step_3070_2 : step 2 [2015584, 7382234] 5 3242 7 17 5 [7, 11] = some (6, 18794, 5, 13, 5, [5, 9]) := by
  decide +kernel

theorem step_3070_3 : step 3 [2015584, 7382234] 5 3242 7 17 5 [7, 11] = some (6, 26570, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_3070_4 : step 4 [2015584, 7382234] 5 3242 7 17 5 [7, 11] = some (6, 34346, 3, 1, 5, [3, 7]) := by
  decide +kernel

theorem step_3070_5 : step 5 [2015584, 7382234] 5 3242 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_3070 : search 178 [2015584, 7382234] 5 3242 7 17 5 9 [7, 11] =
    (((((search 177 [2015584, 7382234] 6 3242 7 17 5 9 [7, 11] ++ search 177 [2015584, 7382234] 6 11018 6 16 5 9 [6, 10]) ++ search 177 [2015584, 7382234] 6 18794 5 13 5 9 [5, 9]) ++ search 177 [2015584, 7382234] 6 26570 4 8 5 9 [4, 8]) ++ search 177 [2015584, 7382234] 6 34346 3 1 5 9 [3, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3070]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3070_0, step_3070_1, step_3070_2, step_3070_3, step_3070_4, step_3070_5]

theorem empty_3070 : search 178 [2015584, 7382234] 5 3242 7 17 5 9 [7, 11] = [] := by
  rw [shape_3070]
  rw [leaf_3071, leaf_3072, leaf_3073, empty_3074, leaf_3086]
  rfl
