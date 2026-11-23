import Conway.Z11Kernel
import Conway.Z11Kernel.L8270
import Conway.Z11Kernel.L8271
import Conway.Z11Kernel.L8272
import Conway.Z11Kernel.E8273
import Conway.Z11Kernel.L8294

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8269 : rowOpen [2015584, 2578394] 6 24842 7 19 [7, 9] = true := by
  decide +kernel

theorem step_8269_0 : step 0 [2015584, 2578394] 6 24842 7 19 5 [7, 9] = some (7, 24842, 7, 19, 5, [7, 9]) := by
  decide +kernel

theorem step_8269_1 : step 1 [2015584, 2578394] 6 24842 7 19 5 [7, 9] = some (7, 71498, 6, 18, 5, [6, 8]) := by
  decide +kernel

theorem step_8269_2 : step 2 [2015584, 2578394] 6 24842 7 19 5 [7, 9] = some (7, 118154, 5, 15, 5, [5, 7]) := by
  decide +kernel

theorem step_8269_3 : step 3 [2015584, 2578394] 6 24842 7 19 5 [7, 9] = some (7, 164810, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_8269_4 : step 4 [2015584, 2578394] 6 24842 7 19 5 [7, 9] = some (7, 211466, 3, 3, 5, [3, 5]) := by
  decide +kernel

theorem step_8269_5 : step 5 [2015584, 2578394] 6 24842 7 19 5 [7, 9] = none := by
  decide +kernel

theorem shape_8269 : search 177 [2015584, 2578394] 6 24842 7 19 5 9 [7, 9] =
    (((((search 176 [2015584, 2578394] 7 24842 7 19 5 9 [7, 9] ++ search 176 [2015584, 2578394] 7 71498 6 18 5 9 [6, 8]) ++ search 176 [2015584, 2578394] 7 118154 5 15 5 9 [5, 7]) ++ search 176 [2015584, 2578394] 7 164810 4 10 5 9 [4, 6]) ++ search 176 [2015584, 2578394] 7 211466 3 3 5 9 [3, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8269]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8269_0, step_8269_1, step_8269_2, step_8269_3, step_8269_4, step_8269_5]

theorem empty_8269 : search 177 [2015584, 2578394] 6 24842 7 19 5 9 [7, 9] = [] := by
  rw [shape_8269]
  rw [leaf_8270, leaf_8271, leaf_8272, empty_8273, leaf_8294]
  rfl
