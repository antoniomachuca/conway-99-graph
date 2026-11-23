import Conway.Z11Kernel
import Conway.Z11Kernel.L3873
import Conway.Z11Kernel.L3874
import Conway.Z11Kernel.L3875
import Conway.Z11Kernel.E3876
import Conway.Z11Kernel.L3898

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3872 : rowOpen [2015584, 2593514] 6 9722 7 19 [7, 9] = true := by
  decide +kernel

theorem step_3872_0 : step 0 [2015584, 2593514] 6 9722 7 19 5 [7, 9] = some (7, 9722, 7, 19, 5, [7, 9]) := by
  decide +kernel

theorem step_3872_1 : step 1 [2015584, 2593514] 6 9722 7 19 5 [7, 9] = some (7, 56378, 6, 18, 5, [6, 8]) := by
  decide +kernel

theorem step_3872_2 : step 2 [2015584, 2593514] 6 9722 7 19 5 [7, 9] = some (7, 103034, 5, 15, 5, [5, 7]) := by
  decide +kernel

theorem step_3872_3 : step 3 [2015584, 2593514] 6 9722 7 19 5 [7, 9] = some (7, 149690, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_3872_4 : step 4 [2015584, 2593514] 6 9722 7 19 5 [7, 9] = some (7, 196346, 3, 3, 5, [3, 5]) := by
  decide +kernel

theorem step_3872_5 : step 5 [2015584, 2593514] 6 9722 7 19 5 [7, 9] = none := by
  decide +kernel

theorem shape_3872 : search 177 [2015584, 2593514] 6 9722 7 19 5 9 [7, 9] =
    (((((search 176 [2015584, 2593514] 7 9722 7 19 5 9 [7, 9] ++ search 176 [2015584, 2593514] 7 56378 6 18 5 9 [6, 8]) ++ search 176 [2015584, 2593514] 7 103034 5 15 5 9 [5, 7]) ++ search 176 [2015584, 2593514] 7 149690 4 10 5 9 [4, 6]) ++ search 176 [2015584, 2593514] 7 196346 3 3 5 9 [3, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3872]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3872_0, step_3872_1, step_3872_2, step_3872_3, step_3872_4, step_3872_5]

theorem empty_3872 : search 177 [2015584, 2593514] 6 9722 7 19 5 9 [7, 9] = [] := by
  rw [shape_3872]
  rw [leaf_3873, leaf_3874, leaf_3875, empty_3876, leaf_3898]
  rfl
