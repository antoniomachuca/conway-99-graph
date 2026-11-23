import Conway.Z11Kernel
import Conway.Z11Kernel.L8215
import Conway.Z11Kernel.L8216
import Conway.Z11Kernel.L8217
import Conway.Z11Kernel.E8218
import Conway.Z11Kernel.L8238

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8214 : rowOpen [2015584, 5377754] 6 24842 7 19 [7, 9] = true := by
  decide +kernel

theorem step_8214_0 : step 0 [2015584, 5377754] 6 24842 7 19 5 [7, 9] = some (7, 24842, 7, 19, 5, [7, 9]) := by
  decide +kernel

theorem step_8214_1 : step 1 [2015584, 5377754] 6 24842 7 19 5 [7, 9] = some (7, 71498, 6, 18, 5, [6, 8]) := by
  decide +kernel

theorem step_8214_2 : step 2 [2015584, 5377754] 6 24842 7 19 5 [7, 9] = some (7, 118154, 5, 15, 5, [5, 7]) := by
  decide +kernel

theorem step_8214_3 : step 3 [2015584, 5377754] 6 24842 7 19 5 [7, 9] = some (7, 164810, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_8214_4 : step 4 [2015584, 5377754] 6 24842 7 19 5 [7, 9] = some (7, 211466, 3, 3, 5, [3, 5]) := by
  decide +kernel

theorem step_8214_5 : step 5 [2015584, 5377754] 6 24842 7 19 5 [7, 9] = none := by
  decide +kernel

theorem shape_8214 : search 177 [2015584, 5377754] 6 24842 7 19 5 9 [7, 9] =
    (((((search 176 [2015584, 5377754] 7 24842 7 19 5 9 [7, 9] ++ search 176 [2015584, 5377754] 7 71498 6 18 5 9 [6, 8]) ++ search 176 [2015584, 5377754] 7 118154 5 15 5 9 [5, 7]) ++ search 176 [2015584, 5377754] 7 164810 4 10 5 9 [4, 6]) ++ search 176 [2015584, 5377754] 7 211466 3 3 5 9 [3, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8214]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8214_0, step_8214_1, step_8214_2, step_8214_3, step_8214_4, step_8214_5]

theorem empty_8214 : search 177 [2015584, 5377754] 6 24842 7 19 5 9 [7, 9] = [] := by
  rw [shape_8214]
  rw [leaf_8215, leaf_8216, leaf_8217, empty_8218, leaf_8238]
  rfl
