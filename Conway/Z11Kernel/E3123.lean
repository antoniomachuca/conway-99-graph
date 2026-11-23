import Conway.Z11Kernel
import Conway.Z11Kernel.E3124
import Conway.Z11Kernel.L3130
import Conway.Z11Kernel.L3131

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3123 : rowOpen [2015584, 4582874, 3479114] 3 115 9 23 [9, 19, 17] = true := by
  decide +kernel

theorem step_3123_0 : step 0 [2015584, 4582874, 3479114] 3 115 9 23 5 [9, 19, 17] = some (4, 115, 9, 23, 5, [9, 19, 17]) := by
  decide +kernel

theorem step_3123_1 : step 1 [2015584, 4582874, 3479114] 3 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem step_3123_2 : step 2 [2015584, 4582874, 3479114] 3 115 9 23 5 [9, 19, 17] = some (4, 547, 7, 17, 5, [7, 17, 11]) := by
  decide +kernel

theorem step_3123_3 : step 3 [2015584, 4582874, 3479114] 3 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem step_3123_4 : step 4 [2015584, 4582874, 3479114] 3 115 9 23 5 [9, 19, 17] = some (4, 979, 5, 3, 5, [5, 15, 5]) := by
  decide +kernel

theorem step_3123_5 : step 5 [2015584, 4582874, 3479114] 3 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem shape_3123 : search 173 [2015584, 4582874, 3479114] 3 115 9 23 5 9 [9, 19, 17] =
    (((((search 172 [2015584, 4582874, 3479114] 4 115 9 23 5 9 [9, 19, 17] ++ []) ++ search 172 [2015584, 4582874, 3479114] 4 547 7 17 5 9 [7, 17, 11]) ++ []) ++ search 172 [2015584, 4582874, 3479114] 4 979 5 3 5 9 [5, 15, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3123]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3123_0, step_3123_1, step_3123_2, step_3123_3, step_3123_4, step_3123_5]

theorem empty_3123 : search 173 [2015584, 4582874, 3479114] 3 115 9 23 5 9 [9, 19, 17] = [] := by
  rw [shape_3123]
  rw [empty_3124, leaf_3130, leaf_3131]
  rfl
