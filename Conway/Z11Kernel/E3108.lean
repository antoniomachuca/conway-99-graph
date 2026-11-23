import Conway.Z11Kernel
import Conway.Z11Kernel.L3109
import Conway.Z11Kernel.L3110
import Conway.Z11Kernel.E3111
import Conway.Z11Kernel.L3134
import Conway.Z11Kernel.L3135

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3108 : rowOpen [2015584, 4582874] 4 650 9 21 [9, 15] = true := by
  decide +kernel

theorem step_3108_0 : step 0 [2015584, 4582874] 4 650 9 21 5 [9, 15] = some (5, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_3108_1 : step 1 [2015584, 4582874] 4 650 9 21 5 [9, 15] = some (5, 1946, 8, 20, 5, [8, 13]) := by
  decide +kernel

theorem step_3108_2 : step 2 [2015584, 4582874] 4 650 9 21 5 [9, 15] = some (5, 3242, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_3108_3 : step 3 [2015584, 4582874] 4 650 9 21 5 [9, 15] = some (5, 4538, 6, 12, 5, [6, 9]) := by
  decide +kernel

theorem step_3108_4 : step 4 [2015584, 4582874] 4 650 9 21 5 [9, 15] = some (5, 5834, 5, 5, 5, [5, 7]) := by
  decide +kernel

theorem step_3108_5 : step 5 [2015584, 4582874] 4 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem shape_3108 : search 179 [2015584, 4582874] 4 650 9 21 5 9 [9, 15] =
    (((((search 178 [2015584, 4582874] 5 650 9 21 5 9 [9, 15] ++ search 178 [2015584, 4582874] 5 1946 8 20 5 9 [8, 13]) ++ search 178 [2015584, 4582874] 5 3242 7 17 5 9 [7, 11]) ++ search 178 [2015584, 4582874] 5 4538 6 12 5 9 [6, 9]) ++ search 178 [2015584, 4582874] 5 5834 5 5 5 9 [5, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3108]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3108_0, step_3108_1, step_3108_2, step_3108_3, step_3108_4, step_3108_5]

theorem empty_3108 : search 179 [2015584, 4582874] 4 650 9 21 5 9 [9, 15] = [] := by
  rw [shape_3108]
  rw [leaf_3109, leaf_3110, empty_3111, leaf_3134, leaf_3135]
  rfl
