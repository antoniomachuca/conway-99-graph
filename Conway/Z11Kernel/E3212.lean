import Conway.Z11Kernel
import Conway.Z11Kernel.L3213
import Conway.Z11Kernel.L3214
import Conway.Z11Kernel.E3215
import Conway.Z11Kernel.L3233
import Conway.Z11Kernel.L3234

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3212 : rowOpen [2015584, 7343354] 4 650 9 21 [9, 15] = true := by
  decide +kernel

theorem step_3212_0 : step 0 [2015584, 7343354] 4 650 9 21 5 [9, 15] = some (5, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_3212_1 : step 1 [2015584, 7343354] 4 650 9 21 5 [9, 15] = some (5, 1946, 8, 20, 5, [8, 13]) := by
  decide +kernel

theorem step_3212_2 : step 2 [2015584, 7343354] 4 650 9 21 5 [9, 15] = some (5, 3242, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_3212_3 : step 3 [2015584, 7343354] 4 650 9 21 5 [9, 15] = some (5, 4538, 6, 12, 5, [6, 9]) := by
  decide +kernel

theorem step_3212_4 : step 4 [2015584, 7343354] 4 650 9 21 5 [9, 15] = some (5, 5834, 5, 5, 5, [5, 7]) := by
  decide +kernel

theorem step_3212_5 : step 5 [2015584, 7343354] 4 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem shape_3212 : search 179 [2015584, 7343354] 4 650 9 21 5 9 [9, 15] =
    (((((search 178 [2015584, 7343354] 5 650 9 21 5 9 [9, 15] ++ search 178 [2015584, 7343354] 5 1946 8 20 5 9 [8, 13]) ++ search 178 [2015584, 7343354] 5 3242 7 17 5 9 [7, 11]) ++ search 178 [2015584, 7343354] 5 4538 6 12 5 9 [6, 9]) ++ search 178 [2015584, 7343354] 5 5834 5 5 5 9 [5, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3212]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3212_0, step_3212_1, step_3212_2, step_3212_3, step_3212_4, step_3212_5]

theorem empty_3212 : search 179 [2015584, 7343354] 4 650 9 21 5 9 [9, 15] = [] := by
  rw [shape_3212]
  rw [leaf_3213, leaf_3214, empty_3215, leaf_3233, leaf_3234]
  rfl
