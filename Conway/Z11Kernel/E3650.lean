import Conway.Z11Kernel
import Conway.Z11Kernel.L3651
import Conway.Z11Kernel.L3652
import Conway.Z11Kernel.L3653
import Conway.Z11Kernel.E3654

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3650 : rowOpen [2015584, 5937194] 6 25274 5 11 [5, 9] = true := by
  decide +kernel

theorem step_3650_0 : step 0 [2015584, 5937194] 6 25274 5 11 5 [5, 9] = some (7, 25274, 5, 11, 5, [5, 9]) := by
  decide +kernel

theorem step_3650_1 : step 1 [2015584, 5937194] 6 25274 5 11 5 [5, 9] = some (7, 71930, 4, 10, 5, [4, 8]) := by
  decide +kernel

theorem step_3650_2 : step 2 [2015584, 5937194] 6 25274 5 11 5 [5, 9] = some (7, 118586, 3, 7, 5, [3, 7]) := by
  decide +kernel

theorem step_3650_3 : step 3 [2015584, 5937194] 6 25274 5 11 5 [5, 9] = some (7, 165242, 2, 2, 5, [2, 6]) := by
  decide +kernel

theorem step_3650_4 : step 4 [2015584, 5937194] 6 25274 5 11 5 [5, 9] = none := by
  decide +kernel

theorem step_3650_5 : step 5 [2015584, 5937194] 6 25274 5 11 5 [5, 9] = none := by
  decide +kernel

theorem shape_3650 : search 177 [2015584, 5937194] 6 25274 5 11 5 9 [5, 9] =
    (((((search 176 [2015584, 5937194] 7 25274 5 11 5 9 [5, 9] ++ search 176 [2015584, 5937194] 7 71930 4 10 5 9 [4, 8]) ++ search 176 [2015584, 5937194] 7 118586 3 7 5 9 [3, 7]) ++ search 176 [2015584, 5937194] 7 165242 2 2 5 9 [2, 6]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3650]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3650_0, step_3650_1, step_3650_2, step_3650_3, step_3650_4, step_3650_5]

theorem empty_3650 : search 177 [2015584, 5937194] 6 25274 5 11 5 9 [5, 9] = [] := by
  rw [shape_3650]
  rw [leaf_3651, leaf_3652, leaf_3653, empty_3654]
  rfl
