import Conway.Z11Kernel
import Conway.Z11Kernel.L2950
import Conway.Z11Kernel.L2951
import Conway.Z11Kernel.L2952
import Conway.Z11Kernel.E2953
import Conway.Z11Kernel.L2982

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2949 : rowOpen [2015584, 2684234] 4 650 9 21 [9, 15] = true := by
  decide +kernel

theorem step_2949_0 : step 0 [2015584, 2684234] 4 650 9 21 5 [9, 15] = some (5, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_2949_1 : step 1 [2015584, 2684234] 4 650 9 21 5 [9, 15] = some (5, 1946, 8, 20, 5, [8, 14]) := by
  decide +kernel

theorem step_2949_2 : step 2 [2015584, 2684234] 4 650 9 21 5 [9, 15] = some (5, 3242, 7, 17, 5, [7, 13]) := by
  decide +kernel

theorem step_2949_3 : step 3 [2015584, 2684234] 4 650 9 21 5 [9, 15] = some (5, 4538, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_2949_4 : step 4 [2015584, 2684234] 4 650 9 21 5 [9, 15] = some (5, 5834, 5, 5, 5, [5, 11]) := by
  decide +kernel

theorem step_2949_5 : step 5 [2015584, 2684234] 4 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem shape_2949 : search 179 [2015584, 2684234] 4 650 9 21 5 9 [9, 15] =
    (((((search 178 [2015584, 2684234] 5 650 9 21 5 9 [9, 15] ++ search 178 [2015584, 2684234] 5 1946 8 20 5 9 [8, 14]) ++ search 178 [2015584, 2684234] 5 3242 7 17 5 9 [7, 13]) ++ search 178 [2015584, 2684234] 5 4538 6 12 5 9 [6, 12]) ++ search 178 [2015584, 2684234] 5 5834 5 5 5 9 [5, 11]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2949]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2949_0, step_2949_1, step_2949_2, step_2949_3, step_2949_4, step_2949_5]

theorem empty_2949 : search 179 [2015584, 2684234] 4 650 9 21 5 9 [9, 15] = [] := by
  rw [shape_2949]
  rw [leaf_2950, leaf_2951, leaf_2952, empty_2953, leaf_2982]
  rfl
