import Conway.Z11Kernel
import Conway.Z11Kernel.L3647
import Conway.Z11Kernel.L3648
import Conway.Z11Kernel.L3649
import Conway.Z11Kernel.E3650
import Conway.Z11Kernel.L3673

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3646 : rowOpen [2015584, 5937194] 5 1946 8 20 [8, 12] = true := by
  decide +kernel

theorem step_3646_0 : step 0 [2015584, 5937194] 5 1946 8 20 5 [8, 12] = some (6, 1946, 8, 20, 5, [8, 12]) := by
  decide +kernel

theorem step_3646_1 : step 1 [2015584, 5937194] 5 1946 8 20 5 [8, 12] = some (6, 9722, 7, 19, 5, [7, 11]) := by
  decide +kernel

theorem step_3646_2 : step 2 [2015584, 5937194] 5 1946 8 20 5 [8, 12] = some (6, 17498, 6, 16, 5, [6, 10]) := by
  decide +kernel

theorem step_3646_3 : step 3 [2015584, 5937194] 5 1946 8 20 5 [8, 12] = some (6, 25274, 5, 11, 5, [5, 9]) := by
  decide +kernel

theorem step_3646_4 : step 4 [2015584, 5937194] 5 1946 8 20 5 [8, 12] = some (6, 33050, 4, 4, 5, [4, 8]) := by
  decide +kernel

theorem step_3646_5 : step 5 [2015584, 5937194] 5 1946 8 20 5 [8, 12] = none := by
  decide +kernel

theorem shape_3646 : search 178 [2015584, 5937194] 5 1946 8 20 5 9 [8, 12] =
    (((((search 177 [2015584, 5937194] 6 1946 8 20 5 9 [8, 12] ++ search 177 [2015584, 5937194] 6 9722 7 19 5 9 [7, 11]) ++ search 177 [2015584, 5937194] 6 17498 6 16 5 9 [6, 10]) ++ search 177 [2015584, 5937194] 6 25274 5 11 5 9 [5, 9]) ++ search 177 [2015584, 5937194] 6 33050 4 4 5 9 [4, 8]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3646]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3646_0, step_3646_1, step_3646_2, step_3646_3, step_3646_4, step_3646_5]

theorem empty_3646 : search 178 [2015584, 5937194] 5 1946 8 20 5 9 [8, 12] = [] := by
  rw [shape_3646]
  rw [leaf_3647, leaf_3648, leaf_3649, empty_3650, leaf_3673]
  rfl
