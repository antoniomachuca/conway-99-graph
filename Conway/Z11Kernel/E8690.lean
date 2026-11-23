import Conway.Z11Kernel
import Conway.Z11Kernel.L8691
import Conway.Z11Kernel.L8692
import Conway.Z11Kernel.L8693
import Conway.Z11Kernel.L8694
import Conway.Z11Kernel.L8695
import Conway.Z11Kernel.L8696

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8690 : rowOpen [2015584, 3743714] 4 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_8690_0 : step 0 [2015584, 3743714] 4 2 12 30 5 [12, 18] = some (5, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_8690_1 : step 1 [2015584, 3743714] 4 2 12 30 5 [12, 18] = some (5, 1298, 11, 29, 5, [11, 16]) := by
  decide +kernel

theorem step_8690_2 : step 2 [2015584, 3743714] 4 2 12 30 5 [12, 18] = some (5, 2594, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_8690_3 : step 3 [2015584, 3743714] 4 2 12 30 5 [12, 18] = some (5, 3890, 9, 21, 5, [9, 12]) := by
  decide +kernel

theorem step_8690_4 : step 4 [2015584, 3743714] 4 2 12 30 5 [12, 18] = some (5, 5186, 8, 14, 5, [8, 10]) := by
  decide +kernel

theorem step_8690_5 : step 5 [2015584, 3743714] 4 2 12 30 5 [12, 18] = some (5, 6482, 7, 5, 5, [7, 8]) := by
  decide +kernel

theorem shape_8690 : search 179 [2015584, 3743714] 4 2 12 30 5 9 [12, 18] =
    (((((search 178 [2015584, 3743714] 5 2 12 30 5 9 [12, 18] ++ search 178 [2015584, 3743714] 5 1298 11 29 5 9 [11, 16]) ++ search 178 [2015584, 3743714] 5 2594 10 26 5 9 [10, 14]) ++ search 178 [2015584, 3743714] 5 3890 9 21 5 9 [9, 12]) ++ search 178 [2015584, 3743714] 5 5186 8 14 5 9 [8, 10]) ++ search 178 [2015584, 3743714] 5 6482 7 5 5 9 [7, 8]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8690]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8690_0, step_8690_1, step_8690_2, step_8690_3, step_8690_4, step_8690_5]

theorem empty_8690 : search 179 [2015584, 3743714] 4 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_8690]
  rw [leaf_8691, leaf_8692, leaf_8693, leaf_8694, leaf_8695, leaf_8696]
  rfl
