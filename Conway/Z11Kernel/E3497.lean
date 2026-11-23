import Conway.Z11Kernel
import Conway.Z11Kernel.L3498
import Conway.Z11Kernel.L3499
import Conway.Z11Kernel.L3500
import Conway.Z11Kernel.E3501
import Conway.Z11Kernel.L3517

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3497 : rowOpen [2015584, 3999674] 6 3242 7 17 [7, 11] = true := by
  decide +kernel

theorem step_3497_0 : step 0 [2015584, 3999674] 6 3242 7 17 5 [7, 11] = some (7, 3242, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_3497_1 : step 1 [2015584, 3999674] 6 3242 7 17 5 [7, 11] = some (7, 49898, 6, 16, 5, [6, 10]) := by
  decide +kernel

theorem step_3497_2 : step 2 [2015584, 3999674] 6 3242 7 17 5 [7, 11] = some (7, 96554, 5, 13, 5, [5, 9]) := by
  decide +kernel

theorem step_3497_3 : step 3 [2015584, 3999674] 6 3242 7 17 5 [7, 11] = some (7, 143210, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_3497_4 : step 4 [2015584, 3999674] 6 3242 7 17 5 [7, 11] = some (7, 189866, 3, 1, 5, [3, 7]) := by
  decide +kernel

theorem step_3497_5 : step 5 [2015584, 3999674] 6 3242 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_3497 : search 177 [2015584, 3999674] 6 3242 7 17 5 9 [7, 11] =
    (((((search 176 [2015584, 3999674] 7 3242 7 17 5 9 [7, 11] ++ search 176 [2015584, 3999674] 7 49898 6 16 5 9 [6, 10]) ++ search 176 [2015584, 3999674] 7 96554 5 13 5 9 [5, 9]) ++ search 176 [2015584, 3999674] 7 143210 4 8 5 9 [4, 8]) ++ search 176 [2015584, 3999674] 7 189866 3 1 5 9 [3, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3497]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3497_0, step_3497_1, step_3497_2, step_3497_3, step_3497_4, step_3497_5]

theorem empty_3497 : search 177 [2015584, 3999674] 6 3242 7 17 5 9 [7, 11] = [] := by
  rw [shape_3497]
  rw [leaf_3498, leaf_3499, leaf_3500, empty_3501, leaf_3517]
  rfl
