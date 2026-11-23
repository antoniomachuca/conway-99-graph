import Conway.Z11Kernel
import Conway.Z11Kernel.L1503
import Conway.Z11Kernel.L1504
import Conway.Z11Kernel.L1505
import Conway.Z11Kernel.L1506
import Conway.Z11Kernel.L1507

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1502 : rowOpen [2015844] 2 4 10 18 [18] = true := by
  decide +kernel

theorem step_1502_0 : step 0 [2015844] 2 4 10 18 5 [18] = some (3, 4, 10, 18, 5, [18]) := by
  decide +kernel

theorem step_1502_1 : step 1 [2015844] 2 4 10 18 5 [18] = some (3, 40, 9, 17, 5, [15]) := by
  decide +kernel

theorem step_1502_2 : step 2 [2015844] 2 4 10 18 5 [18] = some (3, 76, 8, 14, 5, [12]) := by
  decide +kernel

theorem step_1502_3 : step 3 [2015844] 2 4 10 18 5 [18] = some (3, 112, 7, 9, 5, [9]) := by
  decide +kernel

theorem step_1502_4 : step 4 [2015844] 2 4 10 18 5 [18] = some (3, 148, 6, 2, 5, [6]) := by
  decide +kernel

theorem step_1502_5 : step 5 [2015844] 2 4 10 18 5 [18] = none := by
  decide +kernel

theorem shape_1502 : search 189 [2015844] 2 4 10 18 5 9 [18] =
    (((((search 188 [2015844] 3 4 10 18 5 9 [18] ++ search 188 [2015844] 3 40 9 17 5 9 [15]) ++ search 188 [2015844] 3 76 8 14 5 9 [12]) ++ search 188 [2015844] 3 112 7 9 5 9 [9]) ++ search 188 [2015844] 3 148 6 2 5 9 [6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1502]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1502_0, step_1502_1, step_1502_2, step_1502_3, step_1502_4, step_1502_5]

theorem empty_1502 : search 189 [2015844] 2 4 10 18 5 9 [18] = [] := by
  rw [shape_1502]
  rw [leaf_1503, leaf_1504, leaf_1505, leaf_1506, leaf_1507]
  rfl
