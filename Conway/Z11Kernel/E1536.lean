import Conway.Z11Kernel
import Conway.Z11Kernel.L1537
import Conway.Z11Kernel.E1538
import Conway.Z11Kernel.E1556
import Conway.Z11Kernel.L1563

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1536 : rowOpen [2015844] 5 1348 6 10 [6] = true := by
  decide +kernel

theorem step_1536_0 : step 0 [2015844] 5 1348 6 10 5 [6] = some (6, 1348, 6, 10, 5, [6]) := by
  decide +kernel

theorem step_1536_1 : step 1 [2015844] 5 1348 6 10 5 [6] = some (6, 9124, 5, 9, 5, [5]) := by
  decide +kernel

theorem step_1536_2 : step 2 [2015844] 5 1348 6 10 5 [6] = some (6, 16900, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_1536_3 : step 3 [2015844] 5 1348 6 10 5 [6] = some (6, 24676, 3, 1, 5, [3]) := by
  decide +kernel

theorem step_1536_4 : step 4 [2015844] 5 1348 6 10 5 [6] = none := by
  decide +kernel

theorem step_1536_5 : step 5 [2015844] 5 1348 6 10 5 [6] = none := by
  decide +kernel

theorem shape_1536 : search 186 [2015844] 5 1348 6 10 5 9 [6] =
    (((((search 185 [2015844] 6 1348 6 10 5 9 [6] ++ search 185 [2015844] 6 9124 5 9 5 9 [5]) ++ search 185 [2015844] 6 16900 4 6 5 9 [4]) ++ search 185 [2015844] 6 24676 3 1 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1536]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1536_0, step_1536_1, step_1536_2, step_1536_3, step_1536_4, step_1536_5]

theorem empty_1536 : search 186 [2015844] 5 1348 6 10 5 9 [6] = [] := by
  rw [shape_1536]
  rw [leaf_1537, empty_1538, empty_1556, leaf_1563]
  rfl
