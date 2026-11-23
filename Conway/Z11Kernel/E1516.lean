import Conway.Z11Kernel
import Conway.Z11Kernel.L1517
import Conway.Z11Kernel.E1518
import Conway.Z11Kernel.L1529

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1516 : rowOpen [2015844] 6 9520 4 6 [4] = true := by
  decide +kernel

theorem step_1516_0 : step 0 [2015844] 6 9520 4 6 5 [4] = some (7, 9520, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_1516_1 : step 1 [2015844] 6 9520 4 6 5 [4] = some (7, 56176, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_1516_2 : step 2 [2015844] 6 9520 4 6 5 [4] = some (7, 102832, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_1516_3 : step 3 [2015844] 6 9520 4 6 5 [4] = none := by
  decide +kernel

theorem step_1516_4 : step 4 [2015844] 6 9520 4 6 5 [4] = none := by
  decide +kernel

theorem step_1516_5 : step 5 [2015844] 6 9520 4 6 5 [4] = none := by
  decide +kernel

theorem shape_1516 : search 185 [2015844] 6 9520 4 6 5 9 [4] =
    (((((search 184 [2015844] 7 9520 4 6 5 9 [4] ++ search 184 [2015844] 7 56176 3 5 5 9 [3]) ++ search 184 [2015844] 7 102832 2 2 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1516]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1516_0, step_1516_1, step_1516_2, step_1516_3, step_1516_4, step_1516_5]

theorem empty_1516 : search 185 [2015844] 6 9520 4 6 5 9 [4] = [] := by
  rw [shape_1516]
  rw [leaf_1517, empty_1518, leaf_1529]
  rfl
