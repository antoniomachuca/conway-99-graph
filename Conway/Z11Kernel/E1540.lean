import Conway.Z11Kernel
import Conway.Z11Kernel.L1541
import Conway.Z11Kernel.L1542
import Conway.Z11Kernel.E1543

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1540 : rowOpen [2015844] 7 55780 4 8 [4] = true := by
  decide +kernel

theorem step_1540_0 : step 0 [2015844] 7 55780 4 8 5 [4] = some (8, 55780, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_1540_1 : step 1 [2015844] 7 55780 4 8 5 [4] = some (8, 335716, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_1540_2 : step 2 [2015844] 7 55780 4 8 5 [4] = some (8, 615652, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_1540_3 : step 3 [2015844] 7 55780 4 8 5 [4] = none := by
  decide +kernel

theorem step_1540_4 : step 4 [2015844] 7 55780 4 8 5 [4] = none := by
  decide +kernel

theorem step_1540_5 : step 5 [2015844] 7 55780 4 8 5 [4] = none := by
  decide +kernel

theorem shape_1540 : search 184 [2015844] 7 55780 4 8 5 9 [4] =
    (((((search 183 [2015844] 8 55780 4 8 5 9 [4] ++ search 183 [2015844] 8 335716 3 7 5 9 [3]) ++ search 183 [2015844] 8 615652 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1540]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1540_0, step_1540_1, step_1540_2, step_1540_3, step_1540_4, step_1540_5]

theorem empty_1540 : search 184 [2015844] 7 55780 4 8 5 9 [4] = [] := by
  rw [shape_1540]
  rw [leaf_1541, leaf_1542, empty_1543]
  rfl
