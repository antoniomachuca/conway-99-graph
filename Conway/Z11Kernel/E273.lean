import Conway.Z11Kernel
import Conway.Z11Kernel.L274
import Conway.Z11Kernel.L275
import Conway.Z11Kernel.L276
import Conway.Z11Kernel.L277

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_273 : rowOpen [112014] 5 1623 6 14 [6] = true := by
  decide +kernel

theorem step_273_0 : step 0 [112014] 5 1623 6 14 5 [6] = some (6, 1623, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_273_1 : step 1 [112014] 5 1623 6 14 5 [6] = some (6, 9399, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_273_2 : step 2 [112014] 5 1623 6 14 5 [6] = some (6, 17175, 4, 10, 5, [2]) := by
  decide +kernel

theorem step_273_3 : step 3 [112014] 5 1623 6 14 5 [6] = some (6, 24951, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_273_4 : step 4 [112014] 5 1623 6 14 5 [6] = none := by
  decide +kernel

theorem step_273_5 : step 5 [112014] 5 1623 6 14 5 [6] = none := by
  decide +kernel

theorem shape_273 : search 186 [112014] 5 1623 6 14 5 9 [6] =
    (((((search 185 [112014] 6 1623 6 14 5 9 [6] ++ search 185 [112014] 6 9399 5 13 5 9 [4]) ++ search 185 [112014] 6 17175 4 10 5 9 [2]) ++ search 185 [112014] 6 24951 3 5 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_273]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_273_0, step_273_1, step_273_2, step_273_3, step_273_4, step_273_5]

theorem empty_273 : search 186 [112014] 5 1623 6 14 5 9 [6] = [] := by
  rw [shape_273]
  rw [leaf_274, leaf_275, leaf_276, leaf_277]
  rfl
