import Conway.Z11Kernel
import Conway.Z11Kernel.L284
import Conway.Z11Kernel.E285
import Conway.Z11Kernel.L288

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_283 : rowOpen [112014] 4 759 5 7 [4] = true := by
  decide +kernel

theorem step_283_0 : step 0 [112014] 4 759 5 7 5 [4] = some (5, 759, 5, 7, 5, [4]) := by
  decide +kernel

theorem step_283_1 : step 1 [112014] 4 759 5 7 5 [4] = some (5, 2055, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_283_2 : step 2 [112014] 4 759 5 7 5 [4] = some (5, 3351, 3, 3, 5, [0]) := by
  decide +kernel

theorem step_283_3 : step 3 [112014] 4 759 5 7 5 [4] = none := by
  decide +kernel

theorem step_283_4 : step 4 [112014] 4 759 5 7 5 [4] = none := by
  decide +kernel

theorem step_283_5 : step 5 [112014] 4 759 5 7 5 [4] = none := by
  decide +kernel

theorem shape_283 : search 187 [112014] 4 759 5 7 5 9 [4] =
    (((((search 186 [112014] 5 759 5 7 5 9 [4] ++ search 186 [112014] 5 2055 4 6 5 9 [2]) ++ search 186 [112014] 5 3351 3 3 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_283]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_283_0, step_283_1, step_283_2, step_283_3, step_283_4, step_283_5]

theorem empty_283 : search 187 [112014] 4 759 5 7 5 9 [4] = [] := by
  rw [shape_283]
  rw [leaf_284, empty_285, leaf_288]
  rfl
