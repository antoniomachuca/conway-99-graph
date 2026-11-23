import Conway.Z11Kernel
import Conway.Z11Kernel.L260
import Conway.Z11Kernel.L261
import Conway.Z11Kernel.L262
import Conway.Z11Kernel.L263

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_259 : rowOpen [112014] 5 1407 7 15 [8] = true := by
  decide +kernel

theorem step_259_0 : step 0 [112014] 5 1407 7 15 5 [8] = some (6, 1407, 7, 15, 5, [8]) := by
  decide +kernel

theorem step_259_1 : step 1 [112014] 5 1407 7 15 5 [8] = some (6, 9183, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_259_2 : step 2 [112014] 5 1407 7 15 5 [8] = some (6, 16959, 5, 11, 5, [4]) := by
  decide +kernel

theorem step_259_3 : step 3 [112014] 5 1407 7 15 5 [8] = some (6, 24735, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_259_4 : step 4 [112014] 5 1407 7 15 5 [8] = none := by
  decide +kernel

theorem step_259_5 : step 5 [112014] 5 1407 7 15 5 [8] = none := by
  decide +kernel

theorem shape_259 : search 186 [112014] 5 1407 7 15 5 9 [8] =
    (((((search 185 [112014] 6 1407 7 15 5 9 [8] ++ search 185 [112014] 6 9183 6 14 5 9 [6]) ++ search 185 [112014] 6 16959 5 11 5 9 [4]) ++ search 185 [112014] 6 24735 4 6 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_259]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_259_0, step_259_1, step_259_2, step_259_3, step_259_4, step_259_5]

theorem empty_259 : search 186 [112014] 5 1407 7 15 5 9 [8] = [] := by
  rw [shape_259]
  rw [leaf_260, leaf_261, leaf_262, leaf_263]
  rfl
