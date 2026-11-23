import Conway.Z11Kernel
import Conway.Z11Kernel.L222
import Conway.Z11Kernel.E223

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_221 : rowOpen [112014] 7 103287 2 2 [0] = true := by
  decide +kernel

theorem step_221_0 : step 0 [112014] 7 103287 2 2 5 [0] = some (8, 103287, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_221_1 : step 1 [112014] 7 103287 2 2 5 [0] = some (8, 383223, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_221_2 : step 2 [112014] 7 103287 2 2 5 [0] = none := by
  decide +kernel

theorem step_221_3 : step 3 [112014] 7 103287 2 2 5 [0] = none := by
  decide +kernel

theorem step_221_4 : step 4 [112014] 7 103287 2 2 5 [0] = none := by
  decide +kernel

theorem step_221_5 : step 5 [112014] 7 103287 2 2 5 [0] = none := by
  decide +kernel

theorem shape_221 : search 184 [112014] 7 103287 2 2 5 9 [0] =
    (((((search 183 [112014] 8 103287 2 2 5 9 [0] ++ search 183 [112014] 8 383223 1 1 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_221]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_221_0, step_221_1, step_221_2, step_221_3, step_221_4, step_221_5]

theorem empty_221 : search 184 [112014] 7 103287 2 2 5 9 [0] = [] := by
  rw [shape_221]
  rw [leaf_222, empty_223]
  rfl
