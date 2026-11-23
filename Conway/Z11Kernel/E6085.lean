import Conway.Z11Kernel
import Conway.Z11Kernel.L6086
import Conway.Z11Kernel.E6087

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6085 : rowOpen [2015584] 7 127442 2 2 [2] = true := by
  decide +kernel

theorem step_6085_0 : step 0 [2015584] 7 127442 2 2 5 [2] = some (8, 127442, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_6085_1 : step 1 [2015584] 7 127442 2 2 5 [2] = some (8, 407378, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_6085_2 : step 2 [2015584] 7 127442 2 2 5 [2] = none := by
  decide +kernel

theorem step_6085_3 : step 3 [2015584] 7 127442 2 2 5 [2] = none := by
  decide +kernel

theorem step_6085_4 : step 4 [2015584] 7 127442 2 2 5 [2] = none := by
  decide +kernel

theorem step_6085_5 : step 5 [2015584] 7 127442 2 2 5 [2] = none := by
  decide +kernel

theorem shape_6085 : search 184 [2015584] 7 127442 2 2 5 9 [2] =
    (((((search 183 [2015584] 8 127442 2 2 5 9 [2] ++ search 183 [2015584] 8 407378 1 1 5 9 [1]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6085]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6085_0, step_6085_1, step_6085_2, step_6085_3, step_6085_4, step_6085_5]

theorem empty_6085 : search 184 [2015584] 7 127442 2 2 5 9 [2] = [] := by
  rw [shape_6085]
  rw [leaf_6086, empty_6087]
  rfl
