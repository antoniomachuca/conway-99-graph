import Conway.Z11Kernel
import Conway.Z11Kernel.L286
import Conway.Z11Kernel.L287

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_285 : rowOpen [112014] 5 2055 4 6 [2] = true := by
  decide +kernel

theorem step_285_0 : step 0 [112014] 5 2055 4 6 5 [2] = some (6, 2055, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_285_1 : step 1 [112014] 5 2055 4 6 5 [2] = some (6, 9831, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_285_2 : step 2 [112014] 5 2055 4 6 5 [2] = none := by
  decide +kernel

theorem step_285_3 : step 3 [112014] 5 2055 4 6 5 [2] = none := by
  decide +kernel

theorem step_285_4 : step 4 [112014] 5 2055 4 6 5 [2] = none := by
  decide +kernel

theorem step_285_5 : step 5 [112014] 5 2055 4 6 5 [2] = none := by
  decide +kernel

theorem shape_285 : search 186 [112014] 5 2055 4 6 5 9 [2] =
    (((((search 185 [112014] 6 2055 4 6 5 9 [2] ++ search 185 [112014] 6 9831 3 5 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_285]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_285_0, step_285_1, step_285_2, step_285_3, step_285_4, step_285_5]

theorem empty_285 : search 186 [112014] 5 2055 4 6 5 9 [2] = [] := by
  rw [shape_285]
  rw [leaf_286, leaf_287]
  rfl
