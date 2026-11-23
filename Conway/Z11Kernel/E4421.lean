import Conway.Z11Kernel
import Conway.Z11Kernel.L4422
import Conway.Z11Kernel.L4423
import Conway.Z11Kernel.E4424

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4421 : rowOpen [2015584] 8 723602 2 4 [2] = true := by
  decide +kernel

theorem step_4421_0 : step 0 [2015584] 8 723602 2 4 5 [2] = some (9, 723602, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_4421_1 : step 1 [2015584] 8 723602 2 4 5 [2] = some (9, 2403218, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_4421_2 : step 2 [2015584] 8 723602 2 4 5 [2] = some (9, 4082834, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_4421_3 : step 3 [2015584] 8 723602 2 4 5 [2] = none := by
  decide +kernel

theorem step_4421_4 : step 4 [2015584] 8 723602 2 4 5 [2] = none := by
  decide +kernel

theorem step_4421_5 : step 5 [2015584] 8 723602 2 4 5 [2] = none := by
  decide +kernel

theorem shape_4421 : search 183 [2015584] 8 723602 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 723602 2 4 5 9 [2] ++ search 182 [2015584] 9 2403218 1 3 5 9 [1]) ++ search 182 [2015584] 9 4082834 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4421]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4421_0, step_4421_1, step_4421_2, step_4421_3, step_4421_4, step_4421_5]

theorem empty_4421 : search 183 [2015584] 8 723602 2 4 5 9 [2] = [] := by
  rw [shape_4421]
  rw [leaf_4422, leaf_4423, empty_4424]
  rfl
