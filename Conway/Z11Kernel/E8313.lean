import Conway.Z11Kernel
import Conway.Z11Kernel.L8314
import Conway.Z11Kernel.E8315

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8313 : rowOpen [2015584] 7 152282 2 2 [2] = true := by
  decide +kernel

theorem step_8313_0 : step 0 [2015584] 7 152282 2 2 5 [2] = some (8, 152282, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_8313_1 : step 1 [2015584] 7 152282 2 2 5 [2] = some (8, 432218, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_8313_2 : step 2 [2015584] 7 152282 2 2 5 [2] = none := by
  decide +kernel

theorem step_8313_3 : step 3 [2015584] 7 152282 2 2 5 [2] = none := by
  decide +kernel

theorem step_8313_4 : step 4 [2015584] 7 152282 2 2 5 [2] = none := by
  decide +kernel

theorem step_8313_5 : step 5 [2015584] 7 152282 2 2 5 [2] = none := by
  decide +kernel

theorem shape_8313 : search 184 [2015584] 7 152282 2 2 5 9 [2] =
    (((((search 183 [2015584] 8 152282 2 2 5 9 [2] ++ search 183 [2015584] 8 432218 1 1 5 9 [1]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8313]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8313_0, step_8313_1, step_8313_2, step_8313_3, step_8313_4, step_8313_5]

theorem empty_8313 : search 184 [2015584] 7 152282 2 2 5 9 [2] = [] := by
  rw [shape_8313]
  rw [leaf_8314, empty_8315]
  rfl
