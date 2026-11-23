import Conway.Z11Kernel
import Conway.Z11Kernel.L4207
import Conway.Z11Kernel.E4208

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4206 : rowOpen [2015584, 5987954] 7 114482 2 2 [2, 6] = true := by
  decide +kernel

theorem step_4206_0 : step 0 [2015584, 5987954] 7 114482 2 2 5 [2, 6] = some (8, 114482, 2, 2, 5, [2, 6]) := by
  decide +kernel

theorem step_4206_1 : step 1 [2015584, 5987954] 7 114482 2 2 5 [2, 6] = some (8, 394418, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_4206_2 : step 2 [2015584, 5987954] 7 114482 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_4206_3 : step 3 [2015584, 5987954] 7 114482 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_4206_4 : step 4 [2015584, 5987954] 7 114482 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_4206_5 : step 5 [2015584, 5987954] 7 114482 2 2 5 [2, 6] = none := by
  decide +kernel

theorem shape_4206 : search 176 [2015584, 5987954] 7 114482 2 2 5 9 [2, 6] =
    (((((search 175 [2015584, 5987954] 8 114482 2 2 5 9 [2, 6] ++ search 175 [2015584, 5987954] 8 394418 1 1 5 9 [1, 3]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4206]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4206_0, step_4206_1, step_4206_2, step_4206_3, step_4206_4, step_4206_5]

theorem empty_4206 : search 176 [2015584, 5987954] 7 114482 2 2 5 9 [2, 6] = [] := by
  rw [shape_4206]
  rw [leaf_4207, empty_4208]
  rfl
