import Conway.Z11Kernel
import Conway.Z11Kernel.L6925
import Conway.Z11Kernel.E6926

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6924 : rowOpen [2015584] 7 114482 2 2 [2] = true := by
  decide +kernel

theorem step_6924_0 : step 0 [2015584] 7 114482 2 2 5 [2] = some (8, 114482, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_6924_1 : step 1 [2015584] 7 114482 2 2 5 [2] = some (8, 394418, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_6924_2 : step 2 [2015584] 7 114482 2 2 5 [2] = none := by
  decide +kernel

theorem step_6924_3 : step 3 [2015584] 7 114482 2 2 5 [2] = none := by
  decide +kernel

theorem step_6924_4 : step 4 [2015584] 7 114482 2 2 5 [2] = none := by
  decide +kernel

theorem step_6924_5 : step 5 [2015584] 7 114482 2 2 5 [2] = none := by
  decide +kernel

theorem shape_6924 : search 184 [2015584] 7 114482 2 2 5 9 [2] =
    (((((search 183 [2015584] 8 114482 2 2 5 9 [2] ++ search 183 [2015584] 8 394418 1 1 5 9 [1]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6924]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6924_0, step_6924_1, step_6924_2, step_6924_3, step_6924_4, step_6924_5]

theorem empty_6924 : search 184 [2015584] 7 114482 2 2 5 9 [2] = [] := by
  rw [shape_6924]
  rw [leaf_6925, empty_6926]
  rfl
