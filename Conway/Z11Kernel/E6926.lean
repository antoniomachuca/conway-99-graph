import Conway.Z11Kernel
import Conway.Z11Kernel.L6927
import Conway.Z11Kernel.E6928

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6926 : rowOpen [2015584] 8 394418 1 1 [1] = true := by
  decide +kernel

theorem step_6926_0 : step 0 [2015584] 8 394418 1 1 5 [1] = some (9, 394418, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_6926_1 : step 1 [2015584] 8 394418 1 1 5 [1] = some (9, 2074034, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6926_2 : step 2 [2015584] 8 394418 1 1 5 [1] = none := by
  decide +kernel

theorem step_6926_3 : step 3 [2015584] 8 394418 1 1 5 [1] = none := by
  decide +kernel

theorem step_6926_4 : step 4 [2015584] 8 394418 1 1 5 [1] = none := by
  decide +kernel

theorem step_6926_5 : step 5 [2015584] 8 394418 1 1 5 [1] = none := by
  decide +kernel

theorem shape_6926 : search 183 [2015584] 8 394418 1 1 5 9 [1] =
    (((((search 182 [2015584] 9 394418 1 1 5 9 [1] ++ search 182 [2015584] 9 2074034 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6926]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6926_0, step_6926_1, step_6926_2, step_6926_3, step_6926_4, step_6926_5]

theorem empty_6926 : search 183 [2015584] 8 394418 1 1 5 9 [1] = [] := by
  rw [shape_6926]
  rw [leaf_6927, empty_6928]
  rfl
