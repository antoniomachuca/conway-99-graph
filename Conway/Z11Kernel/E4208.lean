import Conway.Z11Kernel
import Conway.Z11Kernel.L4209
import Conway.Z11Kernel.E4210

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4208 : rowOpen [2015584, 5987954] 8 394418 1 1 [1, 3] = true := by
  decide +kernel

theorem step_4208_0 : step 0 [2015584, 5987954] 8 394418 1 1 5 [1, 3] = some (9, 394418, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_4208_1 : step 1 [2015584, 5987954] 8 394418 1 1 5 [1, 3] = some (9, 2074034, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_4208_2 : step 2 [2015584, 5987954] 8 394418 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_4208_3 : step 3 [2015584, 5987954] 8 394418 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_4208_4 : step 4 [2015584, 5987954] 8 394418 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_4208_5 : step 5 [2015584, 5987954] 8 394418 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_4208 : search 175 [2015584, 5987954] 8 394418 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5987954] 9 394418 1 1 5 9 [1, 3] ++ search 174 [2015584, 5987954] 9 2074034 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4208]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4208_0, step_4208_1, step_4208_2, step_4208_3, step_4208_4, step_4208_5]

theorem empty_4208 : search 175 [2015584, 5987954] 8 394418 1 1 5 9 [1, 3] = [] := by
  rw [shape_4208]
  rw [leaf_4209, empty_4210]
  rfl
