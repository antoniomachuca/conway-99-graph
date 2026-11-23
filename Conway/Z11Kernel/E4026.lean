import Conway.Z11Kernel
import Conway.Z11Kernel.L4027
import Conway.Z11Kernel.L4028
import Conway.Z11Kernel.E4029

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4026 : rowOpen [2015584] 7 67610 4 8 [4] = true := by
  decide +kernel

theorem step_4026_0 : step 0 [2015584] 7 67610 4 8 5 [4] = some (8, 67610, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_4026_1 : step 1 [2015584] 7 67610 4 8 5 [4] = some (8, 347546, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_4026_2 : step 2 [2015584] 7 67610 4 8 5 [4] = some (8, 627482, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_4026_3 : step 3 [2015584] 7 67610 4 8 5 [4] = none := by
  decide +kernel

theorem step_4026_4 : step 4 [2015584] 7 67610 4 8 5 [4] = none := by
  decide +kernel

theorem step_4026_5 : step 5 [2015584] 7 67610 4 8 5 [4] = none := by
  decide +kernel

theorem shape_4026 : search 184 [2015584] 7 67610 4 8 5 9 [4] =
    (((((search 183 [2015584] 8 67610 4 8 5 9 [4] ++ search 183 [2015584] 8 347546 3 7 5 9 [3]) ++ search 183 [2015584] 8 627482 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4026]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4026_0, step_4026_1, step_4026_2, step_4026_3, step_4026_4, step_4026_5]

theorem empty_4026 : search 184 [2015584] 7 67610 4 8 5 9 [4] = [] := by
  rw [shape_4026]
  rw [leaf_4027, leaf_4028, empty_4029]
  rfl
