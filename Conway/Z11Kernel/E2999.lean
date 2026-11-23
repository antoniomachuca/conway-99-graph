import Conway.Z11Kernel
import Conway.Z11Kernel.L3000
import Conway.Z11Kernel.L3001
import Conway.Z11Kernel.E3002

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2999 : rowOpen [2015584] 8 685802 2 4 [2] = true := by
  decide +kernel

theorem step_2999_0 : step 0 [2015584] 8 685802 2 4 5 [2] = some (9, 685802, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_2999_1 : step 1 [2015584] 8 685802 2 4 5 [2] = some (9, 2365418, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_2999_2 : step 2 [2015584] 8 685802 2 4 5 [2] = some (9, 4045034, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2999_3 : step 3 [2015584] 8 685802 2 4 5 [2] = none := by
  decide +kernel

theorem step_2999_4 : step 4 [2015584] 8 685802 2 4 5 [2] = none := by
  decide +kernel

theorem step_2999_5 : step 5 [2015584] 8 685802 2 4 5 [2] = none := by
  decide +kernel

theorem shape_2999 : search 183 [2015584] 8 685802 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 685802 2 4 5 9 [2] ++ search 182 [2015584] 9 2365418 1 3 5 9 [1]) ++ search 182 [2015584] 9 4045034 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2999]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2999_0, step_2999_1, step_2999_2, step_2999_3, step_2999_4, step_2999_5]

theorem empty_2999 : search 183 [2015584] 8 685802 2 4 5 9 [2] = [] := by
  rw [shape_2999]
  rw [leaf_3000, leaf_3001, empty_3002]
  rfl
