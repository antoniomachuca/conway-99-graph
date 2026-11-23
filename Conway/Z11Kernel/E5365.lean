import Conway.Z11Kernel
import Conway.Z11Kernel.L5366
import Conway.Z11Kernel.E5367
import Conway.Z11Kernel.E5416

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5365 : rowOpen [2015584] 7 197426 3 5 [3] = true := by
  decide +kernel

theorem step_5365_0 : step 0 [2015584] 7 197426 3 5 5 [3] = some (8, 197426, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_5365_1 : step 1 [2015584] 7 197426 3 5 5 [3] = some (8, 477362, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_5365_2 : step 2 [2015584] 7 197426 3 5 5 [3] = some (8, 757298, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_5365_3 : step 3 [2015584] 7 197426 3 5 5 [3] = none := by
  decide +kernel

theorem step_5365_4 : step 4 [2015584] 7 197426 3 5 5 [3] = none := by
  decide +kernel

theorem step_5365_5 : step 5 [2015584] 7 197426 3 5 5 [3] = none := by
  decide +kernel

theorem shape_5365 : search 184 [2015584] 7 197426 3 5 5 9 [3] =
    (((((search 183 [2015584] 8 197426 3 5 5 9 [3] ++ search 183 [2015584] 8 477362 2 4 5 9 [2]) ++ search 183 [2015584] 8 757298 1 1 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5365]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5365_0, step_5365_1, step_5365_2, step_5365_3, step_5365_4, step_5365_5]

theorem empty_5365 : search 184 [2015584] 7 197426 3 5 5 9 [3] = [] := by
  rw [shape_5365]
  rw [leaf_5366, empty_5367, empty_5416]
  rfl
