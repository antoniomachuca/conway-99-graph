import Conway.Z11Kernel
import Conway.Z11Kernel.E5904
import Conway.Z11Kernel.L5954
import Conway.Z11Kernel.E5955

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5903 : rowOpen [2015584] 7 166322 2 4 [2] = true := by
  decide +kernel

theorem step_5903_0 : step 0 [2015584] 7 166322 2 4 5 [2] = some (8, 166322, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_5903_1 : step 1 [2015584] 7 166322 2 4 5 [2] = some (8, 446258, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_5903_2 : step 2 [2015584] 7 166322 2 4 5 [2] = some (8, 726194, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5903_3 : step 3 [2015584] 7 166322 2 4 5 [2] = none := by
  decide +kernel

theorem step_5903_4 : step 4 [2015584] 7 166322 2 4 5 [2] = none := by
  decide +kernel

theorem step_5903_5 : step 5 [2015584] 7 166322 2 4 5 [2] = none := by
  decide +kernel

theorem shape_5903 : search 184 [2015584] 7 166322 2 4 5 9 [2] =
    (((((search 183 [2015584] 8 166322 2 4 5 9 [2] ++ search 183 [2015584] 8 446258 1 3 5 9 [1]) ++ search 183 [2015584] 8 726194 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5903]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5903_0, step_5903_1, step_5903_2, step_5903_3, step_5903_4, step_5903_5]

theorem empty_5903 : search 184 [2015584] 7 166322 2 4 5 9 [2] = [] := by
  rw [shape_5903]
  rw [empty_5904, leaf_5954, empty_5955]
  rfl
