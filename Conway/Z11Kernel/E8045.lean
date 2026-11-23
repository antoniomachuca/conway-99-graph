import Conway.Z11Kernel
import Conway.Z11Kernel.E8046
import Conway.Z11Kernel.L8097
import Conway.Z11Kernel.E8098

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8045 : rowOpen [2015584] 7 119882 2 4 [2] = true := by
  decide +kernel

theorem step_8045_0 : step 0 [2015584] 7 119882 2 4 5 [2] = some (8, 119882, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_8045_1 : step 1 [2015584] 7 119882 2 4 5 [2] = some (8, 399818, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_8045_2 : step 2 [2015584] 7 119882 2 4 5 [2] = some (8, 679754, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_8045_3 : step 3 [2015584] 7 119882 2 4 5 [2] = none := by
  decide +kernel

theorem step_8045_4 : step 4 [2015584] 7 119882 2 4 5 [2] = none := by
  decide +kernel

theorem step_8045_5 : step 5 [2015584] 7 119882 2 4 5 [2] = none := by
  decide +kernel

theorem shape_8045 : search 184 [2015584] 7 119882 2 4 5 9 [2] =
    (((((search 183 [2015584] 8 119882 2 4 5 9 [2] ++ search 183 [2015584] 8 399818 1 3 5 9 [1]) ++ search 183 [2015584] 8 679754 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8045]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8045_0, step_8045_1, step_8045_2, step_8045_3, step_8045_4, step_8045_5]

theorem empty_8045 : search 184 [2015584] 7 119882 2 4 5 9 [2] = [] := by
  rw [shape_8045]
  rw [empty_8046, leaf_8097, empty_8098]
  rfl
