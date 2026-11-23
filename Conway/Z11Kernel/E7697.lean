import Conway.Z11Kernel
import Conway.Z11Kernel.L7698
import Conway.Z11Kernel.L7699
import Conway.Z11Kernel.L7700
import Conway.Z11Kernel.E7701

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7697 : rowOpen [2015584] 8 578666 3 9 [3] = true := by
  decide +kernel

theorem step_7697_0 : step 0 [2015584] 8 578666 3 9 5 [3] = some (9, 578666, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_7697_1 : step 1 [2015584] 8 578666 3 9 5 [3] = some (9, 2258282, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_7697_2 : step 2 [2015584] 8 578666 3 9 5 [3] = some (9, 3937898, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_7697_3 : step 3 [2015584] 8 578666 3 9 5 [3] = some (9, 5617514, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_7697_4 : step 4 [2015584] 8 578666 3 9 5 [3] = none := by
  decide +kernel

theorem step_7697_5 : step 5 [2015584] 8 578666 3 9 5 [3] = none := by
  decide +kernel

theorem shape_7697 : search 183 [2015584] 8 578666 3 9 5 9 [3] =
    (((((search 182 [2015584] 9 578666 3 9 5 9 [3] ++ search 182 [2015584] 9 2258282 2 8 5 9 [2]) ++ search 182 [2015584] 9 3937898 1 5 5 9 [1]) ++ search 182 [2015584] 9 5617514 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7697]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7697_0, step_7697_1, step_7697_2, step_7697_3, step_7697_4, step_7697_5]

theorem empty_7697 : search 183 [2015584] 8 578666 3 9 5 9 [3] = [] := by
  rw [shape_7697]
  rw [leaf_7698, leaf_7699, leaf_7700, empty_7701]
  rfl
