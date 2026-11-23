import Conway.Z11Kernel
import Conway.Z11Kernel.L8585
import Conway.Z11Kernel.L8586
import Conway.Z11Kernel.E8587

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8584 : rowOpen [2015584] 7 64370 4 8 [4] = true := by
  decide +kernel

theorem step_8584_0 : step 0 [2015584] 7 64370 4 8 5 [4] = some (8, 64370, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_8584_1 : step 1 [2015584] 7 64370 4 8 5 [4] = some (8, 344306, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_8584_2 : step 2 [2015584] 7 64370 4 8 5 [4] = some (8, 624242, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_8584_3 : step 3 [2015584] 7 64370 4 8 5 [4] = none := by
  decide +kernel

theorem step_8584_4 : step 4 [2015584] 7 64370 4 8 5 [4] = none := by
  decide +kernel

theorem step_8584_5 : step 5 [2015584] 7 64370 4 8 5 [4] = none := by
  decide +kernel

theorem shape_8584 : search 184 [2015584] 7 64370 4 8 5 9 [4] =
    (((((search 183 [2015584] 8 64370 4 8 5 9 [4] ++ search 183 [2015584] 8 344306 3 7 5 9 [3]) ++ search 183 [2015584] 8 624242 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8584]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8584_0, step_8584_1, step_8584_2, step_8584_3, step_8584_4, step_8584_5]

theorem empty_8584 : search 184 [2015584] 7 64370 4 8 5 9 [4] = [] := by
  rw [shape_8584]
  rw [leaf_8585, leaf_8586, empty_8587]
  rfl
