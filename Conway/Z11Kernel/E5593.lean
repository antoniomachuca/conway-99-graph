import Conway.Z11Kernel
import Conway.Z11Kernel.E5594
import Conway.Z11Kernel.L5639
import Conway.Z11Kernel.L5640
import Conway.Z11Kernel.E5641

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5593 : rowOpen [2015584] 7 158546 3 9 [3] = true := by
  decide +kernel

theorem step_5593_0 : step 0 [2015584] 7 158546 3 9 5 [3] = some (8, 158546, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_5593_1 : step 1 [2015584] 7 158546 3 9 5 [3] = some (8, 438482, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_5593_2 : step 2 [2015584] 7 158546 3 9 5 [3] = some (8, 718418, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_5593_3 : step 3 [2015584] 7 158546 3 9 5 [3] = some (8, 998354, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5593_4 : step 4 [2015584] 7 158546 3 9 5 [3] = none := by
  decide +kernel

theorem step_5593_5 : step 5 [2015584] 7 158546 3 9 5 [3] = none := by
  decide +kernel

theorem shape_5593 : search 184 [2015584] 7 158546 3 9 5 9 [3] =
    (((((search 183 [2015584] 8 158546 3 9 5 9 [3] ++ search 183 [2015584] 8 438482 2 8 5 9 [2]) ++ search 183 [2015584] 8 718418 1 5 5 9 [1]) ++ search 183 [2015584] 8 998354 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5593]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5593_0, step_5593_1, step_5593_2, step_5593_3, step_5593_4, step_5593_5]

theorem empty_5593 : search 184 [2015584] 7 158546 3 9 5 9 [3] = [] := by
  rw [shape_5593]
  rw [empty_5594, leaf_5639, leaf_5640, empty_5641]
  rfl
