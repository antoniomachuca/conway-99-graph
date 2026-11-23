import Conway.Z11Kernel
import Conway.Z11Kernel.L3482
import Conway.Z11Kernel.L3483
import Conway.Z11Kernel.E3484

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3481 : rowOpen [2015584] 7 80570 4 8 [4] = true := by
  decide +kernel

theorem step_3481_0 : step 0 [2015584] 7 80570 4 8 5 [4] = some (8, 80570, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_3481_1 : step 1 [2015584] 7 80570 4 8 5 [4] = some (8, 360506, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_3481_2 : step 2 [2015584] 7 80570 4 8 5 [4] = some (8, 640442, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_3481_3 : step 3 [2015584] 7 80570 4 8 5 [4] = none := by
  decide +kernel

theorem step_3481_4 : step 4 [2015584] 7 80570 4 8 5 [4] = none := by
  decide +kernel

theorem step_3481_5 : step 5 [2015584] 7 80570 4 8 5 [4] = none := by
  decide +kernel

theorem shape_3481 : search 184 [2015584] 7 80570 4 8 5 9 [4] =
    (((((search 183 [2015584] 8 80570 4 8 5 9 [4] ++ search 183 [2015584] 8 360506 3 7 5 9 [3]) ++ search 183 [2015584] 8 640442 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3481]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3481_0, step_3481_1, step_3481_2, step_3481_3, step_3481_4, step_3481_5]

theorem empty_3481 : search 184 [2015584] 7 80570 4 8 5 9 [4] = [] := by
  rw [shape_3481]
  rw [leaf_3482, leaf_3483, empty_3484]
  rfl
