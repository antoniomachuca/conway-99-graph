import Conway.Z11Kernel
import Conway.Z11Kernel.L8525
import Conway.Z11Kernel.L8526
import Conway.Z11Kernel.L8527
import Conway.Z11Kernel.L8528

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8524 : rowOpen [2015584, 2034074, 6027914] 4 487 7 17 [7, 11, 17] = true := by
  decide +kernel

theorem step_8524_0 : step 0 [2015584, 2034074, 6027914] 4 487 7 17 5 [7, 11, 17] = some (5, 487, 7, 17, 5, [7, 11, 17]) := by
  decide +kernel

theorem step_8524_1 : step 1 [2015584, 2034074, 6027914] 4 487 7 17 5 [7, 11, 17] = some (5, 1783, 6, 16, 5, [6, 8, 16]) := by
  decide +kernel

theorem step_8524_2 : step 2 [2015584, 2034074, 6027914] 4 487 7 17 5 [7, 11, 17] = some (5, 3079, 5, 13, 5, [5, 5, 15]) := by
  decide +kernel

theorem step_8524_3 : step 3 [2015584, 2034074, 6027914] 4 487 7 17 5 [7, 11, 17] = some (5, 4375, 4, 8, 5, [4, 2, 14]) := by
  decide +kernel

theorem step_8524_4 : step 4 [2015584, 2034074, 6027914] 4 487 7 17 5 [7, 11, 17] = none := by
  decide +kernel

theorem step_8524_5 : step 5 [2015584, 2034074, 6027914] 4 487 7 17 5 [7, 11, 17] = none := by
  decide +kernel

theorem shape_8524 : search 172 [2015584, 2034074, 6027914] 4 487 7 17 5 9 [7, 11, 17] =
    (((((search 171 [2015584, 2034074, 6027914] 5 487 7 17 5 9 [7, 11, 17] ++ search 171 [2015584, 2034074, 6027914] 5 1783 6 16 5 9 [6, 8, 16]) ++ search 171 [2015584, 2034074, 6027914] 5 3079 5 13 5 9 [5, 5, 15]) ++ search 171 [2015584, 2034074, 6027914] 5 4375 4 8 5 9 [4, 2, 14]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8524]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8524_0, step_8524_1, step_8524_2, step_8524_3, step_8524_4, step_8524_5]

theorem empty_8524 : search 172 [2015584, 2034074, 6027914] 4 487 7 17 5 9 [7, 11, 17] = [] := by
  rw [shape_8524]
  rw [leaf_8525, leaf_8526, leaf_8527, leaf_8528]
  rfl
