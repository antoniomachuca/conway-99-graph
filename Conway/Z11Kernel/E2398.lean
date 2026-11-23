import Conway.Z11Kernel
import Conway.Z11Kernel.L2399
import Conway.Z11Kernel.L2400
import Conway.Z11Kernel.E2401
import Conway.Z11Kernel.E2472
import Conway.Z11Kernel.L2540
import Conway.Z11Kernel.L2541

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2398 : rowOpen [2015584] 5 2594 10 26 [10] = true := by
  decide +kernel

theorem step_2398_0 : step 0 [2015584] 5 2594 10 26 5 [10] = some (6, 2594, 10, 26, 5, [10]) := by
  decide +kernel

theorem step_2398_1 : step 1 [2015584] 5 2594 10 26 5 [10] = some (6, 10370, 9, 25, 5, [9]) := by
  decide +kernel

theorem step_2398_2 : step 2 [2015584] 5 2594 10 26 5 [10] = some (6, 18146, 8, 22, 5, [8]) := by
  decide +kernel

theorem step_2398_3 : step 3 [2015584] 5 2594 10 26 5 [10] = some (6, 25922, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_2398_4 : step 4 [2015584] 5 2594 10 26 5 [10] = some (6, 33698, 6, 10, 5, [6]) := by
  decide +kernel

theorem step_2398_5 : step 5 [2015584] 5 2594 10 26 5 [10] = some (6, 41474, 5, 1, 5, [5]) := by
  decide +kernel

theorem shape_2398 : search 186 [2015584] 5 2594 10 26 5 9 [10] =
    (((((search 185 [2015584] 6 2594 10 26 5 9 [10] ++ search 185 [2015584] 6 10370 9 25 5 9 [9]) ++ search 185 [2015584] 6 18146 8 22 5 9 [8]) ++ search 185 [2015584] 6 25922 7 17 5 9 [7]) ++ search 185 [2015584] 6 33698 6 10 5 9 [6]) ++ search 185 [2015584] 6 41474 5 1 5 9 [5]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2398]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2398_0, step_2398_1, step_2398_2, step_2398_3, step_2398_4, step_2398_5]

theorem empty_2398 : search 186 [2015584] 5 2594 10 26 5 9 [10] = [] := by
  rw [shape_2398]
  rw [leaf_2399, leaf_2400, empty_2401, empty_2472, leaf_2540, leaf_2541]
  rfl
