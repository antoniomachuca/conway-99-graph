import Conway.Z11Kernel
import Conway.Z11Kernel.L4473
import Conway.Z11Kernel.E4474
import Conway.Z11Kernel.E4617
import Conway.Z11Kernel.L4884
import Conway.Z11Kernel.E4885
import Conway.Z11Kernel.L5031

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4472 : rowOpen [2015584] 5 1730 9 25 [9] = true := by
  decide +kernel

theorem step_4472_0 : step 0 [2015584] 5 1730 9 25 5 [9] = some (6, 1730, 9, 25, 5, [9]) := by
  decide +kernel

theorem step_4472_1 : step 1 [2015584] 5 1730 9 25 5 [9] = some (6, 9506, 8, 24, 5, [8]) := by
  decide +kernel

theorem step_4472_2 : step 2 [2015584] 5 1730 9 25 5 [9] = some (6, 17282, 7, 21, 5, [7]) := by
  decide +kernel

theorem step_4472_3 : step 3 [2015584] 5 1730 9 25 5 [9] = some (6, 25058, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_4472_4 : step 4 [2015584] 5 1730 9 25 5 [9] = some (6, 32834, 5, 9, 5, [5]) := by
  decide +kernel

theorem step_4472_5 : step 5 [2015584] 5 1730 9 25 5 [9] = some (6, 40610, 4, 0, 5, [4]) := by
  decide +kernel

theorem shape_4472 : search 186 [2015584] 5 1730 9 25 5 9 [9] =
    (((((search 185 [2015584] 6 1730 9 25 5 9 [9] ++ search 185 [2015584] 6 9506 8 24 5 9 [8]) ++ search 185 [2015584] 6 17282 7 21 5 9 [7]) ++ search 185 [2015584] 6 25058 6 16 5 9 [6]) ++ search 185 [2015584] 6 32834 5 9 5 9 [5]) ++ search 185 [2015584] 6 40610 4 0 5 9 [4]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4472]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4472_0, step_4472_1, step_4472_2, step_4472_3, step_4472_4, step_4472_5]

theorem empty_4472 : search 186 [2015584] 5 1730 9 25 5 9 [9] = [] := by
  rw [shape_4472]
  rw [leaf_4473, empty_4474, empty_4617, leaf_4884, empty_4885, leaf_5031]
  rfl
