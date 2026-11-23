import Conway.Z11Kernel
import Conway.Z11Kernel.L7494
import Conway.Z11Kernel.L7495
import Conway.Z11Kernel.L7496
import Conway.Z11Kernel.E7497
import Conway.Z11Kernel.L7516

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7493 : rowOpen [2015584, 2124794] 7 58538 6 18 [6, 6] = true := by
  decide +kernel

theorem step_7493_0 : step 0 [2015584, 2124794] 7 58538 6 18 5 [6, 6] = some (8, 58538, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_7493_1 : step 1 [2015584, 2124794] 7 58538 6 18 5 [6, 6] = some (8, 338474, 5, 17, 5, [5, 5]) := by
  decide +kernel

theorem step_7493_2 : step 2 [2015584, 2124794] 7 58538 6 18 5 [6, 6] = some (8, 618410, 4, 14, 5, [4, 4]) := by
  decide +kernel

theorem step_7493_3 : step 3 [2015584, 2124794] 7 58538 6 18 5 [6, 6] = some (8, 898346, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_7493_4 : step 4 [2015584, 2124794] 7 58538 6 18 5 [6, 6] = some (8, 1178282, 2, 2, 5, [2, 2]) := by
  decide +kernel

theorem step_7493_5 : step 5 [2015584, 2124794] 7 58538 6 18 5 [6, 6] = none := by
  decide +kernel

theorem shape_7493 : search 176 [2015584, 2124794] 7 58538 6 18 5 9 [6, 6] =
    (((((search 175 [2015584, 2124794] 8 58538 6 18 5 9 [6, 6] ++ search 175 [2015584, 2124794] 8 338474 5 17 5 9 [5, 5]) ++ search 175 [2015584, 2124794] 8 618410 4 14 5 9 [4, 4]) ++ search 175 [2015584, 2124794] 8 898346 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2124794] 8 1178282 2 2 5 9 [2, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7493]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7493_0, step_7493_1, step_7493_2, step_7493_3, step_7493_4, step_7493_5]

theorem empty_7493 : search 176 [2015584, 2124794] 7 58538 6 18 5 9 [6, 6] = [] := by
  rw [shape_7493]
  rw [leaf_7494, leaf_7495, leaf_7496, empty_7497, leaf_7516]
  rfl
