import Conway.Z11Kernel
import Conway.Z11Kernel.L3629
import Conway.Z11Kernel.E3630
import Conway.Z11Kernel.L3687
import Conway.Z11Kernel.E3688
import Conway.Z11Kernel.L3798

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3628 : rowOpen [2015584] 6 11882 7 19 [7] = true := by
  decide +kernel

theorem step_3628_0 : step 0 [2015584] 6 11882 7 19 5 [7] = some (7, 11882, 7, 19, 5, [7]) := by
  decide +kernel

theorem step_3628_1 : step 1 [2015584] 6 11882 7 19 5 [7] = some (7, 58538, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_3628_2 : step 2 [2015584] 6 11882 7 19 5 [7] = some (7, 105194, 5, 15, 5, [5]) := by
  decide +kernel

theorem step_3628_3 : step 3 [2015584] 6 11882 7 19 5 [7] = some (7, 151850, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_3628_4 : step 4 [2015584] 6 11882 7 19 5 [7] = some (7, 198506, 3, 3, 5, [3]) := by
  decide +kernel

theorem step_3628_5 : step 5 [2015584] 6 11882 7 19 5 [7] = none := by
  decide +kernel

theorem shape_3628 : search 185 [2015584] 6 11882 7 19 5 9 [7] =
    (((((search 184 [2015584] 7 11882 7 19 5 9 [7] ++ search 184 [2015584] 7 58538 6 18 5 9 [6]) ++ search 184 [2015584] 7 105194 5 15 5 9 [5]) ++ search 184 [2015584] 7 151850 4 10 5 9 [4]) ++ search 184 [2015584] 7 198506 3 3 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3628]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3628_0, step_3628_1, step_3628_2, step_3628_3, step_3628_4, step_3628_5]

theorem empty_3628 : search 185 [2015584] 6 11882 7 19 5 9 [7] = [] := by
  rw [shape_3628]
  rw [leaf_3629, empty_3630, leaf_3687, empty_3688, leaf_3798]
  rfl
