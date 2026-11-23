import Conway.Z11Kernel
import Conway.Z11Kernel.L3631
import Conway.Z11Kernel.L3632
import Conway.Z11Kernel.L3633
import Conway.Z11Kernel.E3634
import Conway.Z11Kernel.L3686

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3630 : rowOpen [2015584] 7 58538 6 18 [6] = true := by
  decide +kernel

theorem step_3630_0 : step 0 [2015584] 7 58538 6 18 5 [6] = some (8, 58538, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_3630_1 : step 1 [2015584] 7 58538 6 18 5 [6] = some (8, 338474, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_3630_2 : step 2 [2015584] 7 58538 6 18 5 [6] = some (8, 618410, 4, 14, 5, [4]) := by
  decide +kernel

theorem step_3630_3 : step 3 [2015584] 7 58538 6 18 5 [6] = some (8, 898346, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_3630_4 : step 4 [2015584] 7 58538 6 18 5 [6] = some (8, 1178282, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_3630_5 : step 5 [2015584] 7 58538 6 18 5 [6] = none := by
  decide +kernel

theorem shape_3630 : search 184 [2015584] 7 58538 6 18 5 9 [6] =
    (((((search 183 [2015584] 8 58538 6 18 5 9 [6] ++ search 183 [2015584] 8 338474 5 17 5 9 [5]) ++ search 183 [2015584] 8 618410 4 14 5 9 [4]) ++ search 183 [2015584] 8 898346 3 9 5 9 [3]) ++ search 183 [2015584] 8 1178282 2 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3630]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3630_0, step_3630_1, step_3630_2, step_3630_3, step_3630_4, step_3630_5]

theorem empty_3630 : search 184 [2015584] 7 58538 6 18 5 9 [6] = [] := by
  rw [shape_3630]
  rw [leaf_3631, leaf_3632, leaf_3633, empty_3634, leaf_3686]
  rfl
