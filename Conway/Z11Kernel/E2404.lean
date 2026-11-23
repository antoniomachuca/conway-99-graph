import Conway.Z11Kernel
import Conway.Z11Kernel.L2405
import Conway.Z11Kernel.L2406
import Conway.Z11Kernel.L2407
import Conway.Z11Kernel.E2408
import Conway.Z11Kernel.L2428

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2404 : rowOpen [2015584] 7 111458 6 18 [6] = true := by
  decide +kernel

theorem step_2404_0 : step 0 [2015584] 7 111458 6 18 5 [6] = some (8, 111458, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_2404_1 : step 1 [2015584] 7 111458 6 18 5 [6] = some (8, 391394, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_2404_2 : step 2 [2015584] 7 111458 6 18 5 [6] = some (8, 671330, 4, 14, 5, [4]) := by
  decide +kernel

theorem step_2404_3 : step 3 [2015584] 7 111458 6 18 5 [6] = some (8, 951266, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_2404_4 : step 4 [2015584] 7 111458 6 18 5 [6] = some (8, 1231202, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_2404_5 : step 5 [2015584] 7 111458 6 18 5 [6] = none := by
  decide +kernel

theorem shape_2404 : search 184 [2015584] 7 111458 6 18 5 9 [6] =
    (((((search 183 [2015584] 8 111458 6 18 5 9 [6] ++ search 183 [2015584] 8 391394 5 17 5 9 [5]) ++ search 183 [2015584] 8 671330 4 14 5 9 [4]) ++ search 183 [2015584] 8 951266 3 9 5 9 [3]) ++ search 183 [2015584] 8 1231202 2 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2404]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2404_0, step_2404_1, step_2404_2, step_2404_3, step_2404_4, step_2404_5]

theorem empty_2404 : search 184 [2015584] 7 111458 6 18 5 9 [6] = [] := by
  rw [shape_2404]
  rw [leaf_2405, leaf_2406, leaf_2407, empty_2408, leaf_2428]
  rfl
