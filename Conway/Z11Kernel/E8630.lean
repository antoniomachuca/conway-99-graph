import Conway.Z11Kernel
import Conway.Z11Kernel.L8631
import Conway.Z11Kernel.L8632
import Conway.Z11Kernel.L8633
import Conway.Z11Kernel.L8634
import Conway.Z11Kernel.L8635

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8630 : rowOpen [2015584, 3750194] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_8630_0 : step 0 [2015584, 3750194] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_8630_1 : step 1 [2015584, 3750194] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 14]) := by
  decide +kernel

theorem step_8630_2 : step 2 [2015584, 3750194] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 10]) := by
  decide +kernel

theorem step_8630_3 : step 3 [2015584, 3750194] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 6]) := by
  decide +kernel

theorem step_8630_4 : step 4 [2015584, 3750194] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 2]) := by
  decide +kernel

theorem step_8630_5 : step 5 [2015584, 3750194] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_8630 : search 180 [2015584, 3750194] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 3750194] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 3750194] 4 290 9 23 5 9 [7, 14]) ++ search 179 [2015584, 3750194] 4 506 8 20 5 9 [6, 10]) ++ search 179 [2015584, 3750194] 4 722 7 15 5 9 [5, 6]) ++ search 179 [2015584, 3750194] 4 938 6 8 5 9 [4, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8630]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8630_0, step_8630_1, step_8630_2, step_8630_3, step_8630_4, step_8630_5]

theorem empty_8630 : search 180 [2015584, 3750194] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_8630]
  rw [leaf_8631, leaf_8632, leaf_8633, leaf_8634, leaf_8635]
  rfl
