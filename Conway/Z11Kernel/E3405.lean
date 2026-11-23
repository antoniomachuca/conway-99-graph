import Conway.Z11Kernel
import Conway.Z11Kernel.L3406
import Conway.Z11Kernel.L3407
import Conway.Z11Kernel.L3408
import Conway.Z11Kernel.E3409

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3405 : rowOpen [2015584, 3844154] 7 18794 5 13 [5, 7] = true := by
  decide +kernel

theorem step_3405_0 : step 0 [2015584, 3844154] 7 18794 5 13 5 [5, 7] = some (8, 18794, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_3405_1 : step 1 [2015584, 3844154] 7 18794 5 13 5 [5, 7] = some (8, 298730, 4, 12, 5, [4, 6]) := by
  decide +kernel

theorem step_3405_2 : step 2 [2015584, 3844154] 7 18794 5 13 5 [5, 7] = some (8, 578666, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_3405_3 : step 3 [2015584, 3844154] 7 18794 5 13 5 [5, 7] = some (8, 858602, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3405_4 : step 4 [2015584, 3844154] 7 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_3405_5 : step 5 [2015584, 3844154] 7 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_3405 : search 176 [2015584, 3844154] 7 18794 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 3844154] 8 18794 5 13 5 9 [5, 7] ++ search 175 [2015584, 3844154] 8 298730 4 12 5 9 [4, 6]) ++ search 175 [2015584, 3844154] 8 578666 3 9 5 9 [3, 5]) ++ search 175 [2015584, 3844154] 8 858602 2 4 5 9 [2, 4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3405]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3405_0, step_3405_1, step_3405_2, step_3405_3, step_3405_4, step_3405_5]

theorem empty_3405 : search 176 [2015584, 3844154] 7 18794 5 13 5 9 [5, 7] = [] := by
  rw [shape_3405]
  rw [leaf_3406, leaf_3407, leaf_3408, empty_3409]
  rfl
