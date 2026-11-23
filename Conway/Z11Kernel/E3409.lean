import Conway.Z11Kernel
import Conway.Z11Kernel.L3410
import Conway.Z11Kernel.L3411
import Conway.Z11Kernel.E3412

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3409 : rowOpen [2015584, 3844154] 8 858602 2 4 [2, 4] = true := by
  decide +kernel

theorem step_3409_0 : step 0 [2015584, 3844154] 8 858602 2 4 5 [2, 4] = some (9, 858602, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3409_1 : step 1 [2015584, 3844154] 8 858602 2 4 5 [2, 4] = some (9, 2538218, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_3409_2 : step 2 [2015584, 3844154] 8 858602 2 4 5 [2, 4] = some (9, 4217834, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3409_3 : step 3 [2015584, 3844154] 8 858602 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3409_4 : step 4 [2015584, 3844154] 8 858602 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3409_5 : step 5 [2015584, 3844154] 8 858602 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_3409 : search 175 [2015584, 3844154] 8 858602 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 3844154] 9 858602 2 4 5 9 [2, 4] ++ search 174 [2015584, 3844154] 9 2538218 1 3 5 9 [1, 2]) ++ search 174 [2015584, 3844154] 9 4217834 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3409]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3409_0, step_3409_1, step_3409_2, step_3409_3, step_3409_4, step_3409_5]

theorem empty_3409 : search 175 [2015584, 3844154] 8 858602 2 4 5 9 [2, 4] = [] := by
  rw [shape_3409]
  rw [leaf_3410, leaf_3411, empty_3412]
  rfl
