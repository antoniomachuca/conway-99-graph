import Conway.Z11Kernel
import Conway.Z11Kernel.E3405
import Conway.Z11Kernel.L3422

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3404 : rowOpen [2015584, 3844154] 6 18794 5 13 [5, 7] = true := by
  decide +kernel

theorem step_3404_0 : step 0 [2015584, 3844154] 6 18794 5 13 5 [5, 7] = some (7, 18794, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_3404_1 : step 1 [2015584, 3844154] 6 18794 5 13 5 [5, 7] = some (7, 65450, 4, 12, 5, [4, 3]) := by
  decide +kernel

theorem step_3404_2 : step 2 [2015584, 3844154] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_3404_3 : step 3 [2015584, 3844154] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_3404_4 : step 4 [2015584, 3844154] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_3404_5 : step 5 [2015584, 3844154] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_3404 : search 177 [2015584, 3844154] 6 18794 5 13 5 9 [5, 7] =
    (((((search 176 [2015584, 3844154] 7 18794 5 13 5 9 [5, 7] ++ search 176 [2015584, 3844154] 7 65450 4 12 5 9 [4, 3]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3404]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3404_0, step_3404_1, step_3404_2, step_3404_3, step_3404_4, step_3404_5]

theorem empty_3404 : search 177 [2015584, 3844154] 6 18794 5 13 5 9 [5, 7] = [] := by
  rw [shape_3404]
  rw [empty_3405, leaf_3422]
  rfl
