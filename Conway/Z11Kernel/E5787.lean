import Conway.Z11Kernel
import Conway.Z11Kernel.L5788
import Conway.Z11Kernel.L5789
import Conway.Z11Kernel.E5790

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5787 : rowOpen [2015584, 4225394] 8 477362 2 4 [2, 4] = true := by
  decide +kernel

theorem step_5787_0 : step 0 [2015584, 4225394] 8 477362 2 4 5 [2, 4] = some (9, 477362, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_5787_1 : step 1 [2015584, 4225394] 8 477362 2 4 5 [2, 4] = some (9, 2156978, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_5787_2 : step 2 [2015584, 4225394] 8 477362 2 4 5 [2, 4] = some (9, 3836594, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5787_3 : step 3 [2015584, 4225394] 8 477362 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5787_4 : step 4 [2015584, 4225394] 8 477362 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5787_5 : step 5 [2015584, 4225394] 8 477362 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_5787 : search 175 [2015584, 4225394] 8 477362 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4225394] 9 477362 2 4 5 9 [2, 4] ++ search 174 [2015584, 4225394] 9 2156978 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4225394] 9 3836594 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5787]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5787_0, step_5787_1, step_5787_2, step_5787_3, step_5787_4, step_5787_5]

theorem empty_5787 : search 175 [2015584, 4225394] 8 477362 2 4 5 9 [2, 4] = [] := by
  rw [shape_5787]
  rw [leaf_5788, leaf_5789, empty_5790]
  rfl
