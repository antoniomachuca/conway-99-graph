import Conway.Z11Kernel
import Conway.Z11Kernel.L6408
import Conway.Z11Kernel.E6409

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6407 : rowOpen [2015584, 5152034] 8 1230338 1 1 [1, 3] = true := by
  decide +kernel

theorem step_6407_0 : step 0 [2015584, 5152034] 8 1230338 1 1 5 [1, 3] = some (9, 1230338, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_6407_1 : step 1 [2015584, 5152034] 8 1230338 1 1 5 [1, 3] = some (9, 2909954, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_6407_2 : step 2 [2015584, 5152034] 8 1230338 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_6407_3 : step 3 [2015584, 5152034] 8 1230338 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_6407_4 : step 4 [2015584, 5152034] 8 1230338 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_6407_5 : step 5 [2015584, 5152034] 8 1230338 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_6407 : search 175 [2015584, 5152034] 8 1230338 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5152034] 9 1230338 1 1 5 9 [1, 3] ++ search 174 [2015584, 5152034] 9 2909954 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6407]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6407_0, step_6407_1, step_6407_2, step_6407_3, step_6407_4, step_6407_5]

theorem empty_6407 : search 175 [2015584, 5152034] 8 1230338 1 1 5 9 [1, 3] = [] := by
  rw [shape_6407]
  rw [leaf_6408, empty_6409]
  rfl
