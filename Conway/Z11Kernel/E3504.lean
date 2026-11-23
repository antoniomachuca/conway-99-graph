import Conway.Z11Kernel
import Conway.Z11Kernel.L3505
import Conway.Z11Kernel.L3506
import Conway.Z11Kernel.E3507

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3504 : rowOpen [2015584, 3999674] 8 703082 2 4 [2, 4] = true := by
  decide +kernel

theorem step_3504_0 : step 0 [2015584, 3999674] 8 703082 2 4 5 [2, 4] = some (9, 703082, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3504_1 : step 1 [2015584, 3999674] 8 703082 2 4 5 [2, 4] = some (9, 2382698, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_3504_2 : step 2 [2015584, 3999674] 8 703082 2 4 5 [2, 4] = some (9, 4062314, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3504_3 : step 3 [2015584, 3999674] 8 703082 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3504_4 : step 4 [2015584, 3999674] 8 703082 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3504_5 : step 5 [2015584, 3999674] 8 703082 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_3504 : search 175 [2015584, 3999674] 8 703082 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 3999674] 9 703082 2 4 5 9 [2, 4] ++ search 174 [2015584, 3999674] 9 2382698 1 3 5 9 [1, 2]) ++ search 174 [2015584, 3999674] 9 4062314 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3504]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3504_0, step_3504_1, step_3504_2, step_3504_3, step_3504_4, step_3504_5]

theorem empty_3504 : search 175 [2015584, 3999674] 8 703082 2 4 5 9 [2, 4] = [] := by
  rw [shape_3504]
  rw [leaf_3505, leaf_3506, empty_3507]
  rfl
