import Conway.Z11Kernel
import Conway.Z11Kernel.L7642
import Conway.Z11Kernel.L7643
import Conway.Z11Kernel.E7644

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7641 : rowOpen [2015584] 8 703082 2 4 [2] = true := by
  decide +kernel

theorem step_7641_0 : step 0 [2015584] 8 703082 2 4 5 [2] = some (9, 703082, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_7641_1 : step 1 [2015584] 8 703082 2 4 5 [2] = some (9, 2382698, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_7641_2 : step 2 [2015584] 8 703082 2 4 5 [2] = some (9, 4062314, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_7641_3 : step 3 [2015584] 8 703082 2 4 5 [2] = none := by
  decide +kernel

theorem step_7641_4 : step 4 [2015584] 8 703082 2 4 5 [2] = none := by
  decide +kernel

theorem step_7641_5 : step 5 [2015584] 8 703082 2 4 5 [2] = none := by
  decide +kernel

theorem shape_7641 : search 183 [2015584] 8 703082 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 703082 2 4 5 9 [2] ++ search 182 [2015584] 9 2382698 1 3 5 9 [1]) ++ search 182 [2015584] 9 4062314 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7641]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7641_0, step_7641_1, step_7641_2, step_7641_3, step_7641_4, step_7641_5]

theorem empty_7641 : search 183 [2015584] 8 703082 2 4 5 9 [2] = [] := by
  rw [shape_7641]
  rw [leaf_7642, leaf_7643, empty_7644]
  rfl
