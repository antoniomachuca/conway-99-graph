import Conway.Z11Kernel
import Conway.Z11Kernel.E5819
import Conway.Z11Kernel.L5864
import Conway.Z11Kernel.L5865
import Conway.Z11Kernel.E5866

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5818 : rowOpen [2015584] 7 119666 3 9 [3] = true := by
  decide +kernel

theorem step_5818_0 : step 0 [2015584] 7 119666 3 9 5 [3] = some (8, 119666, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_5818_1 : step 1 [2015584] 7 119666 3 9 5 [3] = some (8, 399602, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_5818_2 : step 2 [2015584] 7 119666 3 9 5 [3] = some (8, 679538, 1, 5, 5, [1]) := by
  decide +kernel

theorem step_5818_3 : step 3 [2015584] 7 119666 3 9 5 [3] = some (8, 959474, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5818_4 : step 4 [2015584] 7 119666 3 9 5 [3] = none := by
  decide +kernel

theorem step_5818_5 : step 5 [2015584] 7 119666 3 9 5 [3] = none := by
  decide +kernel

theorem shape_5818 : search 184 [2015584] 7 119666 3 9 5 9 [3] =
    (((((search 183 [2015584] 8 119666 3 9 5 9 [3] ++ search 183 [2015584] 8 399602 2 8 5 9 [2]) ++ search 183 [2015584] 8 679538 1 5 5 9 [1]) ++ search 183 [2015584] 8 959474 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5818]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5818_0, step_5818_1, step_5818_2, step_5818_3, step_5818_4, step_5818_5]

theorem empty_5818 : search 184 [2015584] 7 119666 3 9 5 9 [3] = [] := by
  rw [shape_5818]
  rw [empty_5819, leaf_5864, leaf_5865, empty_5866]
  rfl
