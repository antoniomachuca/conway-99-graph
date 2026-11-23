import Conway.Z11Kernel
import Conway.Z11Kernel.L6569
import Conway.Z11Kernel.L6570
import Conway.Z11Kernel.E6571

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6568 : rowOpen [2015584, 3946754] 7 196130 4 8 [4, 8] = true := by
  decide +kernel

theorem step_6568_0 : step 0 [2015584, 3946754] 7 196130 4 8 5 [4, 8] = some (8, 196130, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_6568_1 : step 1 [2015584, 3946754] 7 196130 4 8 5 [4, 8] = some (8, 476066, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_6568_2 : step 2 [2015584, 3946754] 7 196130 4 8 5 [4, 8] = some (8, 756002, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6568_3 : step 3 [2015584, 3946754] 7 196130 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_6568_4 : step 4 [2015584, 3946754] 7 196130 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_6568_5 : step 5 [2015584, 3946754] 7 196130 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_6568 : search 176 [2015584, 3946754] 7 196130 4 8 5 9 [4, 8] =
    (((((search 175 [2015584, 3946754] 8 196130 4 8 5 9 [4, 8] ++ search 175 [2015584, 3946754] 8 476066 3 7 5 9 [3, 6]) ++ search 175 [2015584, 3946754] 8 756002 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6568]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6568_0, step_6568_1, step_6568_2, step_6568_3, step_6568_4, step_6568_5]

theorem empty_6568 : search 176 [2015584, 3946754] 7 196130 4 8 5 9 [4, 8] = [] := by
  rw [shape_6568]
  rw [leaf_6569, leaf_6570, empty_6571]
  rfl
