import Conway.Z11Kernel
import Conway.Z11Kernel.L4589
import Conway.Z11Kernel.L4590
import Conway.Z11Kernel.E4591

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4588 : rowOpen [2015584, 4115234] 8 587522 2 4 [2, 4] = true := by
  decide +kernel

theorem step_4588_0 : step 0 [2015584, 4115234] 8 587522 2 4 5 [2, 4] = some (9, 587522, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4588_1 : step 1 [2015584, 4115234] 8 587522 2 4 5 [2, 4] = some (9, 2267138, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_4588_2 : step 2 [2015584, 4115234] 8 587522 2 4 5 [2, 4] = some (9, 3946754, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_4588_3 : step 3 [2015584, 4115234] 8 587522 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_4588_4 : step 4 [2015584, 4115234] 8 587522 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_4588_5 : step 5 [2015584, 4115234] 8 587522 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_4588 : search 175 [2015584, 4115234] 8 587522 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4115234] 9 587522 2 4 5 9 [2, 4] ++ search 174 [2015584, 4115234] 9 2267138 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4115234] 9 3946754 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4588]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4588_0, step_4588_1, step_4588_2, step_4588_3, step_4588_4, step_4588_5]

theorem empty_4588 : search 175 [2015584, 4115234] 8 587522 2 4 5 9 [2, 4] = [] := by
  rw [shape_4588]
  rw [leaf_4589, leaf_4590, empty_4591]
  rfl
