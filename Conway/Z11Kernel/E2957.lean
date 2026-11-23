import Conway.Z11Kernel
import Conway.Z11Kernel.L2958
import Conway.Z11Kernel.E2959
import Conway.Z11Kernel.L2977

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2957 : rowOpen [2015584, 2684234] 7 58970 4 10 [4, 6] = true := by
  decide +kernel

theorem step_2957_0 : step 0 [2015584, 2684234] 7 58970 4 10 5 [4, 6] = some (8, 58970, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_2957_1 : step 1 [2015584, 2684234] 7 58970 4 10 5 [4, 6] = some (8, 338906, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_2957_2 : step 2 [2015584, 2684234] 7 58970 4 10 5 [4, 6] = some (8, 618842, 2, 6, 5, [2, 0]) := by
  decide +kernel

theorem step_2957_3 : step 3 [2015584, 2684234] 7 58970 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_2957_4 : step 4 [2015584, 2684234] 7 58970 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_2957_5 : step 5 [2015584, 2684234] 7 58970 4 10 5 [4, 6] = none := by
  decide +kernel

theorem shape_2957 : search 176 [2015584, 2684234] 7 58970 4 10 5 9 [4, 6] =
    (((((search 175 [2015584, 2684234] 8 58970 4 10 5 9 [4, 6] ++ search 175 [2015584, 2684234] 8 338906 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2684234] 8 618842 2 6 5 9 [2, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2957]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2957_0, step_2957_1, step_2957_2, step_2957_3, step_2957_4, step_2957_5]

theorem empty_2957 : search 176 [2015584, 2684234] 7 58970 4 10 5 9 [4, 6] = [] := by
  rw [shape_2957]
  rw [leaf_2958, empty_2959, leaf_2977]
  rfl
