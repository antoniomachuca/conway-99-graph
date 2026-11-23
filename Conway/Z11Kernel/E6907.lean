import Conway.Z11Kernel
import Conway.Z11Kernel.L6908
import Conway.Z11Kernel.L6909
import Conway.Z11Kernel.L6910

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6907 : rowOpen [2015584, 2307314, 5754674] 3 85 9 25 [9, 18, 18] = true := by
  decide +kernel

theorem step_6907_0 : step 0 [2015584, 2307314, 5754674] 3 85 9 25 5 [9, 18, 18] = some (4, 85, 9, 25, 5, [9, 18, 18]) := by
  decide +kernel

theorem step_6907_1 : step 1 [2015584, 2307314, 5754674] 3 85 9 25 5 [9, 18, 18] = none := by
  decide +kernel

theorem step_6907_2 : step 2 [2015584, 2307314, 5754674] 3 85 9 25 5 [9, 18, 18] = some (4, 517, 7, 19, 5, [7, 14, 14]) := by
  decide +kernel

theorem step_6907_3 : step 3 [2015584, 2307314, 5754674] 3 85 9 25 5 [9, 18, 18] = none := by
  decide +kernel

theorem step_6907_4 : step 4 [2015584, 2307314, 5754674] 3 85 9 25 5 [9, 18, 18] = some (4, 949, 5, 5, 5, [5, 10, 10]) := by
  decide +kernel

theorem step_6907_5 : step 5 [2015584, 2307314, 5754674] 3 85 9 25 5 [9, 18, 18] = none := by
  decide +kernel

theorem shape_6907 : search 173 [2015584, 2307314, 5754674] 3 85 9 25 5 9 [9, 18, 18] =
    (((((search 172 [2015584, 2307314, 5754674] 4 85 9 25 5 9 [9, 18, 18] ++ []) ++ search 172 [2015584, 2307314, 5754674] 4 517 7 19 5 9 [7, 14, 14]) ++ []) ++ search 172 [2015584, 2307314, 5754674] 4 949 5 5 5 9 [5, 10, 10]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6907]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6907_0, step_6907_1, step_6907_2, step_6907_3, step_6907_4, step_6907_5]

theorem empty_6907 : search 173 [2015584, 2307314, 5754674] 3 85 9 25 5 9 [9, 18, 18] = [] := by
  rw [shape_6907]
  rw [leaf_6908, leaf_6909, leaf_6910]
  rfl
