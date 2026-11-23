import Conway.Z11Kernel
import Conway.Z11Kernel.L8112
import Conway.Z11Kernel.L8113
import Conway.Z11Kernel.E8114

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8111 : rowOpen [2015584, 679754] 7 103898 6 20 [6, 4] = true := by
  decide +kernel

theorem step_8111_0 : step 0 [2015584, 679754] 7 103898 6 20 5 [6, 4] = some (8, 103898, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_8111_1 : step 1 [2015584, 679754] 7 103898 6 20 5 [6, 4] = some (8, 383834, 5, 19, 5, [5, 2]) := by
  decide +kernel

theorem step_8111_2 : step 2 [2015584, 679754] 7 103898 6 20 5 [6, 4] = some (8, 663770, 4, 16, 5, [4, 0]) := by
  decide +kernel

theorem step_8111_3 : step 3 [2015584, 679754] 7 103898 6 20 5 [6, 4] = none := by
  decide +kernel

theorem step_8111_4 : step 4 [2015584, 679754] 7 103898 6 20 5 [6, 4] = none := by
  decide +kernel

theorem step_8111_5 : step 5 [2015584, 679754] 7 103898 6 20 5 [6, 4] = none := by
  decide +kernel

theorem shape_8111 : search 176 [2015584, 679754] 7 103898 6 20 5 9 [6, 4] =
    (((((search 175 [2015584, 679754] 8 103898 6 20 5 9 [6, 4] ++ search 175 [2015584, 679754] 8 383834 5 19 5 9 [5, 2]) ++ search 175 [2015584, 679754] 8 663770 4 16 5 9 [4, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8111]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8111_0, step_8111_1, step_8111_2, step_8111_3, step_8111_4, step_8111_5]

theorem empty_8111 : search 176 [2015584, 679754] 7 103898 6 20 5 9 [6, 4] = [] := by
  rw [shape_8111]
  rw [leaf_8112, leaf_8113, empty_8114]
  rfl
