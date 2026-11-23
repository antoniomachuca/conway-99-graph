import Conway.Z11Kernel
import Conway.Z11Kernel.L8062
import Conway.Z11Kernel.L8063
import Conway.Z11Kernel.L8064
import Conway.Z11Kernel.L8065
import Conway.Z11Kernel.E8066

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8061 : rowOpen [2015584, 3479114] 7 103898 6 20 [6, 4] = true := by
  decide +kernel

theorem step_8061_0 : step 0 [2015584, 3479114] 7 103898 6 20 5 [6, 4] = some (8, 103898, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_8061_1 : step 1 [2015584, 3479114] 7 103898 6 20 5 [6, 4] = some (8, 383834, 5, 19, 5, [5, 4]) := by
  decide +kernel

theorem step_8061_2 : step 2 [2015584, 3479114] 7 103898 6 20 5 [6, 4] = some (8, 663770, 4, 16, 5, [4, 4]) := by
  decide +kernel

theorem step_8061_3 : step 3 [2015584, 3479114] 7 103898 6 20 5 [6, 4] = some (8, 943706, 3, 11, 5, [3, 4]) := by
  decide +kernel

theorem step_8061_4 : step 4 [2015584, 3479114] 7 103898 6 20 5 [6, 4] = some (8, 1223642, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_8061_5 : step 5 [2015584, 3479114] 7 103898 6 20 5 [6, 4] = none := by
  decide +kernel

theorem shape_8061 : search 176 [2015584, 3479114] 7 103898 6 20 5 9 [6, 4] =
    (((((search 175 [2015584, 3479114] 8 103898 6 20 5 9 [6, 4] ++ search 175 [2015584, 3479114] 8 383834 5 19 5 9 [5, 4]) ++ search 175 [2015584, 3479114] 8 663770 4 16 5 9 [4, 4]) ++ search 175 [2015584, 3479114] 8 943706 3 11 5 9 [3, 4]) ++ search 175 [2015584, 3479114] 8 1223642 2 4 5 9 [2, 4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8061]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8061_0, step_8061_1, step_8061_2, step_8061_3, step_8061_4, step_8061_5]

theorem empty_8061 : search 176 [2015584, 3479114] 7 103898 6 20 5 9 [6, 4] = [] := by
  rw [shape_8061]
  rw [leaf_8062, leaf_8063, leaf_8064, leaf_8065, empty_8066]
  rfl
