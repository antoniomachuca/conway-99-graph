import Conway.Z11Kernel
import Conway.Z11Kernel.L3054
import Conway.Z11Kernel.L3055
import Conway.Z11Kernel.E3056
import Conway.Z11Kernel.L3098
import Conway.Z11Kernel.E3099

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3053 : rowOpen [2015584] 7 103898 6 20 [6] = true := by
  decide +kernel

theorem step_3053_0 : step 0 [2015584] 7 103898 6 20 5 [6] = some (8, 103898, 6, 20, 5, [6]) := by
  decide +kernel

theorem step_3053_1 : step 1 [2015584] 7 103898 6 20 5 [6] = some (8, 383834, 5, 19, 5, [5]) := by
  decide +kernel

theorem step_3053_2 : step 2 [2015584] 7 103898 6 20 5 [6] = some (8, 663770, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_3053_3 : step 3 [2015584] 7 103898 6 20 5 [6] = some (8, 943706, 3, 11, 5, [3]) := by
  decide +kernel

theorem step_3053_4 : step 4 [2015584] 7 103898 6 20 5 [6] = some (8, 1223642, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_3053_5 : step 5 [2015584] 7 103898 6 20 5 [6] = none := by
  decide +kernel

theorem shape_3053 : search 184 [2015584] 7 103898 6 20 5 9 [6] =
    (((((search 183 [2015584] 8 103898 6 20 5 9 [6] ++ search 183 [2015584] 8 383834 5 19 5 9 [5]) ++ search 183 [2015584] 8 663770 4 16 5 9 [4]) ++ search 183 [2015584] 8 943706 3 11 5 9 [3]) ++ search 183 [2015584] 8 1223642 2 4 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3053]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3053_0, step_3053_1, step_3053_2, step_3053_3, step_3053_4, step_3053_5]

theorem empty_3053 : search 184 [2015584] 7 103898 6 20 5 9 [6] = [] := by
  rw [shape_3053]
  rw [leaf_3054, leaf_3055, empty_3056, leaf_3098, empty_3099]
  rfl
