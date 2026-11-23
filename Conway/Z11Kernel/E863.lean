import Conway.Z11Kernel
import Conway.Z11Kernel.L864
import Conway.Z11Kernel.L865
import Conway.Z11Kernel.L866

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_863 : rowOpen [337734] 6 19491 3 5 [2] = true := by
  decide +kernel

theorem step_863_0 : step 0 [337734] 6 19491 3 5 5 [2] = some (7, 19491, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_863_1 : step 1 [337734] 6 19491 3 5 5 [2] = some (7, 66147, 2, 4, 5, [1]) := by
  decide +kernel

theorem step_863_2 : step 2 [337734] 6 19491 3 5 5 [2] = some (7, 112803, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_863_3 : step 3 [337734] 6 19491 3 5 5 [2] = none := by
  decide +kernel

theorem step_863_4 : step 4 [337734] 6 19491 3 5 5 [2] = none := by
  decide +kernel

theorem step_863_5 : step 5 [337734] 6 19491 3 5 5 [2] = none := by
  decide +kernel

theorem shape_863 : search 185 [337734] 6 19491 3 5 5 9 [2] =
    (((((search 184 [337734] 7 19491 3 5 5 9 [2] ++ search 184 [337734] 7 66147 2 4 5 9 [1]) ++ search 184 [337734] 7 112803 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_863]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_863_0, step_863_1, step_863_2, step_863_3, step_863_4, step_863_5]

theorem empty_863 : search 185 [337734] 6 19491 3 5 5 9 [2] = [] := by
  rw [shape_863]
  rw [leaf_864, leaf_865, leaf_866]
  rfl
