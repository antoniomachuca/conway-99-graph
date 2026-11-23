import Conway.Z11Kernel
import Conway.Z11Kernel.L861
import Conway.Z11Kernel.L862
import Conway.Z11Kernel.E863
import Conway.Z11Kernel.L867

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_860 : rowOpen [337734] 5 3939 5 9 [4] = true := by
  decide +kernel

theorem step_860_0 : step 0 [337734] 5 3939 5 9 5 [4] = some (6, 3939, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_860_1 : step 1 [337734] 5 3939 5 9 5 [4] = some (6, 11715, 4, 8, 5, [3]) := by
  decide +kernel

theorem step_860_2 : step 2 [337734] 5 3939 5 9 5 [4] = some (6, 19491, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_860_3 : step 3 [337734] 5 3939 5 9 5 [4] = some (6, 27267, 2, 0, 5, [1]) := by
  decide +kernel

theorem step_860_4 : step 4 [337734] 5 3939 5 9 5 [4] = none := by
  decide +kernel

theorem step_860_5 : step 5 [337734] 5 3939 5 9 5 [4] = none := by
  decide +kernel

theorem shape_860 : search 186 [337734] 5 3939 5 9 5 9 [4] =
    (((((search 185 [337734] 6 3939 5 9 5 9 [4] ++ search 185 [337734] 6 11715 4 8 5 9 [3]) ++ search 185 [337734] 6 19491 3 5 5 9 [2]) ++ search 185 [337734] 6 27267 2 0 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_860]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_860_0, step_860_1, step_860_2, step_860_3, step_860_4, step_860_5]

theorem empty_860 : search 186 [337734] 5 3939 5 9 5 9 [4] = [] := by
  rw [shape_860]
  rw [leaf_861, leaf_862, empty_863, leaf_867]
  rfl
