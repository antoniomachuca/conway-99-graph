import Conway.Z11Kernel
import Conway.Z11Kernel.L802
import Conway.Z11Kernel.L803
import Conway.Z11Kernel.E804
import Conway.Z11Kernel.L808

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_801 : rowOpen [337734] 5 4119 5 9 [4] = true := by
  decide +kernel

theorem step_801_0 : step 0 [337734] 5 4119 5 9 5 [4] = some (6, 4119, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_801_1 : step 1 [337734] 5 4119 5 9 5 [4] = some (6, 11895, 4, 8, 5, [3]) := by
  decide +kernel

theorem step_801_2 : step 2 [337734] 5 4119 5 9 5 [4] = some (6, 19671, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_801_3 : step 3 [337734] 5 4119 5 9 5 [4] = some (6, 27447, 2, 0, 5, [1]) := by
  decide +kernel

theorem step_801_4 : step 4 [337734] 5 4119 5 9 5 [4] = none := by
  decide +kernel

theorem step_801_5 : step 5 [337734] 5 4119 5 9 5 [4] = none := by
  decide +kernel

theorem shape_801 : search 186 [337734] 5 4119 5 9 5 9 [4] =
    (((((search 185 [337734] 6 4119 5 9 5 9 [4] ++ search 185 [337734] 6 11895 4 8 5 9 [3]) ++ search 185 [337734] 6 19671 3 5 5 9 [2]) ++ search 185 [337734] 6 27447 2 0 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_801]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_801_0, step_801_1, step_801_2, step_801_3, step_801_4, step_801_5]

theorem empty_801 : search 186 [337734] 5 4119 5 9 5 9 [4] = [] := by
  rw [shape_801]
  rw [leaf_802, leaf_803, empty_804, leaf_808]
  rfl
