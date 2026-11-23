import Conway.Z11Kernel
import Conway.Z11Kernel.E3265
import Conway.Z11Kernel.L3278

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3264 : rowOpen [2015584, 4543994] 7 158762 2 4 [2, 4] = true := by
  decide +kernel

theorem step_3264_0 : step 0 [2015584, 4543994] 7 158762 2 4 5 [2, 4] = some (8, 158762, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3264_1 : step 1 [2015584, 4543994] 7 158762 2 4 5 [2, 4] = some (8, 438698, 1, 3, 5, [1, 0]) := by
  decide +kernel

theorem step_3264_2 : step 2 [2015584, 4543994] 7 158762 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3264_3 : step 3 [2015584, 4543994] 7 158762 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3264_4 : step 4 [2015584, 4543994] 7 158762 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3264_5 : step 5 [2015584, 4543994] 7 158762 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_3264 : search 176 [2015584, 4543994] 7 158762 2 4 5 9 [2, 4] =
    (((((search 175 [2015584, 4543994] 8 158762 2 4 5 9 [2, 4] ++ search 175 [2015584, 4543994] 8 438698 1 3 5 9 [1, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3264]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3264_0, step_3264_1, step_3264_2, step_3264_3, step_3264_4, step_3264_5]

theorem empty_3264 : search 176 [2015584, 4543994] 7 158762 2 4 5 9 [2, 4] = [] := by
  rw [shape_3264]
  rw [empty_3265, leaf_3278]
  rfl
