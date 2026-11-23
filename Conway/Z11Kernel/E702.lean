import Conway.Z11Kernel
import Conway.Z11Kernel.E703
import Conway.Z11Kernel.E708
import Conway.Z11Kernel.L713
import Conway.Z11Kernel.E714

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_702 : rowOpen [337734] 5 4179 5 11 [4] = true := by
  decide +kernel

theorem step_702_0 : step 0 [337734] 5 4179 5 11 5 [4] = some (6, 4179, 5, 11, 5, [4]) := by
  decide +kernel

theorem step_702_1 : step 1 [337734] 5 4179 5 11 5 [4] = some (6, 11955, 4, 10, 5, [3]) := by
  decide +kernel

theorem step_702_2 : step 2 [337734] 5 4179 5 11 5 [4] = some (6, 19731, 3, 7, 5, [2]) := by
  decide +kernel

theorem step_702_3 : step 3 [337734] 5 4179 5 11 5 [4] = some (6, 27507, 2, 2, 5, [1]) := by
  decide +kernel

theorem step_702_4 : step 4 [337734] 5 4179 5 11 5 [4] = none := by
  decide +kernel

theorem step_702_5 : step 5 [337734] 5 4179 5 11 5 [4] = none := by
  decide +kernel

theorem shape_702 : search 186 [337734] 5 4179 5 11 5 9 [4] =
    (((((search 185 [337734] 6 4179 5 11 5 9 [4] ++ search 185 [337734] 6 11955 4 10 5 9 [3]) ++ search 185 [337734] 6 19731 3 7 5 9 [2]) ++ search 185 [337734] 6 27507 2 2 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_702]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_702_0, step_702_1, step_702_2, step_702_3, step_702_4, step_702_5]

theorem empty_702 : search 186 [337734] 5 4179 5 11 5 9 [4] = [] := by
  rw [shape_702]
  rw [empty_703, empty_708, leaf_713, empty_714]
  rfl
