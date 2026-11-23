import Conway.Z11Kernel
import Conway.Z11Kernel.E766
import Conway.Z11Kernel.L774
import Conway.Z11Kernel.L775

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_765 : rowOpen [337734] 4 543 6 12 [4] = true := by
  decide +kernel

theorem step_765_0 : step 0 [337734] 4 543 6 12 5 [4] = some (5, 543, 6, 12, 5, [4]) := by
  decide +kernel

theorem step_765_1 : step 1 [337734] 4 543 6 12 5 [4] = some (5, 1839, 5, 11, 5, [2]) := by
  decide +kernel

theorem step_765_2 : step 2 [337734] 4 543 6 12 5 [4] = some (5, 3135, 4, 8, 5, [0]) := by
  decide +kernel

theorem step_765_3 : step 3 [337734] 4 543 6 12 5 [4] = none := by
  decide +kernel

theorem step_765_4 : step 4 [337734] 4 543 6 12 5 [4] = none := by
  decide +kernel

theorem step_765_5 : step 5 [337734] 4 543 6 12 5 [4] = none := by
  decide +kernel

theorem shape_765 : search 187 [337734] 4 543 6 12 5 9 [4] =
    (((((search 186 [337734] 5 543 6 12 5 9 [4] ++ search 186 [337734] 5 1839 5 11 5 9 [2]) ++ search 186 [337734] 5 3135 4 8 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_765]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_765_0, step_765_1, step_765_2, step_765_3, step_765_4, step_765_5]

theorem empty_765 : search 187 [337734] 4 543 6 12 5 9 [4] = [] := by
  rw [shape_765]
  rw [empty_766, leaf_774, leaf_775]
  rfl
