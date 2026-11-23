import Conway.Z11Kernel
import Conway.Z11Kernel.E961
import Conway.Z11Kernel.E966
import Conway.Z11Kernel.L973

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_960 : rowOpen [337734] 4 303 6 14 [4] = true := by
  decide +kernel

theorem step_960_0 : step 0 [337734] 4 303 6 14 5 [4] = some (5, 303, 6, 14, 5, [4]) := by
  decide +kernel

theorem step_960_1 : step 1 [337734] 4 303 6 14 5 [4] = some (5, 1599, 5, 13, 5, [2]) := by
  decide +kernel

theorem step_960_2 : step 2 [337734] 4 303 6 14 5 [4] = some (5, 2895, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_960_3 : step 3 [337734] 4 303 6 14 5 [4] = none := by
  decide +kernel

theorem step_960_4 : step 4 [337734] 4 303 6 14 5 [4] = none := by
  decide +kernel

theorem step_960_5 : step 5 [337734] 4 303 6 14 5 [4] = none := by
  decide +kernel

theorem shape_960 : search 187 [337734] 4 303 6 14 5 9 [4] =
    (((((search 186 [337734] 5 303 6 14 5 9 [4] ++ search 186 [337734] 5 1599 5 13 5 9 [2]) ++ search 186 [337734] 5 2895 4 10 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_960]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_960_0, step_960_1, step_960_2, step_960_3, step_960_4, step_960_5]

theorem empty_960 : search 187 [337734] 4 303 6 14 5 9 [4] = [] := by
  rw [shape_960]
  rw [empty_961, empty_966, leaf_973]
  rfl
