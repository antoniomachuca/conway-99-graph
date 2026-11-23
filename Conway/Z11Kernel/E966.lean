import Conway.Z11Kernel
import Conway.Z11Kernel.E967
import Conway.Z11Kernel.L971
import Conway.Z11Kernel.L972

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_966 : rowOpen [337734] 5 1599 5 13 [2] = true := by
  decide +kernel

theorem step_966_0 : step 0 [337734] 5 1599 5 13 5 [2] = some (6, 1599, 5, 13, 5, [2]) := by
  decide +kernel

theorem step_966_1 : step 1 [337734] 5 1599 5 13 5 [2] = some (6, 9375, 4, 12, 5, [1]) := by
  decide +kernel

theorem step_966_2 : step 2 [337734] 5 1599 5 13 5 [2] = some (6, 17151, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_966_3 : step 3 [337734] 5 1599 5 13 5 [2] = none := by
  decide +kernel

theorem step_966_4 : step 4 [337734] 5 1599 5 13 5 [2] = none := by
  decide +kernel

theorem step_966_5 : step 5 [337734] 5 1599 5 13 5 [2] = none := by
  decide +kernel

theorem shape_966 : search 186 [337734] 5 1599 5 13 5 9 [2] =
    (((((search 185 [337734] 6 1599 5 13 5 9 [2] ++ search 185 [337734] 6 9375 4 12 5 9 [1]) ++ search 185 [337734] 6 17151 3 9 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_966]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_966_0, step_966_1, step_966_2, step_966_3, step_966_4, step_966_5]

theorem empty_966 : search 186 [337734] 5 1599 5 13 5 9 [2] = [] := by
  rw [shape_966]
  rw [empty_967, leaf_971, leaf_972]
  rfl
