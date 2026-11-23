import Conway.Z11Kernel
import Conway.Z11Kernel.L905
import Conway.Z11Kernel.L906

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_904 : rowOpen [337734] 6 23811 3 5 [1] = true := by
  decide +kernel

theorem step_904_0 : step 0 [337734] 6 23811 3 5 5 [1] = some (7, 23811, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_904_1 : step 1 [337734] 6 23811 3 5 5 [1] = some (7, 70467, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_904_2 : step 2 [337734] 6 23811 3 5 5 [1] = none := by
  decide +kernel

theorem step_904_3 : step 3 [337734] 6 23811 3 5 5 [1] = none := by
  decide +kernel

theorem step_904_4 : step 4 [337734] 6 23811 3 5 5 [1] = none := by
  decide +kernel

theorem step_904_5 : step 5 [337734] 6 23811 3 5 5 [1] = none := by
  decide +kernel

theorem shape_904 : search 185 [337734] 6 23811 3 5 5 9 [1] =
    (((((search 184 [337734] 7 23811 3 5 5 9 [1] ++ search 184 [337734] 7 70467 2 4 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_904]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_904_0, step_904_1, step_904_2, step_904_3, step_904_4, step_904_5]

theorem empty_904 : search 185 [337734] 6 23811 3 5 5 9 [1] = [] := by
  rw [shape_904]
  rw [leaf_905, leaf_906]
  rfl
