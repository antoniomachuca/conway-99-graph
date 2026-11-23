import Conway.Z11Kernel
import Conway.Z11Kernel.E780
import Conway.Z11Kernel.E843
import Conway.Z11Kernel.E946
import Conway.Z11Kernel.L975
import Conway.Z11Kernel.L976

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_779 : rowOpen [337734] 2 15 9 19 [13] = true := by
  decide +kernel

theorem step_779_0 : step 0 [337734] 2 15 9 19 5 [13] = some (3, 15, 9, 19, 5, [13]) := by
  decide +kernel

theorem step_779_1 : step 1 [337734] 2 15 9 19 5 [13] = some (3, 51, 8, 18, 5, [10]) := by
  decide +kernel

theorem step_779_2 : step 2 [337734] 2 15 9 19 5 [13] = some (3, 87, 7, 15, 5, [7]) := by
  decide +kernel

theorem step_779_3 : step 3 [337734] 2 15 9 19 5 [13] = some (3, 123, 6, 10, 5, [4]) := by
  decide +kernel

theorem step_779_4 : step 4 [337734] 2 15 9 19 5 [13] = some (3, 159, 5, 3, 5, [1]) := by
  decide +kernel

theorem step_779_5 : step 5 [337734] 2 15 9 19 5 [13] = none := by
  decide +kernel

theorem shape_779 : search 189 [337734] 2 15 9 19 5 9 [13] =
    (((((search 188 [337734] 3 15 9 19 5 9 [13] ++ search 188 [337734] 3 51 8 18 5 9 [10]) ++ search 188 [337734] 3 87 7 15 5 9 [7]) ++ search 188 [337734] 3 123 6 10 5 9 [4]) ++ search 188 [337734] 3 159 5 3 5 9 [1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_779]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_779_0, step_779_1, step_779_2, step_779_3, step_779_4, step_779_5]

theorem empty_779 : search 189 [337734] 2 15 9 19 5 9 [13] = [] := by
  rw [shape_779]
  rw [empty_780, empty_843, empty_946, leaf_975, leaf_976]
  rfl
