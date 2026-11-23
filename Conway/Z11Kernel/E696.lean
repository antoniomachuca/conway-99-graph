import Conway.Z11Kernel
import Conway.Z11Kernel.L697
import Conway.Z11Kernel.E698
import Conway.Z11Kernel.E718
import Conway.Z11Kernel.E732
import Conway.Z11Kernel.L748

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_696 : rowOpen [337734] 3 75 9 21 [13] = true := by
  decide +kernel

theorem step_696_0 : step 0 [337734] 3 75 9 21 5 [13] = some (4, 75, 9, 21, 5, [13]) := by
  decide +kernel

theorem step_696_1 : step 1 [337734] 3 75 9 21 5 [13] = some (4, 291, 8, 20, 5, [10]) := by
  decide +kernel

theorem step_696_2 : step 2 [337734] 3 75 9 21 5 [13] = some (4, 507, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_696_3 : step 3 [337734] 3 75 9 21 5 [13] = some (4, 723, 6, 12, 5, [4]) := by
  decide +kernel

theorem step_696_4 : step 4 [337734] 3 75 9 21 5 [13] = some (4, 939, 5, 5, 5, [1]) := by
  decide +kernel

theorem step_696_5 : step 5 [337734] 3 75 9 21 5 [13] = none := by
  decide +kernel

theorem shape_696 : search 188 [337734] 3 75 9 21 5 9 [13] =
    (((((search 187 [337734] 4 75 9 21 5 9 [13] ++ search 187 [337734] 4 291 8 20 5 9 [10]) ++ search 187 [337734] 4 507 7 17 5 9 [7]) ++ search 187 [337734] 4 723 6 12 5 9 [4]) ++ search 187 [337734] 4 939 5 5 5 9 [1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_696]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_696_0, step_696_1, step_696_2, step_696_3, step_696_4, step_696_5]

theorem empty_696 : search 188 [337734] 3 75 9 21 5 9 [13] = [] := by
  rw [shape_696]
  rw [leaf_697, empty_698, empty_718, empty_732, leaf_748]
  rfl
