import Conway.Z11Kernel
import Conway.Z11Kernel.L699
import Conway.Z11Kernel.L700
import Conway.Z11Kernel.L701
import Conway.Z11Kernel.E702
import Conway.Z11Kernel.L717

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_698 : rowOpen [337734] 4 291 8 20 [10] = true := by
  decide +kernel

theorem step_698_0 : step 0 [337734] 4 291 8 20 5 [10] = some (5, 291, 8, 20, 5, [10]) := by
  decide +kernel

theorem step_698_1 : step 1 [337734] 4 291 8 20 5 [10] = some (5, 1587, 7, 19, 5, [8]) := by
  decide +kernel

theorem step_698_2 : step 2 [337734] 4 291 8 20 5 [10] = some (5, 2883, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_698_3 : step 3 [337734] 4 291 8 20 5 [10] = some (5, 4179, 5, 11, 5, [4]) := by
  decide +kernel

theorem step_698_4 : step 4 [337734] 4 291 8 20 5 [10] = some (5, 5475, 4, 4, 5, [2]) := by
  decide +kernel

theorem step_698_5 : step 5 [337734] 4 291 8 20 5 [10] = none := by
  decide +kernel

theorem shape_698 : search 187 [337734] 4 291 8 20 5 9 [10] =
    (((((search 186 [337734] 5 291 8 20 5 9 [10] ++ search 186 [337734] 5 1587 7 19 5 9 [8]) ++ search 186 [337734] 5 2883 6 16 5 9 [6]) ++ search 186 [337734] 5 4179 5 11 5 9 [4]) ++ search 186 [337734] 5 5475 4 4 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_698]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_698_0, step_698_1, step_698_2, step_698_3, step_698_4, step_698_5]

theorem empty_698 : search 187 [337734] 4 291 8 20 5 9 [10] = [] := by
  rw [shape_698]
  rw [leaf_699, leaf_700, leaf_701, empty_702, leaf_717]
  rfl
