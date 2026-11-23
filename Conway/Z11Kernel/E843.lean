import Conway.Z11Kernel
import Conway.Z11Kernel.E844
import Conway.Z11Kernel.E869
import Conway.Z11Kernel.E891
import Conway.Z11Kernel.L945

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_843 : rowOpen [337734] 3 51 8 18 [10] = true := by
  decide +kernel

theorem step_843_0 : step 0 [337734] 3 51 8 18 5 [10] = some (4, 51, 8, 18, 5, [10]) := by
  decide +kernel

theorem step_843_1 : step 1 [337734] 3 51 8 18 5 [10] = some (4, 267, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_843_2 : step 2 [337734] 3 51 8 18 5 [10] = some (4, 483, 6, 14, 5, [4]) := by
  decide +kernel

theorem step_843_3 : step 3 [337734] 3 51 8 18 5 [10] = some (4, 699, 5, 9, 5, [1]) := by
  decide +kernel

theorem step_843_4 : step 4 [337734] 3 51 8 18 5 [10] = none := by
  decide +kernel

theorem step_843_5 : step 5 [337734] 3 51 8 18 5 [10] = none := by
  decide +kernel

theorem shape_843 : search 188 [337734] 3 51 8 18 5 9 [10] =
    (((((search 187 [337734] 4 51 8 18 5 9 [10] ++ search 187 [337734] 4 267 7 17 5 9 [7]) ++ search 187 [337734] 4 483 6 14 5 9 [4]) ++ search 187 [337734] 4 699 5 9 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_843]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_843_0, step_843_1, step_843_2, step_843_3, step_843_4, step_843_5]

theorem empty_843 : search 188 [337734] 3 51 8 18 5 9 [10] = [] := by
  rw [shape_843]
  rw [empty_844, empty_869, empty_891, leaf_945]
  rfl
