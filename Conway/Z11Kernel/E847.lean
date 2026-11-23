import Conway.Z11Kernel
import Conway.Z11Kernel.L848
import Conway.Z11Kernel.E849
import Conway.Z11Kernel.E854
import Conway.Z11Kernel.L859

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_847 : rowOpen [337734] 5 2643 6 14 [6] = true := by
  decide +kernel

theorem step_847_0 : step 0 [337734] 5 2643 6 14 5 [6] = some (6, 2643, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_847_1 : step 1 [337734] 5 2643 6 14 5 [6] = some (6, 10419, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_847_2 : step 2 [337734] 5 2643 6 14 5 [6] = some (6, 18195, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_847_3 : step 3 [337734] 5 2643 6 14 5 [6] = some (6, 25971, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_847_4 : step 4 [337734] 5 2643 6 14 5 [6] = none := by
  decide +kernel

theorem step_847_5 : step 5 [337734] 5 2643 6 14 5 [6] = none := by
  decide +kernel

theorem shape_847 : search 186 [337734] 5 2643 6 14 5 9 [6] =
    (((((search 185 [337734] 6 2643 6 14 5 9 [6] ++ search 185 [337734] 6 10419 5 13 5 9 [5]) ++ search 185 [337734] 6 18195 4 10 5 9 [4]) ++ search 185 [337734] 6 25971 3 5 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_847]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_847_0, step_847_1, step_847_2, step_847_3, step_847_4, step_847_5]

theorem empty_847 : search 186 [337734] 5 2643 6 14 5 9 [6] = [] := by
  rw [shape_847]
  rw [leaf_848, empty_849, empty_854, leaf_859]
  rfl
