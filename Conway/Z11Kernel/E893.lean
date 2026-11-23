import Conway.Z11Kernel
import Conway.Z11Kernel.L894
import Conway.Z11Kernel.L895
import Conway.Z11Kernel.L896
import Conway.Z11Kernel.L897

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_893 : rowOpen [337734] 6 483 6 14 [4] = true := by
  decide +kernel

theorem step_893_0 : step 0 [337734] 6 483 6 14 5 [4] = some (7, 483, 6, 14, 5, [4]) := by
  decide +kernel

theorem step_893_1 : step 1 [337734] 6 483 6 14 5 [4] = some (7, 47139, 5, 13, 5, [3]) := by
  decide +kernel

theorem step_893_2 : step 2 [337734] 6 483 6 14 5 [4] = some (7, 93795, 4, 10, 5, [2]) := by
  decide +kernel

theorem step_893_3 : step 3 [337734] 6 483 6 14 5 [4] = some (7, 140451, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_893_4 : step 4 [337734] 6 483 6 14 5 [4] = none := by
  decide +kernel

theorem step_893_5 : step 5 [337734] 6 483 6 14 5 [4] = none := by
  decide +kernel

theorem shape_893 : search 185 [337734] 6 483 6 14 5 9 [4] =
    (((((search 184 [337734] 7 483 6 14 5 9 [4] ++ search 184 [337734] 7 47139 5 13 5 9 [3]) ++ search 184 [337734] 7 93795 4 10 5 9 [2]) ++ search 184 [337734] 7 140451 3 5 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_893]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_893_0, step_893_1, step_893_2, step_893_3, step_893_4, step_893_5]

theorem empty_893 : search 185 [337734] 6 483 6 14 5 9 [4] = [] := by
  rw [shape_893]
  rw [leaf_894, leaf_895, leaf_896, leaf_897]
  rfl
