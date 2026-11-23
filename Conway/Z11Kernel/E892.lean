import Conway.Z11Kernel
import Conway.Z11Kernel.E893
import Conway.Z11Kernel.E898
import Conway.Z11Kernel.L903
import Conway.Z11Kernel.E904

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_892 : rowOpen [337734] 5 483 6 14 [4] = true := by
  decide +kernel

theorem step_892_0 : step 0 [337734] 5 483 6 14 5 [4] = some (6, 483, 6, 14, 5, [4]) := by
  decide +kernel

theorem step_892_1 : step 1 [337734] 5 483 6 14 5 [4] = some (6, 8259, 5, 13, 5, [3]) := by
  decide +kernel

theorem step_892_2 : step 2 [337734] 5 483 6 14 5 [4] = some (6, 16035, 4, 10, 5, [2]) := by
  decide +kernel

theorem step_892_3 : step 3 [337734] 5 483 6 14 5 [4] = some (6, 23811, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_892_4 : step 4 [337734] 5 483 6 14 5 [4] = none := by
  decide +kernel

theorem step_892_5 : step 5 [337734] 5 483 6 14 5 [4] = none := by
  decide +kernel

theorem shape_892 : search 186 [337734] 5 483 6 14 5 9 [4] =
    (((((search 185 [337734] 6 483 6 14 5 9 [4] ++ search 185 [337734] 6 8259 5 13 5 9 [3]) ++ search 185 [337734] 6 16035 4 10 5 9 [2]) ++ search 185 [337734] 6 23811 3 5 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_892]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_892_0, step_892_1, step_892_2, step_892_3, step_892_4, step_892_5]

theorem empty_892 : search 186 [337734] 5 483 6 14 5 9 [4] = [] := by
  rw [shape_892]
  rw [empty_893, empty_898, leaf_903, empty_904]
  rfl
