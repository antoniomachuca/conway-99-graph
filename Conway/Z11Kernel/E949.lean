import Conway.Z11Kernel
import Conway.Z11Kernel.E950
import Conway.Z11Kernel.L955
import Conway.Z11Kernel.L956
import Conway.Z11Kernel.L957

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_949 : rowOpen [337734] 5 1383 6 14 [5] = true := by
  decide +kernel

theorem step_949_0 : step 0 [337734] 5 1383 6 14 5 [5] = some (6, 1383, 6, 14, 5, [5]) := by
  decide +kernel

theorem step_949_1 : step 1 [337734] 5 1383 6 14 5 [5] = some (6, 9159, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_949_2 : step 2 [337734] 5 1383 6 14 5 [5] = some (6, 16935, 4, 10, 5, [3]) := by
  decide +kernel

theorem step_949_3 : step 3 [337734] 5 1383 6 14 5 [5] = some (6, 24711, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_949_4 : step 4 [337734] 5 1383 6 14 5 [5] = none := by
  decide +kernel

theorem step_949_5 : step 5 [337734] 5 1383 6 14 5 [5] = none := by
  decide +kernel

theorem shape_949 : search 186 [337734] 5 1383 6 14 5 9 [5] =
    (((((search 185 [337734] 6 1383 6 14 5 9 [5] ++ search 185 [337734] 6 9159 5 13 5 9 [4]) ++ search 185 [337734] 6 16935 4 10 5 9 [3]) ++ search 185 [337734] 6 24711 3 5 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_949]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_949_0, step_949_1, step_949_2, step_949_3, step_949_4, step_949_5]

theorem empty_949 : search 186 [337734] 5 1383 6 14 5 9 [5] = [] := by
  rw [shape_949]
  rw [empty_950, leaf_955, leaf_956, leaf_957]
  rfl
