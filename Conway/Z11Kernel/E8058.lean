import Conway.Z11Kernel
import Conway.Z11Kernel.L8059
import Conway.Z11Kernel.L8060
import Conway.Z11Kernel.E8061
import Conway.Z11Kernel.L8079
import Conway.Z11Kernel.L8080

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8058 : rowOpen [2015584, 3479114] 6 10586 8 24 [8, 8] = true := by
  decide +kernel

theorem step_8058_0 : step 0 [2015584, 3479114] 6 10586 8 24 5 [8, 8] = some (7, 10586, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_8058_1 : step 1 [2015584, 3479114] 6 10586 8 24 5 [8, 8] = some (7, 57242, 7, 23, 5, [7, 6]) := by
  decide +kernel

theorem step_8058_2 : step 2 [2015584, 3479114] 6 10586 8 24 5 [8, 8] = some (7, 103898, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_8058_3 : step 3 [2015584, 3479114] 6 10586 8 24 5 [8, 8] = some (7, 150554, 5, 15, 5, [5, 2]) := by
  decide +kernel

theorem step_8058_4 : step 4 [2015584, 3479114] 6 10586 8 24 5 [8, 8] = some (7, 197210, 4, 8, 5, [4, 0]) := by
  decide +kernel

theorem step_8058_5 : step 5 [2015584, 3479114] 6 10586 8 24 5 [8, 8] = none := by
  decide +kernel

theorem shape_8058 : search 177 [2015584, 3479114] 6 10586 8 24 5 9 [8, 8] =
    (((((search 176 [2015584, 3479114] 7 10586 8 24 5 9 [8, 8] ++ search 176 [2015584, 3479114] 7 57242 7 23 5 9 [7, 6]) ++ search 176 [2015584, 3479114] 7 103898 6 20 5 9 [6, 4]) ++ search 176 [2015584, 3479114] 7 150554 5 15 5 9 [5, 2]) ++ search 176 [2015584, 3479114] 7 197210 4 8 5 9 [4, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8058]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8058_0, step_8058_1, step_8058_2, step_8058_3, step_8058_4, step_8058_5]

theorem empty_8058 : search 177 [2015584, 3479114] 6 10586 8 24 5 9 [8, 8] = [] := by
  rw [shape_8058]
  rw [leaf_8059, leaf_8060, empty_8061, leaf_8079, leaf_8080]
  rfl
