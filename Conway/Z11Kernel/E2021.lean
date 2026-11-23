import Conway.Z11Kernel
import Conway.Z11Kernel.L2022
import Conway.Z11Kernel.E2023
import Conway.Z11Kernel.E2029
import Conway.Z11Kernel.L2050
import Conway.Z11Kernel.L2051

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2021 : rowOpen [336194] 3 4 10 18 [10] = true := by
  decide +kernel

theorem step_2021_0 : step 0 [336194] 3 4 10 18 5 [10] = some (4, 4, 10, 18, 5, [10]) := by
  decide +kernel

theorem step_2021_1 : step 1 [336194] 3 4 10 18 5 [10] = some (4, 220, 9, 17, 5, [8]) := by
  decide +kernel

theorem step_2021_2 : step 2 [336194] 3 4 10 18 5 [10] = some (4, 436, 8, 14, 5, [6]) := by
  decide +kernel

theorem step_2021_3 : step 3 [336194] 3 4 10 18 5 [10] = some (4, 652, 7, 9, 5, [4]) := by
  decide +kernel

theorem step_2021_4 : step 4 [336194] 3 4 10 18 5 [10] = some (4, 868, 6, 2, 5, [2]) := by
  decide +kernel

theorem step_2021_5 : step 5 [336194] 3 4 10 18 5 [10] = none := by
  decide +kernel

theorem shape_2021 : search 188 [336194] 3 4 10 18 5 9 [10] =
    (((((search 187 [336194] 4 4 10 18 5 9 [10] ++ search 187 [336194] 4 220 9 17 5 9 [8]) ++ search 187 [336194] 4 436 8 14 5 9 [6]) ++ search 187 [336194] 4 652 7 9 5 9 [4]) ++ search 187 [336194] 4 868 6 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2021]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2021_0, step_2021_1, step_2021_2, step_2021_3, step_2021_4, step_2021_5]

theorem empty_2021 : search 188 [336194] 3 4 10 18 5 9 [10] = [] := by
  rw [shape_2021]
  rw [leaf_2022, empty_2023, empty_2029, leaf_2050, leaf_2051]
  rfl
