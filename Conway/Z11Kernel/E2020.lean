import Conway.Z11Kernel
import Conway.Z11Kernel.E2021
import Conway.Z11Kernel.E2052
import Conway.Z11Kernel.E2342
import Conway.Z11Kernel.L2367
import Conway.Z11Kernel.L2368

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2020 : rowOpen [336194] 2 4 10 18 [10] = true := by
  decide +kernel

theorem step_2020_0 : step 0 [336194] 2 4 10 18 5 [10] = some (3, 4, 10, 18, 5, [10]) := by
  decide +kernel

theorem step_2020_1 : step 1 [336194] 2 4 10 18 5 [10] = some (3, 40, 9, 17, 5, [8]) := by
  decide +kernel

theorem step_2020_2 : step 2 [336194] 2 4 10 18 5 [10] = some (3, 76, 8, 14, 5, [6]) := by
  decide +kernel

theorem step_2020_3 : step 3 [336194] 2 4 10 18 5 [10] = some (3, 112, 7, 9, 5, [4]) := by
  decide +kernel

theorem step_2020_4 : step 4 [336194] 2 4 10 18 5 [10] = some (3, 148, 6, 2, 5, [2]) := by
  decide +kernel

theorem step_2020_5 : step 5 [336194] 2 4 10 18 5 [10] = none := by
  decide +kernel

theorem shape_2020 : search 189 [336194] 2 4 10 18 5 9 [10] =
    (((((search 188 [336194] 3 4 10 18 5 9 [10] ++ search 188 [336194] 3 40 9 17 5 9 [8]) ++ search 188 [336194] 3 76 8 14 5 9 [6]) ++ search 188 [336194] 3 112 7 9 5 9 [4]) ++ search 188 [336194] 3 148 6 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2020]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2020_0, step_2020_1, step_2020_2, step_2020_3, step_2020_4, step_2020_5]

theorem empty_2020 : search 189 [336194] 2 4 10 18 5 9 [10] = [] := by
  rw [shape_2020]
  rw [empty_2021, empty_2052, empty_2342, leaf_2367, leaf_2368]
  rfl
