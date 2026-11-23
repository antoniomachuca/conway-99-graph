import Conway.Z11Kernel
import Conway.Z11Kernel.L2346
import Conway.Z11Kernel.L2347
import Conway.Z11Kernel.E2348
import Conway.Z11Kernel.L2353

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2345 : rowOpen [336194] 5 1372 7 13 [5] = true := by
  decide +kernel

theorem step_2345_0 : step 0 [336194] 5 1372 7 13 5 [5] = some (6, 1372, 7, 13, 5, [5]) := by
  decide +kernel

theorem step_2345_1 : step 1 [336194] 5 1372 7 13 5 [5] = some (6, 9148, 6, 12, 5, [4]) := by
  decide +kernel

theorem step_2345_2 : step 2 [336194] 5 1372 7 13 5 [5] = some (6, 16924, 5, 9, 5, [3]) := by
  decide +kernel

theorem step_2345_3 : step 3 [336194] 5 1372 7 13 5 [5] = some (6, 24700, 4, 4, 5, [2]) := by
  decide +kernel

theorem step_2345_4 : step 4 [336194] 5 1372 7 13 5 [5] = none := by
  decide +kernel

theorem step_2345_5 : step 5 [336194] 5 1372 7 13 5 [5] = none := by
  decide +kernel

theorem shape_2345 : search 186 [336194] 5 1372 7 13 5 9 [5] =
    (((((search 185 [336194] 6 1372 7 13 5 9 [5] ++ search 185 [336194] 6 9148 6 12 5 9 [4]) ++ search 185 [336194] 6 16924 5 9 5 9 [3]) ++ search 185 [336194] 6 24700 4 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2345]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2345_0, step_2345_1, step_2345_2, step_2345_3, step_2345_4, step_2345_5]

theorem empty_2345 : search 186 [336194] 5 1372 7 13 5 9 [5] = [] := by
  rw [shape_2345]
  rw [leaf_2346, leaf_2347, empty_2348, leaf_2353]
  rfl
