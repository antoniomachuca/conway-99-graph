import Conway.Z11Kernel
import Conway.Z11Kernel.L2127
import Conway.Z11Kernel.L2128
import Conway.Z11Kernel.L2129
import Conway.Z11Kernel.E2130

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2126 : rowOpen [336194] 7 55984 5 13 [3] = true := by
  decide +kernel

theorem step_2126_0 : step 0 [336194] 7 55984 5 13 5 [3] = some (8, 55984, 5, 13, 5, [3]) := by
  decide +kernel

theorem step_2126_1 : step 1 [336194] 7 55984 5 13 5 [3] = some (8, 335920, 4, 12, 5, [2]) := by
  decide +kernel

theorem step_2126_2 : step 2 [336194] 7 55984 5 13 5 [3] = some (8, 615856, 3, 9, 5, [1]) := by
  decide +kernel

theorem step_2126_3 : step 3 [336194] 7 55984 5 13 5 [3] = some (8, 895792, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_2126_4 : step 4 [336194] 7 55984 5 13 5 [3] = none := by
  decide +kernel

theorem step_2126_5 : step 5 [336194] 7 55984 5 13 5 [3] = none := by
  decide +kernel

theorem shape_2126 : search 184 [336194] 7 55984 5 13 5 9 [3] =
    (((((search 183 [336194] 8 55984 5 13 5 9 [3] ++ search 183 [336194] 8 335920 4 12 5 9 [2]) ++ search 183 [336194] 8 615856 3 9 5 9 [1]) ++ search 183 [336194] 8 895792 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2126]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2126_0, step_2126_1, step_2126_2, step_2126_3, step_2126_4, step_2126_5]

theorem empty_2126 : search 184 [336194] 7 55984 5 13 5 9 [3] = [] := by
  rw [shape_2126]
  rw [leaf_2127, leaf_2128, leaf_2129, empty_2130]
  rfl
