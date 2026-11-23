import Conway.Z11Kernel
import Conway.Z11Kernel.L2266
import Conway.Z11Kernel.E2267
import Conway.Z11Kernel.L2291

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2265 : rowOpen [336194] 6 11920 4 6 [2] = true := by
  decide +kernel

theorem step_2265_0 : step 0 [336194] 6 11920 4 6 5 [2] = some (7, 11920, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_2265_1 : step 1 [336194] 6 11920 4 6 5 [2] = some (7, 58576, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_2265_2 : step 2 [336194] 6 11920 4 6 5 [2] = some (7, 105232, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_2265_3 : step 3 [336194] 6 11920 4 6 5 [2] = none := by
  decide +kernel

theorem step_2265_4 : step 4 [336194] 6 11920 4 6 5 [2] = none := by
  decide +kernel

theorem step_2265_5 : step 5 [336194] 6 11920 4 6 5 [2] = none := by
  decide +kernel

theorem shape_2265 : search 185 [336194] 6 11920 4 6 5 9 [2] =
    (((((search 184 [336194] 7 11920 4 6 5 9 [2] ++ search 184 [336194] 7 58576 3 5 5 9 [1]) ++ search 184 [336194] 7 105232 2 2 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2265]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2265_0, step_2265_1, step_2265_2, step_2265_3, step_2265_4, step_2265_5]

theorem empty_2265 : search 185 [336194] 6 11920 4 6 5 9 [2] = [] := by
  rw [shape_2265]
  rw [leaf_2266, empty_2267, leaf_2291]
  rfl
