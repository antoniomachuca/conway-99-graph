import Conway.Z11Kernel
import Conway.Z11Kernel.L2171
import Conway.Z11Kernel.E2172
import Conway.Z11Kernel.L2192

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2170 : rowOpen [336194] 6 24880 4 6 [2] = true := by
  decide +kernel

theorem step_2170_0 : step 0 [336194] 6 24880 4 6 5 [2] = some (7, 24880, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_2170_1 : step 1 [336194] 6 24880 4 6 5 [2] = some (7, 71536, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_2170_2 : step 2 [336194] 6 24880 4 6 5 [2] = some (7, 118192, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_2170_3 : step 3 [336194] 6 24880 4 6 5 [2] = none := by
  decide +kernel

theorem step_2170_4 : step 4 [336194] 6 24880 4 6 5 [2] = none := by
  decide +kernel

theorem step_2170_5 : step 5 [336194] 6 24880 4 6 5 [2] = none := by
  decide +kernel

theorem shape_2170 : search 185 [336194] 6 24880 4 6 5 9 [2] =
    (((((search 184 [336194] 7 24880 4 6 5 9 [2] ++ search 184 [336194] 7 71536 3 5 5 9 [1]) ++ search 184 [336194] 7 118192 2 2 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2170]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2170_0, step_2170_1, step_2170_2, step_2170_3, step_2170_4, step_2170_5]

theorem empty_2170 : search 185 [336194] 6 24880 4 6 5 9 [2] = [] := by
  rw [shape_2170]
  rw [leaf_2171, empty_2172, leaf_2192]
  rfl
