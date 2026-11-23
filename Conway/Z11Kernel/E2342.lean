import Conway.Z11Kernel
import Conway.Z11Kernel.E2343
import Conway.Z11Kernel.L2364
import Conway.Z11Kernel.L2365
import Conway.Z11Kernel.L2366

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2342 : rowOpen [336194] 3 76 8 14 [6] = true := by
  decide +kernel

theorem step_2342_0 : step 0 [336194] 3 76 8 14 5 [6] = some (4, 76, 8, 14, 5, [6]) := by
  decide +kernel

theorem step_2342_1 : step 1 [336194] 3 76 8 14 5 [6] = some (4, 292, 7, 13, 5, [4]) := by
  decide +kernel

theorem step_2342_2 : step 2 [336194] 3 76 8 14 5 [6] = some (4, 508, 6, 10, 5, [2]) := by
  decide +kernel

theorem step_2342_3 : step 3 [336194] 3 76 8 14 5 [6] = some (4, 724, 5, 5, 5, [0]) := by
  decide +kernel

theorem step_2342_4 : step 4 [336194] 3 76 8 14 5 [6] = none := by
  decide +kernel

theorem step_2342_5 : step 5 [336194] 3 76 8 14 5 [6] = none := by
  decide +kernel

theorem shape_2342 : search 188 [336194] 3 76 8 14 5 9 [6] =
    (((((search 187 [336194] 4 76 8 14 5 9 [6] ++ search 187 [336194] 4 292 7 13 5 9 [4]) ++ search 187 [336194] 4 508 6 10 5 9 [2]) ++ search 187 [336194] 4 724 5 5 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2342]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2342_0, step_2342_1, step_2342_2, step_2342_3, step_2342_4, step_2342_5]

theorem empty_2342 : search 188 [336194] 3 76 8 14 5 9 [6] = [] := by
  rw [shape_2342]
  rw [empty_2343, leaf_2364, leaf_2365, leaf_2366]
  rfl
