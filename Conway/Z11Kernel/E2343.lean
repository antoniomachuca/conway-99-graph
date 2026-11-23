import Conway.Z11Kernel
import Conway.Z11Kernel.L2344
import Conway.Z11Kernel.E2345
import Conway.Z11Kernel.E2354
import Conway.Z11Kernel.L2363

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2343 : rowOpen [336194] 4 76 8 14 [6] = true := by
  decide +kernel

theorem step_2343_0 : step 0 [336194] 4 76 8 14 5 [6] = some (5, 76, 8, 14, 5, [6]) := by
  decide +kernel

theorem step_2343_1 : step 1 [336194] 4 76 8 14 5 [6] = some (5, 1372, 7, 13, 5, [5]) := by
  decide +kernel

theorem step_2343_2 : step 2 [336194] 4 76 8 14 5 [6] = some (5, 2668, 6, 10, 5, [4]) := by
  decide +kernel

theorem step_2343_3 : step 3 [336194] 4 76 8 14 5 [6] = some (5, 3964, 5, 5, 5, [3]) := by
  decide +kernel

theorem step_2343_4 : step 4 [336194] 4 76 8 14 5 [6] = none := by
  decide +kernel

theorem step_2343_5 : step 5 [336194] 4 76 8 14 5 [6] = none := by
  decide +kernel

theorem shape_2343 : search 187 [336194] 4 76 8 14 5 9 [6] =
    (((((search 186 [336194] 5 76 8 14 5 9 [6] ++ search 186 [336194] 5 1372 7 13 5 9 [5]) ++ search 186 [336194] 5 2668 6 10 5 9 [4]) ++ search 186 [336194] 5 3964 5 5 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2343]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2343_0, step_2343_1, step_2343_2, step_2343_3, step_2343_4, step_2343_5]

theorem empty_2343 : search 187 [336194] 4 76 8 14 5 9 [6] = [] := by
  rw [shape_2343]
  rw [leaf_2344, empty_2345, empty_2354, leaf_2363]
  rfl
