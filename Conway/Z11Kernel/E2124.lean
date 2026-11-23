import Conway.Z11Kernel
import Conway.Z11Kernel.L2125
import Conway.Z11Kernel.E2126
import Conway.Z11Kernel.L2148
import Conway.Z11Kernel.E2149

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2124 : rowOpen [336194] 6 9328 6 14 [4] = true := by
  decide +kernel

theorem step_2124_0 : step 0 [336194] 6 9328 6 14 5 [4] = some (7, 9328, 6, 14, 5, [4]) := by
  decide +kernel

theorem step_2124_1 : step 1 [336194] 6 9328 6 14 5 [4] = some (7, 55984, 5, 13, 5, [3]) := by
  decide +kernel

theorem step_2124_2 : step 2 [336194] 6 9328 6 14 5 [4] = some (7, 102640, 4, 10, 5, [2]) := by
  decide +kernel

theorem step_2124_3 : step 3 [336194] 6 9328 6 14 5 [4] = some (7, 149296, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_2124_4 : step 4 [336194] 6 9328 6 14 5 [4] = none := by
  decide +kernel

theorem step_2124_5 : step 5 [336194] 6 9328 6 14 5 [4] = none := by
  decide +kernel

theorem shape_2124 : search 185 [336194] 6 9328 6 14 5 9 [4] =
    (((((search 184 [336194] 7 9328 6 14 5 9 [4] ++ search 184 [336194] 7 55984 5 13 5 9 [3]) ++ search 184 [336194] 7 102640 4 10 5 9 [2]) ++ search 184 [336194] 7 149296 3 5 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2124]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2124_0, step_2124_1, step_2124_2, step_2124_3, step_2124_4, step_2124_5]

theorem empty_2124 : search 185 [336194] 6 9328 6 14 5 9 [4] = [] := by
  rw [shape_2124]
  rw [leaf_2125, empty_2126, leaf_2148, empty_2149]
  rfl
