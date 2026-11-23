import Conway.Z11Kernel
import Conway.Z11Kernel.E2053
import Conway.Z11Kernel.E2091
import Conway.Z11Kernel.E2294
import Conway.Z11Kernel.L2340
import Conway.Z11Kernel.L2341

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2052 : rowOpen [336194] 3 40 9 17 [8] = true := by
  decide +kernel

theorem step_2052_0 : step 0 [336194] 3 40 9 17 5 [8] = some (4, 40, 9, 17, 5, [8]) := by
  decide +kernel

theorem step_2052_1 : step 1 [336194] 3 40 9 17 5 [8] = some (4, 256, 8, 16, 5, [6]) := by
  decide +kernel

theorem step_2052_2 : step 2 [336194] 3 40 9 17 5 [8] = some (4, 472, 7, 13, 5, [4]) := by
  decide +kernel

theorem step_2052_3 : step 3 [336194] 3 40 9 17 5 [8] = some (4, 688, 6, 8, 5, [2]) := by
  decide +kernel

theorem step_2052_4 : step 4 [336194] 3 40 9 17 5 [8] = some (4, 904, 5, 1, 5, [0]) := by
  decide +kernel

theorem step_2052_5 : step 5 [336194] 3 40 9 17 5 [8] = none := by
  decide +kernel

theorem shape_2052 : search 188 [336194] 3 40 9 17 5 9 [8] =
    (((((search 187 [336194] 4 40 9 17 5 9 [8] ++ search 187 [336194] 4 256 8 16 5 9 [6]) ++ search 187 [336194] 4 472 7 13 5 9 [4]) ++ search 187 [336194] 4 688 6 8 5 9 [2]) ++ search 187 [336194] 4 904 5 1 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2052]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2052_0, step_2052_1, step_2052_2, step_2052_3, step_2052_4, step_2052_5]

theorem empty_2052 : search 188 [336194] 3 40 9 17 5 9 [8] = [] := by
  rw [shape_2052]
  rw [empty_2053, empty_2091, empty_2294, leaf_2340, leaf_2341]
  rfl
