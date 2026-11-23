import Conway.Z11Kernel
import Conway.Z11Kernel.L2231
import Conway.Z11Kernel.E2232
import Conway.Z11Kernel.L2238
import Conway.Z11Kernel.L2239
import Conway.Z11Kernel.L2240

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2230 : rowOpen [336194, 3937504] 3 80 9 23 [8, 11] = true := by
  decide +kernel

theorem step_2230_0 : step 0 [336194, 3937504] 3 80 9 23 5 [8, 11] = some (4, 80, 9, 23, 5, [8, 11]) := by
  decide +kernel

theorem step_2230_1 : step 1 [336194, 3937504] 3 80 9 23 5 [8, 11] = some (4, 296, 8, 22, 5, [6, 10]) := by
  decide +kernel

theorem step_2230_2 : step 2 [336194, 3937504] 3 80 9 23 5 [8, 11] = some (4, 512, 7, 19, 5, [4, 9]) := by
  decide +kernel

theorem step_2230_3 : step 3 [336194, 3937504] 3 80 9 23 5 [8, 11] = some (4, 728, 6, 14, 5, [2, 8]) := by
  decide +kernel

theorem step_2230_4 : step 4 [336194, 3937504] 3 80 9 23 5 [8, 11] = some (4, 944, 5, 7, 5, [0, 7]) := by
  decide +kernel

theorem step_2230_5 : step 5 [336194, 3937504] 3 80 9 23 5 [8, 11] = none := by
  decide +kernel

theorem shape_2230 : search 180 [336194, 3937504] 3 80 9 23 5 9 [8, 11] =
    (((((search 179 [336194, 3937504] 4 80 9 23 5 9 [8, 11] ++ search 179 [336194, 3937504] 4 296 8 22 5 9 [6, 10]) ++ search 179 [336194, 3937504] 4 512 7 19 5 9 [4, 9]) ++ search 179 [336194, 3937504] 4 728 6 14 5 9 [2, 8]) ++ search 179 [336194, 3937504] 4 944 5 7 5 9 [0, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2230]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2230_0, step_2230_1, step_2230_2, step_2230_3, step_2230_4, step_2230_5]

theorem empty_2230 : search 180 [336194, 3937504] 3 80 9 23 5 9 [8, 11] = [] := by
  rw [shape_2230]
  rw [leaf_2231, empty_2232, leaf_2238, leaf_2239, leaf_2240]
  rfl
