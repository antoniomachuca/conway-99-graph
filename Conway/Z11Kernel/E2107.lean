import Conway.Z11Kernel
import Conway.Z11Kernel.L2108
import Conway.Z11Kernel.E2109
import Conway.Z11Kernel.L2115
import Conway.Z11Kernel.L2116
import Conway.Z11Kernel.L2117

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2107 : rowOpen [336194, 4028224] 3 80 9 23 [8, 11] = true := by
  decide +kernel

theorem step_2107_0 : step 0 [336194, 4028224] 3 80 9 23 5 [8, 11] = some (4, 80, 9, 23, 5, [8, 11]) := by
  decide +kernel

theorem step_2107_1 : step 1 [336194, 4028224] 3 80 9 23 5 [8, 11] = some (4, 296, 8, 22, 5, [6, 10]) := by
  decide +kernel

theorem step_2107_2 : step 2 [336194, 4028224] 3 80 9 23 5 [8, 11] = some (4, 512, 7, 19, 5, [4, 9]) := by
  decide +kernel

theorem step_2107_3 : step 3 [336194, 4028224] 3 80 9 23 5 [8, 11] = some (4, 728, 6, 14, 5, [2, 8]) := by
  decide +kernel

theorem step_2107_4 : step 4 [336194, 4028224] 3 80 9 23 5 [8, 11] = some (4, 944, 5, 7, 5, [0, 7]) := by
  decide +kernel

theorem step_2107_5 : step 5 [336194, 4028224] 3 80 9 23 5 [8, 11] = none := by
  decide +kernel

theorem shape_2107 : search 180 [336194, 4028224] 3 80 9 23 5 9 [8, 11] =
    (((((search 179 [336194, 4028224] 4 80 9 23 5 9 [8, 11] ++ search 179 [336194, 4028224] 4 296 8 22 5 9 [6, 10]) ++ search 179 [336194, 4028224] 4 512 7 19 5 9 [4, 9]) ++ search 179 [336194, 4028224] 4 728 6 14 5 9 [2, 8]) ++ search 179 [336194, 4028224] 4 944 5 7 5 9 [0, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2107]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2107_0, step_2107_1, step_2107_2, step_2107_3, step_2107_4, step_2107_5]

theorem empty_2107 : search 180 [336194, 4028224] 3 80 9 23 5 9 [8, 11] = [] := by
  rw [shape_2107]
  rw [leaf_2108, empty_2109, leaf_2115, leaf_2116, leaf_2117]
  rfl
