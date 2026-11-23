import Conway.Z11Kernel
import Conway.Z11Kernel.L2071
import Conway.Z11Kernel.L2072
import Conway.Z11Kernel.E2073
import Conway.Z11Kernel.L2084
import Conway.Z11Kernel.L2085

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2070 : rowOpen [336194, 2350984] 3 80 9 23 [8, 11] = true := by
  decide +kernel

theorem step_2070_0 : step 0 [336194, 2350984] 3 80 9 23 5 [8, 11] = some (4, 80, 9, 23, 5, [8, 11]) := by
  decide +kernel

theorem step_2070_1 : step 1 [336194, 2350984] 3 80 9 23 5 [8, 11] = some (4, 296, 8, 22, 5, [6, 11]) := by
  decide +kernel

theorem step_2070_2 : step 2 [336194, 2350984] 3 80 9 23 5 [8, 11] = some (4, 512, 7, 19, 5, [4, 11]) := by
  decide +kernel

theorem step_2070_3 : step 3 [336194, 2350984] 3 80 9 23 5 [8, 11] = some (4, 728, 6, 14, 5, [2, 11]) := by
  decide +kernel

theorem step_2070_4 : step 4 [336194, 2350984] 3 80 9 23 5 [8, 11] = some (4, 944, 5, 7, 5, [0, 11]) := by
  decide +kernel

theorem step_2070_5 : step 5 [336194, 2350984] 3 80 9 23 5 [8, 11] = none := by
  decide +kernel

theorem shape_2070 : search 180 [336194, 2350984] 3 80 9 23 5 9 [8, 11] =
    (((((search 179 [336194, 2350984] 4 80 9 23 5 9 [8, 11] ++ search 179 [336194, 2350984] 4 296 8 22 5 9 [6, 11]) ++ search 179 [336194, 2350984] 4 512 7 19 5 9 [4, 11]) ++ search 179 [336194, 2350984] 4 728 6 14 5 9 [2, 11]) ++ search 179 [336194, 2350984] 4 944 5 7 5 9 [0, 11]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2070]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2070_0, step_2070_1, step_2070_2, step_2070_3, step_2070_4, step_2070_5]

theorem empty_2070 : search 180 [336194, 2350984] 3 80 9 23 5 9 [8, 11] = [] := by
  rw [shape_2070]
  rw [leaf_2071, leaf_2072, empty_2073, leaf_2084, leaf_2085]
  rfl
