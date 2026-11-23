import Conway.Z11Kernel
import Conway.Z11Kernel.L2137
import Conway.Z11Kernel.E2138
import Conway.Z11Kernel.L2144
import Conway.Z11Kernel.L2145
import Conway.Z11Kernel.L2146

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2136 : rowOpen [336194, 4255024] 3 80 9 23 [8, 11] = true := by
  decide +kernel

theorem step_2136_0 : step 0 [336194, 4255024] 3 80 9 23 5 [8, 11] = some (4, 80, 9, 23, 5, [8, 11]) := by
  decide +kernel

theorem step_2136_1 : step 1 [336194, 4255024] 3 80 9 23 5 [8, 11] = some (4, 296, 8, 22, 5, [6, 10]) := by
  decide +kernel

theorem step_2136_2 : step 2 [336194, 4255024] 3 80 9 23 5 [8, 11] = some (4, 512, 7, 19, 5, [4, 9]) := by
  decide +kernel

theorem step_2136_3 : step 3 [336194, 4255024] 3 80 9 23 5 [8, 11] = some (4, 728, 6, 14, 5, [2, 8]) := by
  decide +kernel

theorem step_2136_4 : step 4 [336194, 4255024] 3 80 9 23 5 [8, 11] = some (4, 944, 5, 7, 5, [0, 7]) := by
  decide +kernel

theorem step_2136_5 : step 5 [336194, 4255024] 3 80 9 23 5 [8, 11] = none := by
  decide +kernel

theorem shape_2136 : search 180 [336194, 4255024] 3 80 9 23 5 9 [8, 11] =
    (((((search 179 [336194, 4255024] 4 80 9 23 5 9 [8, 11] ++ search 179 [336194, 4255024] 4 296 8 22 5 9 [6, 10]) ++ search 179 [336194, 4255024] 4 512 7 19 5 9 [4, 9]) ++ search 179 [336194, 4255024] 4 728 6 14 5 9 [2, 8]) ++ search 179 [336194, 4255024] 4 944 5 7 5 9 [0, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2136]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2136_0, step_2136_1, step_2136_2, step_2136_3, step_2136_4, step_2136_5]

theorem empty_2136 : search 180 [336194, 4255024] 3 80 9 23 5 9 [8, 11] = [] := by
  rw [shape_2136]
  rw [leaf_2137, empty_2138, leaf_2144, leaf_2145, leaf_2146]
  rfl
