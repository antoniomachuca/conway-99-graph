import Conway.Z11Kernel
import Conway.Z11Kernel.L2311
import Conway.Z11Kernel.E2312
import Conway.Z11Kernel.E2318
import Conway.Z11Kernel.E2324
import Conway.Z11Kernel.L2329

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2310 : rowOpen [336194, 5374984] 4 80 9 23 [8, 11] = true := by
  decide +kernel

theorem step_2310_0 : step 0 [336194, 5374984] 4 80 9 23 5 [8, 11] = some (5, 80, 9, 23, 5, [8, 11]) := by
  decide +kernel

theorem step_2310_1 : step 1 [336194, 5374984] 4 80 9 23 5 [8, 11] = some (5, 1376, 8, 22, 5, [7, 10]) := by
  decide +kernel

theorem step_2310_2 : step 2 [336194, 5374984] 4 80 9 23 5 [8, 11] = some (5, 2672, 7, 19, 5, [6, 9]) := by
  decide +kernel

theorem step_2310_3 : step 3 [336194, 5374984] 4 80 9 23 5 [8, 11] = some (5, 3968, 6, 14, 5, [5, 8]) := by
  decide +kernel

theorem step_2310_4 : step 4 [336194, 5374984] 4 80 9 23 5 [8, 11] = some (5, 5264, 5, 7, 5, [4, 7]) := by
  decide +kernel

theorem step_2310_5 : step 5 [336194, 5374984] 4 80 9 23 5 [8, 11] = none := by
  decide +kernel

theorem shape_2310 : search 179 [336194, 5374984] 4 80 9 23 5 9 [8, 11] =
    (((((search 178 [336194, 5374984] 5 80 9 23 5 9 [8, 11] ++ search 178 [336194, 5374984] 5 1376 8 22 5 9 [7, 10]) ++ search 178 [336194, 5374984] 5 2672 7 19 5 9 [6, 9]) ++ search 178 [336194, 5374984] 5 3968 6 14 5 9 [5, 8]) ++ search 178 [336194, 5374984] 5 5264 5 7 5 9 [4, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2310]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2310_0, step_2310_1, step_2310_2, step_2310_3, step_2310_4, step_2310_5]

theorem empty_2310 : search 179 [336194, 5374984] 4 80 9 23 5 9 [8, 11] = [] := by
  rw [shape_2310]
  rw [leaf_2311, empty_2312, empty_2318, empty_2324, leaf_2329]
  rfl
