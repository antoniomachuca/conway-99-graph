import Conway.Z11Kernel
import Conway.Z11Kernel.E2310
import Conway.Z11Kernel.L2330
import Conway.Z11Kernel.L2331
import Conway.Z11Kernel.L2332
import Conway.Z11Kernel.L2333

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2309 : rowOpen [336194, 5374984] 3 80 9 23 [8, 11] = true := by
  decide +kernel

theorem step_2309_0 : step 0 [336194, 5374984] 3 80 9 23 5 [8, 11] = some (4, 80, 9, 23, 5, [8, 11]) := by
  decide +kernel

theorem step_2309_1 : step 1 [336194, 5374984] 3 80 9 23 5 [8, 11] = some (4, 296, 8, 22, 5, [6, 9]) := by
  decide +kernel

theorem step_2309_2 : step 2 [336194, 5374984] 3 80 9 23 5 [8, 11] = some (4, 512, 7, 19, 5, [4, 7]) := by
  decide +kernel

theorem step_2309_3 : step 3 [336194, 5374984] 3 80 9 23 5 [8, 11] = some (4, 728, 6, 14, 5, [2, 5]) := by
  decide +kernel

theorem step_2309_4 : step 4 [336194, 5374984] 3 80 9 23 5 [8, 11] = some (4, 944, 5, 7, 5, [0, 3]) := by
  decide +kernel

theorem step_2309_5 : step 5 [336194, 5374984] 3 80 9 23 5 [8, 11] = none := by
  decide +kernel

theorem shape_2309 : search 180 [336194, 5374984] 3 80 9 23 5 9 [8, 11] =
    (((((search 179 [336194, 5374984] 4 80 9 23 5 9 [8, 11] ++ search 179 [336194, 5374984] 4 296 8 22 5 9 [6, 9]) ++ search 179 [336194, 5374984] 4 512 7 19 5 9 [4, 7]) ++ search 179 [336194, 5374984] 4 728 6 14 5 9 [2, 5]) ++ search 179 [336194, 5374984] 4 944 5 7 5 9 [0, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2309]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2309_0, step_2309_1, step_2309_2, step_2309_3, step_2309_4, step_2309_5]

theorem empty_2309 : search 180 [336194, 5374984] 3 80 9 23 5 9 [8, 11] = [] := by
  rw [shape_2309]
  rw [empty_2310, leaf_2330, leaf_2331, leaf_2332, leaf_2333]
  rfl
