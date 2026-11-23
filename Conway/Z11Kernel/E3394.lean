import Conway.Z11Kernel
import Conway.Z11Kernel.L3395
import Conway.Z11Kernel.L3396
import Conway.Z11Kernel.L3397
import Conway.Z11Kernel.E3398
import Conway.Z11Kernel.L3427
import Conway.Z11Kernel.L3428

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3394 : rowOpen [2015584, 3844154] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_3394_0 : step 0 [2015584, 3844154] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_3394_1 : step 1 [2015584, 3844154] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 17]) := by
  decide +kernel

theorem step_3394_2 : step 2 [2015584, 3844154] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 16]) := by
  decide +kernel

theorem step_3394_3 : step 3 [2015584, 3844154] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_3394_4 : step 4 [2015584, 3844154] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 14]) := by
  decide +kernel

theorem step_3394_5 : step 5 [2015584, 3844154] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 13]) := by
  decide +kernel

theorem shape_3394 : search 180 [2015584, 3844154] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 3844154] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 3844154] 4 218 11 29 5 9 [11, 17]) ++ search 179 [2015584, 3844154] 4 434 10 26 5 9 [10, 16]) ++ search 179 [2015584, 3844154] 4 650 9 21 5 9 [9, 15]) ++ search 179 [2015584, 3844154] 4 866 8 14 5 9 [8, 14]) ++ search 179 [2015584, 3844154] 4 1082 7 5 5 9 [7, 13]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3394]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3394_0, step_3394_1, step_3394_2, step_3394_3, step_3394_4, step_3394_5]

theorem empty_3394 : search 180 [2015584, 3844154] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_3394]
  rw [leaf_3395, leaf_3396, leaf_3397, empty_3398, leaf_3427, leaf_3428]
  rfl
