import Conway.Z11Kernel
import Conway.Z11Kernel.L2396
import Conway.Z11Kernel.L2397
import Conway.Z11Kernel.E2398
import Conway.Z11Kernel.E2542
import Conway.Z11Kernel.L2640
import Conway.Z11Kernel.L2641

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2395 : rowOpen [2015584] 4 2 12 30 [12] = true := by
  decide +kernel

theorem step_2395_0 : step 0 [2015584] 4 2 12 30 5 [12] = some (5, 2, 12, 30, 5, [12]) := by
  decide +kernel

theorem step_2395_1 : step 1 [2015584] 4 2 12 30 5 [12] = some (5, 1298, 11, 29, 5, [11]) := by
  decide +kernel

theorem step_2395_2 : step 2 [2015584] 4 2 12 30 5 [12] = some (5, 2594, 10, 26, 5, [10]) := by
  decide +kernel

theorem step_2395_3 : step 3 [2015584] 4 2 12 30 5 [12] = some (5, 3890, 9, 21, 5, [9]) := by
  decide +kernel

theorem step_2395_4 : step 4 [2015584] 4 2 12 30 5 [12] = some (5, 5186, 8, 14, 5, [8]) := by
  decide +kernel

theorem step_2395_5 : step 5 [2015584] 4 2 12 30 5 [12] = some (5, 6482, 7, 5, 5, [7]) := by
  decide +kernel

theorem shape_2395 : search 187 [2015584] 4 2 12 30 5 9 [12] =
    (((((search 186 [2015584] 5 2 12 30 5 9 [12] ++ search 186 [2015584] 5 1298 11 29 5 9 [11]) ++ search 186 [2015584] 5 2594 10 26 5 9 [10]) ++ search 186 [2015584] 5 3890 9 21 5 9 [9]) ++ search 186 [2015584] 5 5186 8 14 5 9 [8]) ++ search 186 [2015584] 5 6482 7 5 5 9 [7]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2395]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2395_0, step_2395_1, step_2395_2, step_2395_3, step_2395_4, step_2395_5]

theorem empty_2395 : search 187 [2015584] 4 2 12 30 5 9 [12] = [] := by
  rw [shape_2395]
  rw [leaf_2396, leaf_2397, empty_2398, empty_2542, leaf_2640, leaf_2641]
  rfl
