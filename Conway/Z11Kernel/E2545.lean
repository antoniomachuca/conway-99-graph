import Conway.Z11Kernel
import Conway.Z11Kernel.L2546
import Conway.Z11Kernel.L2547
import Conway.Z11Kernel.E2548
import Conway.Z11Kernel.E2590
import Conway.Z11Kernel.L2612

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2545 : rowOpen [2015584] 6 19442 7 17 [7] = true := by
  decide +kernel

theorem step_2545_0 : step 0 [2015584] 6 19442 7 17 5 [7] = some (7, 19442, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_2545_1 : step 1 [2015584] 6 19442 7 17 5 [7] = some (7, 66098, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_2545_2 : step 2 [2015584] 6 19442 7 17 5 [7] = some (7, 112754, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_2545_3 : step 3 [2015584] 6 19442 7 17 5 [7] = some (7, 159410, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_2545_4 : step 4 [2015584] 6 19442 7 17 5 [7] = some (7, 206066, 3, 1, 5, [3]) := by
  decide +kernel

theorem step_2545_5 : step 5 [2015584] 6 19442 7 17 5 [7] = none := by
  decide +kernel

theorem shape_2545 : search 185 [2015584] 6 19442 7 17 5 9 [7] =
    (((((search 184 [2015584] 7 19442 7 17 5 9 [7] ++ search 184 [2015584] 7 66098 6 16 5 9 [6]) ++ search 184 [2015584] 7 112754 5 13 5 9 [5]) ++ search 184 [2015584] 7 159410 4 8 5 9 [4]) ++ search 184 [2015584] 7 206066 3 1 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2545]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2545_0, step_2545_1, step_2545_2, step_2545_3, step_2545_4, step_2545_5]

theorem empty_2545 : search 185 [2015584] 6 19442 7 17 5 9 [7] = [] := by
  rw [shape_2545]
  rw [leaf_2546, leaf_2547, empty_2548, empty_2590, leaf_2612]
  rfl
