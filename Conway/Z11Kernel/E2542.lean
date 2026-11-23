import Conway.Z11Kernel
import Conway.Z11Kernel.L2543
import Conway.Z11Kernel.L2544
import Conway.Z11Kernel.E2545
import Conway.Z11Kernel.E2613
import Conway.Z11Kernel.L2639

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2542 : rowOpen [2015584] 5 3890 9 21 [9] = true := by
  decide +kernel

theorem step_2542_0 : step 0 [2015584] 5 3890 9 21 5 [9] = some (6, 3890, 9, 21, 5, [9]) := by
  decide +kernel

theorem step_2542_1 : step 1 [2015584] 5 3890 9 21 5 [9] = some (6, 11666, 8, 20, 5, [8]) := by
  decide +kernel

theorem step_2542_2 : step 2 [2015584] 5 3890 9 21 5 [9] = some (6, 19442, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_2542_3 : step 3 [2015584] 5 3890 9 21 5 [9] = some (6, 27218, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_2542_4 : step 4 [2015584] 5 3890 9 21 5 [9] = some (6, 34994, 5, 5, 5, [5]) := by
  decide +kernel

theorem step_2542_5 : step 5 [2015584] 5 3890 9 21 5 [9] = none := by
  decide +kernel

theorem shape_2542 : search 186 [2015584] 5 3890 9 21 5 9 [9] =
    (((((search 185 [2015584] 6 3890 9 21 5 9 [9] ++ search 185 [2015584] 6 11666 8 20 5 9 [8]) ++ search 185 [2015584] 6 19442 7 17 5 9 [7]) ++ search 185 [2015584] 6 27218 6 12 5 9 [6]) ++ search 185 [2015584] 6 34994 5 5 5 9 [5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2542]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2542_0, step_2542_1, step_2542_2, step_2542_3, step_2542_4, step_2542_5]

theorem empty_2542 : search 186 [2015584] 5 3890 9 21 5 9 [9] = [] := by
  rw [shape_2542]
  rw [leaf_2543, leaf_2544, empty_2545, empty_2613, leaf_2639]
  rfl
