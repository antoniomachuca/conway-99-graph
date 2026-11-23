import Conway.Z11Kernel
import Conway.Z11Kernel.L2647
import Conway.Z11Kernel.L2648
import Conway.Z11Kernel.L2649
import Conway.Z11Kernel.E2650
import Conway.Z11Kernel.L2698
import Conway.Z11Kernel.L2699

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2646 : rowOpen [2015584] 6 9290 9 27 [9] = true := by
  decide +kernel

theorem step_2646_0 : step 0 [2015584] 6 9290 9 27 5 [9] = some (7, 9290, 9, 27, 5, [9]) := by
  decide +kernel

theorem step_2646_1 : step 1 [2015584] 6 9290 9 27 5 [9] = some (7, 55946, 8, 26, 5, [8]) := by
  decide +kernel

theorem step_2646_2 : step 2 [2015584] 6 9290 9 27 5 [9] = some (7, 102602, 7, 23, 5, [7]) := by
  decide +kernel

theorem step_2646_3 : step 3 [2015584] 6 9290 9 27 5 [9] = some (7, 149258, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_2646_4 : step 4 [2015584] 6 9290 9 27 5 [9] = some (7, 195914, 5, 11, 5, [5]) := by
  decide +kernel

theorem step_2646_5 : step 5 [2015584] 6 9290 9 27 5 [9] = some (7, 242570, 4, 2, 5, [4]) := by
  decide +kernel

theorem shape_2646 : search 185 [2015584] 6 9290 9 27 5 9 [9] =
    (((((search 184 [2015584] 7 9290 9 27 5 9 [9] ++ search 184 [2015584] 7 55946 8 26 5 9 [8]) ++ search 184 [2015584] 7 102602 7 23 5 9 [7]) ++ search 184 [2015584] 7 149258 6 18 5 9 [6]) ++ search 184 [2015584] 7 195914 5 11 5 9 [5]) ++ search 184 [2015584] 7 242570 4 2 5 9 [4]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2646]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2646_0, step_2646_1, step_2646_2, step_2646_3, step_2646_4, step_2646_5]

theorem empty_2646 : search 185 [2015584] 6 9290 9 27 5 9 [9] = [] := by
  rw [shape_2646]
  rw [leaf_2647, leaf_2648, leaf_2649, empty_2650, leaf_2698, leaf_2699]
  rfl
