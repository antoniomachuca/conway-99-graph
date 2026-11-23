import Conway.Z11Kernel
import Conway.Z11Kernel.L2704
import Conway.Z11Kernel.L2705
import Conway.Z11Kernel.E2706
import Conway.Z11Kernel.L2732
import Conway.Z11Kernel.E2733

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2703 : rowOpen [2015584] 7 110378 6 20 [6] = true := by
  decide +kernel

theorem step_2703_0 : step 0 [2015584] 7 110378 6 20 5 [6] = some (8, 110378, 6, 20, 5, [6]) := by
  decide +kernel

theorem step_2703_1 : step 1 [2015584] 7 110378 6 20 5 [6] = some (8, 390314, 5, 19, 5, [5]) := by
  decide +kernel

theorem step_2703_2 : step 2 [2015584] 7 110378 6 20 5 [6] = some (8, 670250, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_2703_3 : step 3 [2015584] 7 110378 6 20 5 [6] = some (8, 950186, 3, 11, 5, [3]) := by
  decide +kernel

theorem step_2703_4 : step 4 [2015584] 7 110378 6 20 5 [6] = some (8, 1230122, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_2703_5 : step 5 [2015584] 7 110378 6 20 5 [6] = none := by
  decide +kernel

theorem shape_2703 : search 184 [2015584] 7 110378 6 20 5 9 [6] =
    (((((search 183 [2015584] 8 110378 6 20 5 9 [6] ++ search 183 [2015584] 8 390314 5 19 5 9 [5]) ++ search 183 [2015584] 8 670250 4 16 5 9 [4]) ++ search 183 [2015584] 8 950186 3 11 5 9 [3]) ++ search 183 [2015584] 8 1230122 2 4 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2703]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2703_0, step_2703_1, step_2703_2, step_2703_3, step_2703_4, step_2703_5]

theorem empty_2703 : search 184 [2015584] 7 110378 6 20 5 9 [6] = [] := by
  rw [shape_2703]
  rw [leaf_2704, leaf_2705, empty_2706, leaf_2732, empty_2733]
  rfl
