import Conway.Z11Kernel
import Conway.Z11Kernel.L2707
import Conway.Z11Kernel.L2708
import Conway.Z11Kernel.L2709
import Conway.Z11Kernel.L2710
import Conway.Z11Kernel.E2711

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2706 : rowOpen [2015584] 8 670250 4 16 [4] = true := by
  decide +kernel

theorem step_2706_0 : step 0 [2015584] 8 670250 4 16 5 [4] = some (9, 670250, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_2706_1 : step 1 [2015584] 8 670250 4 16 5 [4] = some (9, 2349866, 3, 15, 5, [3]) := by
  decide +kernel

theorem step_2706_2 : step 2 [2015584] 8 670250 4 16 5 [4] = some (9, 4029482, 2, 12, 5, [2]) := by
  decide +kernel

theorem step_2706_3 : step 3 [2015584] 8 670250 4 16 5 [4] = some (9, 5709098, 1, 7, 5, [1]) := by
  decide +kernel

theorem step_2706_4 : step 4 [2015584] 8 670250 4 16 5 [4] = some (9, 7388714, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2706_5 : step 5 [2015584] 8 670250 4 16 5 [4] = none := by
  decide +kernel

theorem shape_2706 : search 183 [2015584] 8 670250 4 16 5 9 [4] =
    (((((search 182 [2015584] 9 670250 4 16 5 9 [4] ++ search 182 [2015584] 9 2349866 3 15 5 9 [3]) ++ search 182 [2015584] 9 4029482 2 12 5 9 [2]) ++ search 182 [2015584] 9 5709098 1 7 5 9 [1]) ++ search 182 [2015584] 9 7388714 0 0 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2706]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2706_0, step_2706_1, step_2706_2, step_2706_3, step_2706_4, step_2706_5]

theorem empty_2706 : search 183 [2015584] 8 670250 4 16 5 9 [4] = [] := by
  rw [shape_2706]
  rw [leaf_2707, leaf_2708, leaf_2709, leaf_2710, empty_2711]
  rfl
