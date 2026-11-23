import Conway.Z11Kernel
import Conway.Z11Kernel.L2726
import Conway.Z11Kernel.L2727
import Conway.Z11Kernel.L2728
import Conway.Z11Kernel.L2729
import Conway.Z11Kernel.L2730

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2725 : rowOpen [2015584, 7388714] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_2725_0 : step 0 [2015584, 7388714] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_2725_1 : step 1 [2015584, 7388714] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 17]) := by
  decide +kernel

theorem step_2725_2 : step 2 [2015584, 7388714] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 16]) := by
  decide +kernel

theorem step_2725_3 : step 3 [2015584, 7388714] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 15]) := by
  decide +kernel

theorem step_2725_4 : step 4 [2015584, 7388714] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 14]) := by
  decide +kernel

theorem step_2725_5 : step 5 [2015584, 7388714] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_2725 : search 180 [2015584, 7388714] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 7388714] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 7388714] 4 290 9 23 5 9 [7, 17]) ++ search 179 [2015584, 7388714] 4 506 8 20 5 9 [6, 16]) ++ search 179 [2015584, 7388714] 4 722 7 15 5 9 [5, 15]) ++ search 179 [2015584, 7388714] 4 938 6 8 5 9 [4, 14]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2725]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2725_0, step_2725_1, step_2725_2, step_2725_3, step_2725_4, step_2725_5]

theorem empty_2725 : search 180 [2015584, 7388714] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_2725]
  rw [leaf_2726, leaf_2727, leaf_2728, leaf_2729, leaf_2730]
  rfl
