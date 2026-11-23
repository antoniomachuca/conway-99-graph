import Conway.Z11Kernel
import Conway.Z11Kernel.L2861
import Conway.Z11Kernel.L2862
import Conway.Z11Kernel.L2863
import Conway.Z11Kernel.L2864
import Conway.Z11Kernel.L2865

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2860 : rowOpen [2015584, 5950154, 2111834] 4 115 9 23 [9, 19, 17] = true := by
  decide +kernel

theorem step_2860_0 : step 0 [2015584, 5950154, 2111834] 4 115 9 23 5 [9, 19, 17] = some (5, 115, 9, 23, 5, [9, 19, 17]) := by
  decide +kernel

theorem step_2860_1 : step 1 [2015584, 5950154, 2111834] 4 115 9 23 5 [9, 19, 17] = some (5, 1411, 8, 22, 5, [8, 18, 14]) := by
  decide +kernel

theorem step_2860_2 : step 2 [2015584, 5950154, 2111834] 4 115 9 23 5 [9, 19, 17] = some (5, 2707, 7, 19, 5, [7, 17, 11]) := by
  decide +kernel

theorem step_2860_3 : step 3 [2015584, 5950154, 2111834] 4 115 9 23 5 [9, 19, 17] = some (5, 4003, 6, 14, 5, [6, 16, 8]) := by
  decide +kernel

theorem step_2860_4 : step 4 [2015584, 5950154, 2111834] 4 115 9 23 5 [9, 19, 17] = some (5, 5299, 5, 7, 5, [5, 15, 5]) := by
  decide +kernel

theorem step_2860_5 : step 5 [2015584, 5950154, 2111834] 4 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem shape_2860 : search 172 [2015584, 5950154, 2111834] 4 115 9 23 5 9 [9, 19, 17] =
    (((((search 171 [2015584, 5950154, 2111834] 5 115 9 23 5 9 [9, 19, 17] ++ search 171 [2015584, 5950154, 2111834] 5 1411 8 22 5 9 [8, 18, 14]) ++ search 171 [2015584, 5950154, 2111834] 5 2707 7 19 5 9 [7, 17, 11]) ++ search 171 [2015584, 5950154, 2111834] 5 4003 6 14 5 9 [6, 16, 8]) ++ search 171 [2015584, 5950154, 2111834] 5 5299 5 7 5 9 [5, 15, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2860]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2860_0, step_2860_1, step_2860_2, step_2860_3, step_2860_4, step_2860_5]

theorem empty_2860 : search 172 [2015584, 5950154, 2111834] 4 115 9 23 5 9 [9, 19, 17] = [] := by
  rw [shape_2860]
  rw [leaf_2861, leaf_2862, leaf_2863, leaf_2864, leaf_2865]
  rfl
