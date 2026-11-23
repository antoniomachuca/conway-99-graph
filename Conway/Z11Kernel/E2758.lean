import Conway.Z11Kernel
import Conway.Z11Kernel.L2759
import Conway.Z11Kernel.L2760
import Conway.Z11Kernel.L2761
import Conway.Z11Kernel.L2762
import Conway.Z11Kernel.L2763

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2758 : rowOpen [2015584, 4589354, 3472634] 4 115 9 23 [9, 19, 17] = true := by
  decide +kernel

theorem step_2758_0 : step 0 [2015584, 4589354, 3472634] 4 115 9 23 5 [9, 19, 17] = some (5, 115, 9, 23, 5, [9, 19, 17]) := by
  decide +kernel

theorem step_2758_1 : step 1 [2015584, 4589354, 3472634] 4 115 9 23 5 [9, 19, 17] = some (5, 1411, 8, 22, 5, [8, 18, 14]) := by
  decide +kernel

theorem step_2758_2 : step 2 [2015584, 4589354, 3472634] 4 115 9 23 5 [9, 19, 17] = some (5, 2707, 7, 19, 5, [7, 17, 11]) := by
  decide +kernel

theorem step_2758_3 : step 3 [2015584, 4589354, 3472634] 4 115 9 23 5 [9, 19, 17] = some (5, 4003, 6, 14, 5, [6, 16, 8]) := by
  decide +kernel

theorem step_2758_4 : step 4 [2015584, 4589354, 3472634] 4 115 9 23 5 [9, 19, 17] = some (5, 5299, 5, 7, 5, [5, 15, 5]) := by
  decide +kernel

theorem step_2758_5 : step 5 [2015584, 4589354, 3472634] 4 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem shape_2758 : search 172 [2015584, 4589354, 3472634] 4 115 9 23 5 9 [9, 19, 17] =
    (((((search 171 [2015584, 4589354, 3472634] 5 115 9 23 5 9 [9, 19, 17] ++ search 171 [2015584, 4589354, 3472634] 5 1411 8 22 5 9 [8, 18, 14]) ++ search 171 [2015584, 4589354, 3472634] 5 2707 7 19 5 9 [7, 17, 11]) ++ search 171 [2015584, 4589354, 3472634] 5 4003 6 14 5 9 [6, 16, 8]) ++ search 171 [2015584, 4589354, 3472634] 5 5299 5 7 5 9 [5, 15, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2758]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2758_0, step_2758_1, step_2758_2, step_2758_3, step_2758_4, step_2758_5]

theorem empty_2758 : search 172 [2015584, 4589354, 3472634] 4 115 9 23 5 9 [9, 19, 17] = [] := by
  rw [shape_2758]
  rw [leaf_2759, leaf_2760, leaf_2761, leaf_2762, leaf_2763]
  rfl
