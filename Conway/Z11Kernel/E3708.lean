import Conway.Z11Kernel
import Conway.Z11Kernel.L3709
import Conway.Z11Kernel.L3710
import Conway.Z11Kernel.L3711
import Conway.Z11Kernel.E3712

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3708 : rowOpen [2015584, 5470634] 7 71930 4 10 [4, 6] = true := by
  decide +kernel

theorem step_3708_0 : step 0 [2015584, 5470634] 7 71930 4 10 5 [4, 6] = some (8, 71930, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_3708_1 : step 1 [2015584, 5470634] 7 71930 4 10 5 [4, 6] = some (8, 351866, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_3708_2 : step 2 [2015584, 5470634] 7 71930 4 10 5 [4, 6] = some (8, 631802, 2, 6, 5, [2, 4]) := by
  decide +kernel

theorem step_3708_3 : step 3 [2015584, 5470634] 7 71930 4 10 5 [4, 6] = some (8, 911738, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_3708_4 : step 4 [2015584, 5470634] 7 71930 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_3708_5 : step 5 [2015584, 5470634] 7 71930 4 10 5 [4, 6] = none := by
  decide +kernel

theorem shape_3708 : search 176 [2015584, 5470634] 7 71930 4 10 5 9 [4, 6] =
    (((((search 175 [2015584, 5470634] 8 71930 4 10 5 9 [4, 6] ++ search 175 [2015584, 5470634] 8 351866 3 9 5 9 [3, 5]) ++ search 175 [2015584, 5470634] 8 631802 2 6 5 9 [2, 4]) ++ search 175 [2015584, 5470634] 8 911738 1 1 5 9 [1, 3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3708]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3708_0, step_3708_1, step_3708_2, step_3708_3, step_3708_4, step_3708_5]

theorem empty_3708 : search 176 [2015584, 5470634] 7 71930 4 10 5 9 [4, 6] = [] := by
  rw [shape_3708]
  rw [leaf_3709, leaf_3710, leaf_3711, empty_3712]
  rfl
