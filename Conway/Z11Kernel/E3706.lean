import Conway.Z11Kernel
import Conway.Z11Kernel.L3707
import Conway.Z11Kernel.E3708
import Conway.Z11Kernel.L3729
import Conway.Z11Kernel.L3730

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3706 : rowOpen [2015584, 5470634] 6 25274 5 11 [5, 9] = true := by
  decide +kernel

theorem step_3706_0 : step 0 [2015584, 5470634] 6 25274 5 11 5 [5, 9] = some (7, 25274, 5, 11, 5, [5, 9]) := by
  decide +kernel

theorem step_3706_1 : step 1 [2015584, 5470634] 6 25274 5 11 5 [5, 9] = some (7, 71930, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_3706_2 : step 2 [2015584, 5470634] 6 25274 5 11 5 [5, 9] = some (7, 118586, 3, 7, 5, [3, 3]) := by
  decide +kernel

theorem step_3706_3 : step 3 [2015584, 5470634] 6 25274 5 11 5 [5, 9] = some (7, 165242, 2, 2, 5, [2, 0]) := by
  decide +kernel

theorem step_3706_4 : step 4 [2015584, 5470634] 6 25274 5 11 5 [5, 9] = none := by
  decide +kernel

theorem step_3706_5 : step 5 [2015584, 5470634] 6 25274 5 11 5 [5, 9] = none := by
  decide +kernel

theorem shape_3706 : search 177 [2015584, 5470634] 6 25274 5 11 5 9 [5, 9] =
    (((((search 176 [2015584, 5470634] 7 25274 5 11 5 9 [5, 9] ++ search 176 [2015584, 5470634] 7 71930 4 10 5 9 [4, 6]) ++ search 176 [2015584, 5470634] 7 118586 3 7 5 9 [3, 3]) ++ search 176 [2015584, 5470634] 7 165242 2 2 5 9 [2, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3706]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3706_0, step_3706_1, step_3706_2, step_3706_3, step_3706_4, step_3706_5]

theorem empty_3706 : search 177 [2015584, 5470634] 6 25274 5 11 5 9 [5, 9] = [] := by
  rw [shape_3706]
  rw [leaf_3707, empty_3708, leaf_3729, leaf_3730]
  rfl
