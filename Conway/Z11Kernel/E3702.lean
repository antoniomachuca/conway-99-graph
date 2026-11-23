import Conway.Z11Kernel
import Conway.Z11Kernel.L3703
import Conway.Z11Kernel.L3704
import Conway.Z11Kernel.L3705
import Conway.Z11Kernel.E3706
import Conway.Z11Kernel.L3731

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3702 : rowOpen [2015584, 5470634] 5 1946 8 20 [8, 12] = true := by
  decide +kernel

theorem step_3702_0 : step 0 [2015584, 5470634] 5 1946 8 20 5 [8, 12] = some (6, 1946, 8, 20, 5, [8, 12]) := by
  decide +kernel

theorem step_3702_1 : step 1 [2015584, 5470634] 5 1946 8 20 5 [8, 12] = some (6, 9722, 7, 19, 5, [7, 11]) := by
  decide +kernel

theorem step_3702_2 : step 2 [2015584, 5470634] 5 1946 8 20 5 [8, 12] = some (6, 17498, 6, 16, 5, [6, 10]) := by
  decide +kernel

theorem step_3702_3 : step 3 [2015584, 5470634] 5 1946 8 20 5 [8, 12] = some (6, 25274, 5, 11, 5, [5, 9]) := by
  decide +kernel

theorem step_3702_4 : step 4 [2015584, 5470634] 5 1946 8 20 5 [8, 12] = some (6, 33050, 4, 4, 5, [4, 8]) := by
  decide +kernel

theorem step_3702_5 : step 5 [2015584, 5470634] 5 1946 8 20 5 [8, 12] = none := by
  decide +kernel

theorem shape_3702 : search 178 [2015584, 5470634] 5 1946 8 20 5 9 [8, 12] =
    (((((search 177 [2015584, 5470634] 6 1946 8 20 5 9 [8, 12] ++ search 177 [2015584, 5470634] 6 9722 7 19 5 9 [7, 11]) ++ search 177 [2015584, 5470634] 6 17498 6 16 5 9 [6, 10]) ++ search 177 [2015584, 5470634] 6 25274 5 11 5 9 [5, 9]) ++ search 177 [2015584, 5470634] 6 33050 4 4 5 9 [4, 8]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3702]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3702_0, step_3702_1, step_3702_2, step_3702_3, step_3702_4, step_3702_5]

theorem empty_3702 : search 178 [2015584, 5470634] 5 1946 8 20 5 9 [8, 12] = [] := by
  rw [shape_3702]
  rw [leaf_3703, leaf_3704, leaf_3705, empty_3706, leaf_3731]
  rfl
