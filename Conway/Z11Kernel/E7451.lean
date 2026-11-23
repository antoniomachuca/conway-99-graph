import Conway.Z11Kernel
import Conway.Z11Kernel.L7452
import Conway.Z11Kernel.L7453
import Conway.Z11Kernel.L7454
import Conway.Z11Kernel.L7455
import Conway.Z11Kernel.L7456

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7451 : rowOpen [2015584, 2591354, 5470634] 4 487 7 17 [7, 11, 17] = true := by
  decide +kernel

theorem step_7451_0 : step 0 [2015584, 2591354, 5470634] 4 487 7 17 5 [7, 11, 17] = some (5, 487, 7, 17, 5, [7, 11, 17]) := by
  decide +kernel

theorem step_7451_1 : step 1 [2015584, 2591354, 5470634] 4 487 7 17 5 [7, 11, 17] = some (5, 1783, 6, 16, 5, [6, 10, 14]) := by
  decide +kernel

theorem step_7451_2 : step 2 [2015584, 2591354, 5470634] 4 487 7 17 5 [7, 11, 17] = some (5, 3079, 5, 13, 5, [5, 9, 11]) := by
  decide +kernel

theorem step_7451_3 : step 3 [2015584, 2591354, 5470634] 4 487 7 17 5 [7, 11, 17] = some (5, 4375, 4, 8, 5, [4, 8, 8]) := by
  decide +kernel

theorem step_7451_4 : step 4 [2015584, 2591354, 5470634] 4 487 7 17 5 [7, 11, 17] = some (5, 5671, 3, 1, 5, [3, 7, 5]) := by
  decide +kernel

theorem step_7451_5 : step 5 [2015584, 2591354, 5470634] 4 487 7 17 5 [7, 11, 17] = none := by
  decide +kernel

theorem shape_7451 : search 172 [2015584, 2591354, 5470634] 4 487 7 17 5 9 [7, 11, 17] =
    (((((search 171 [2015584, 2591354, 5470634] 5 487 7 17 5 9 [7, 11, 17] ++ search 171 [2015584, 2591354, 5470634] 5 1783 6 16 5 9 [6, 10, 14]) ++ search 171 [2015584, 2591354, 5470634] 5 3079 5 13 5 9 [5, 9, 11]) ++ search 171 [2015584, 2591354, 5470634] 5 4375 4 8 5 9 [4, 8, 8]) ++ search 171 [2015584, 2591354, 5470634] 5 5671 3 1 5 9 [3, 7, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7451]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7451_0, step_7451_1, step_7451_2, step_7451_3, step_7451_4, step_7451_5]

theorem empty_7451 : search 172 [2015584, 2591354, 5470634] 4 487 7 17 5 9 [7, 11, 17] = [] := by
  rw [shape_7451]
  rw [leaf_7452, leaf_7453, leaf_7454, leaf_7455, leaf_7456]
  rfl
