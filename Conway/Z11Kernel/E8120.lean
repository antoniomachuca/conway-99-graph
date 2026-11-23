import Conway.Z11Kernel
import Conway.Z11Kernel.L8121
import Conway.Z11Kernel.L8122
import Conway.Z11Kernel.L8123

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8120 : rowOpen [2015584, 679754, 7382234] 3 55 9 23 [9, 17, 19] = true := by
  decide +kernel

theorem step_8120_0 : step 0 [2015584, 679754, 7382234] 3 55 9 23 5 [9, 17, 19] = some (4, 55, 9, 23, 5, [9, 17, 19]) := by
  decide +kernel

theorem step_8120_1 : step 1 [2015584, 679754, 7382234] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem step_8120_2 : step 2 [2015584, 679754, 7382234] 3 55 9 23 5 [9, 17, 19] = some (4, 487, 7, 17, 5, [7, 11, 17]) := by
  decide +kernel

theorem step_8120_3 : step 3 [2015584, 679754, 7382234] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem step_8120_4 : step 4 [2015584, 679754, 7382234] 3 55 9 23 5 [9, 17, 19] = some (4, 919, 5, 3, 5, [5, 5, 15]) := by
  decide +kernel

theorem step_8120_5 : step 5 [2015584, 679754, 7382234] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem shape_8120 : search 173 [2015584, 679754, 7382234] 3 55 9 23 5 9 [9, 17, 19] =
    (((((search 172 [2015584, 679754, 7382234] 4 55 9 23 5 9 [9, 17, 19] ++ []) ++ search 172 [2015584, 679754, 7382234] 4 487 7 17 5 9 [7, 11, 17]) ++ []) ++ search 172 [2015584, 679754, 7382234] 4 919 5 3 5 9 [5, 5, 15]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8120]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8120_0, step_8120_1, step_8120_2, step_8120_3, step_8120_4, step_8120_5]

theorem empty_8120 : search 173 [2015584, 679754, 7382234] 3 55 9 23 5 9 [9, 17, 19] = [] := by
  rw [shape_8120]
  rw [leaf_8121, leaf_8122, leaf_8123]
  rfl
