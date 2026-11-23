import Conway.Z11Kernel
import Conway.Z11Kernel.L8583
import Conway.Z11Kernel.E8584
import Conway.Z11Kernel.E8611
import Conway.Z11Kernel.L8649

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8582 : rowOpen [2015584] 6 17714 5 9 [5] = true := by
  decide +kernel

theorem step_8582_0 : step 0 [2015584] 6 17714 5 9 5 [5] = some (7, 17714, 5, 9, 5, [5]) := by
  decide +kernel

theorem step_8582_1 : step 1 [2015584] 6 17714 5 9 5 [5] = some (7, 64370, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_8582_2 : step 2 [2015584] 6 17714 5 9 5 [5] = some (7, 111026, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_8582_3 : step 3 [2015584] 6 17714 5 9 5 [5] = some (7, 157682, 2, 0, 5, [2]) := by
  decide +kernel

theorem step_8582_4 : step 4 [2015584] 6 17714 5 9 5 [5] = none := by
  decide +kernel

theorem step_8582_5 : step 5 [2015584] 6 17714 5 9 5 [5] = none := by
  decide +kernel

theorem shape_8582 : search 185 [2015584] 6 17714 5 9 5 9 [5] =
    (((((search 184 [2015584] 7 17714 5 9 5 9 [5] ++ search 184 [2015584] 7 64370 4 8 5 9 [4]) ++ search 184 [2015584] 7 111026 3 5 5 9 [3]) ++ search 184 [2015584] 7 157682 2 0 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8582]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8582_0, step_8582_1, step_8582_2, step_8582_3, step_8582_4, step_8582_5]

theorem empty_8582 : search 185 [2015584] 6 17714 5 9 5 9 [5] = [] := by
  rw [shape_8582]
  rw [leaf_8583, empty_8584, empty_8611, leaf_8649]
  rfl
