import Conway.Z11Kernel
import Conway.Z11Kernel.L2803
import Conway.Z11Kernel.L2804
import Conway.Z11Kernel.E2805

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2802 : rowOpen [2015584, 4122794] 8 579962 2 4 [2, 4] = true := by
  decide +kernel

theorem step_2802_0 : step 0 [2015584, 4122794] 8 579962 2 4 5 [2, 4] = some (9, 579962, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_2802_1 : step 1 [2015584, 4122794] 8 579962 2 4 5 [2, 4] = some (9, 2259578, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_2802_2 : step 2 [2015584, 4122794] 8 579962 2 4 5 [2, 4] = some (9, 3939194, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_2802_3 : step 3 [2015584, 4122794] 8 579962 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_2802_4 : step 4 [2015584, 4122794] 8 579962 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_2802_5 : step 5 [2015584, 4122794] 8 579962 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_2802 : search 175 [2015584, 4122794] 8 579962 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4122794] 9 579962 2 4 5 9 [2, 4] ++ search 174 [2015584, 4122794] 9 2259578 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4122794] 9 3939194 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2802]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2802_0, step_2802_1, step_2802_2, step_2802_3, step_2802_4, step_2802_5]

theorem empty_2802 : search 175 [2015584, 4122794] 8 579962 2 4 5 9 [2, 4] = [] := by
  rw [shape_2802]
  rw [leaf_2803, leaf_2804, empty_2805]
  rfl
