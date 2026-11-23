import Conway.Z11Kernel
import Conway.Z11Kernel.L5746
import Conway.Z11Kernel.E5747

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5745 : rowOpen [2015584, 5625074] 8 757298 1 1 [1, 3] = true := by
  decide +kernel

theorem step_5745_0 : step 0 [2015584, 5625074] 8 757298 1 1 5 [1, 3] = some (9, 757298, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_5745_1 : step 1 [2015584, 5625074] 8 757298 1 1 5 [1, 3] = some (9, 2436914, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5745_2 : step 2 [2015584, 5625074] 8 757298 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_5745_3 : step 3 [2015584, 5625074] 8 757298 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_5745_4 : step 4 [2015584, 5625074] 8 757298 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_5745_5 : step 5 [2015584, 5625074] 8 757298 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_5745 : search 175 [2015584, 5625074] 8 757298 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5625074] 9 757298 1 1 5 9 [1, 3] ++ search 174 [2015584, 5625074] 9 2436914 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5745]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5745_0, step_5745_1, step_5745_2, step_5745_3, step_5745_4, step_5745_5]

theorem empty_5745 : search 175 [2015584, 5625074] 8 757298 1 1 5 9 [1, 3] = [] := by
  rw [shape_5745]
  rw [leaf_5746, empty_5747]
  rfl
