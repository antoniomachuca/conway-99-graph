import Conway.Z11Kernel
import Conway.Z11Kernel.L5301
import Conway.Z11Kernel.L5302
import Conway.Z11Kernel.L5303
import Conway.Z11Kernel.E5304

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5300 : rowOpen [2015584, 7102514] 7 119666 3 9 [3, 3] = true := by
  decide +kernel

theorem step_5300_0 : step 0 [2015584, 7102514] 7 119666 3 9 5 [3, 3] = some (8, 119666, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_5300_1 : step 1 [2015584, 7102514] 7 119666 3 9 5 [3, 3] = some (8, 399602, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_5300_2 : step 2 [2015584, 7102514] 7 119666 3 9 5 [3, 3] = some (8, 679538, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_5300_3 : step 3 [2015584, 7102514] 7 119666 3 9 5 [3, 3] = some (8, 959474, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5300_4 : step 4 [2015584, 7102514] 7 119666 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_5300_5 : step 5 [2015584, 7102514] 7 119666 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_5300 : search 176 [2015584, 7102514] 7 119666 3 9 5 9 [3, 3] =
    (((((search 175 [2015584, 7102514] 8 119666 3 9 5 9 [3, 3] ++ search 175 [2015584, 7102514] 8 399602 2 8 5 9 [2, 2]) ++ search 175 [2015584, 7102514] 8 679538 1 5 5 9 [1, 1]) ++ search 175 [2015584, 7102514] 8 959474 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5300]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5300_0, step_5300_1, step_5300_2, step_5300_3, step_5300_4, step_5300_5]

theorem empty_5300 : search 176 [2015584, 7102514] 7 119666 3 9 5 9 [3, 3] = [] := by
  rw [shape_5300]
  rw [leaf_5301, leaf_5302, leaf_5303, empty_5304]
  rfl
