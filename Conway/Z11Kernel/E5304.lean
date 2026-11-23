import Conway.Z11Kernel
import Conway.Z11Kernel.E5305

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5304 : rowOpen [2015584, 7102514] 8 959474 0 0 [0, 0] = true := by
  decide +kernel

theorem step_5304_0 : step 0 [2015584, 7102514] 8 959474 0 0 5 [0, 0] = some (9, 959474, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5304_1 : step 1 [2015584, 7102514] 8 959474 0 0 5 [0, 0] = none := by
  decide +kernel

theorem step_5304_2 : step 2 [2015584, 7102514] 8 959474 0 0 5 [0, 0] = none := by
  decide +kernel

theorem step_5304_3 : step 3 [2015584, 7102514] 8 959474 0 0 5 [0, 0] = none := by
  decide +kernel

theorem step_5304_4 : step 4 [2015584, 7102514] 8 959474 0 0 5 [0, 0] = none := by
  decide +kernel

theorem step_5304_5 : step 5 [2015584, 7102514] 8 959474 0 0 5 [0, 0] = none := by
  decide +kernel

theorem shape_5304 : search 175 [2015584, 7102514] 8 959474 0 0 5 9 [0, 0] =
    (((((search 174 [2015584, 7102514] 9 959474 0 0 5 9 [0, 0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5304]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5304_0, step_5304_1, step_5304_2, step_5304_3, step_5304_4, step_5304_5]

theorem empty_5304 : search 175 [2015584, 7102514] 8 959474 0 0 5 9 [0, 0] = [] := by
  rw [shape_5304]
  rw [empty_5305]
  rfl
