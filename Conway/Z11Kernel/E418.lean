import Conway.Z11Kernel
import Conway.Z11Kernel.E419
import Conway.Z11Kernel.L428
import Conway.Z11Kernel.L429
import Conway.Z11Kernel.E430

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_418 : rowOpen [112014] 7 109131 3 9 [0] = true := by
  decide +kernel

theorem step_418_0 : step 0 [112014] 7 109131 3 9 5 [0] = some (8, 109131, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_418_1 : step 1 [112014] 7 109131 3 9 5 [0] = some (8, 389067, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_418_2 : step 2 [112014] 7 109131 3 9 5 [0] = some (8, 669003, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_418_3 : step 3 [112014] 7 109131 3 9 5 [0] = some (8, 948939, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_418_4 : step 4 [112014] 7 109131 3 9 5 [0] = none := by
  decide +kernel

theorem step_418_5 : step 5 [112014] 7 109131 3 9 5 [0] = none := by
  decide +kernel

theorem shape_418 : search 184 [112014] 7 109131 3 9 5 9 [0] =
    (((((search 183 [112014] 8 109131 3 9 5 9 [0] ++ search 183 [112014] 8 389067 2 8 5 9 [0]) ++ search 183 [112014] 8 669003 1 5 5 9 [0]) ++ search 183 [112014] 8 948939 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_418]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_418_0, step_418_1, step_418_2, step_418_3, step_418_4, step_418_5]

theorem empty_418 : search 184 [112014] 7 109131 3 9 5 9 [0] = [] := by
  rw [shape_418]
  rw [empty_419, leaf_428, leaf_429, empty_430]
  rfl
