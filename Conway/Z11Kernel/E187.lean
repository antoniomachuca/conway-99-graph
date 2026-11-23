import Conway.Z11Kernel
import Conway.Z11Kernel.E188
import Conway.Z11Kernel.E193
import Conway.Z11Kernel.E205
import Conway.Z11Kernel.E210

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_187 : rowOpen [112014] 4 687 7 15 [10] = true := by
  decide +kernel

theorem step_187_0 : step 0 [112014] 4 687 7 15 5 [10] = some (5, 687, 7, 15, 5, [10]) := by
  decide +kernel

theorem step_187_1 : step 1 [112014] 4 687 7 15 5 [10] = some (5, 1983, 6, 14, 5, [8]) := by
  decide +kernel

theorem step_187_2 : step 2 [112014] 4 687 7 15 5 [10] = some (5, 3279, 5, 11, 5, [6]) := by
  decide +kernel

theorem step_187_3 : step 3 [112014] 4 687 7 15 5 [10] = some (5, 4575, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_187_4 : step 4 [112014] 4 687 7 15 5 [10] = none := by
  decide +kernel

theorem step_187_5 : step 5 [112014] 4 687 7 15 5 [10] = none := by
  decide +kernel

theorem shape_187 : search 187 [112014] 4 687 7 15 5 9 [10] =
    (((((search 186 [112014] 5 687 7 15 5 9 [10] ++ search 186 [112014] 5 1983 6 14 5 9 [8]) ++ search 186 [112014] 5 3279 5 11 5 9 [6]) ++ search 186 [112014] 5 4575 4 6 5 9 [4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_187]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_187_0, step_187_1, step_187_2, step_187_3, step_187_4, step_187_5]

theorem empty_187 : search 187 [112014] 4 687 7 15 5 9 [10] = [] := by
  rw [shape_187]
  rw [empty_188, empty_193, empty_205, empty_210]
  rfl
