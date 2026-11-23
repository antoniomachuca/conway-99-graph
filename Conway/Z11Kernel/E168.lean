import Conway.Z11Kernel
import Conway.Z11Kernel.L169
import Conway.Z11Kernel.L170
import Conway.Z11Kernel.L171
import Conway.Z11Kernel.L172

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_168 : rowOpen [112014] 5 4359 5 11 [6] = true := by
  decide +kernel

theorem step_168_0 : step 0 [112014] 5 4359 5 11 5 [6] = some (6, 4359, 5, 11, 5, [6]) := by
  decide +kernel

theorem step_168_1 : step 1 [112014] 5 4359 5 11 5 [6] = some (6, 12135, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_168_2 : step 2 [112014] 5 4359 5 11 5 [6] = some (6, 19911, 3, 7, 5, [2]) := by
  decide +kernel

theorem step_168_3 : step 3 [112014] 5 4359 5 11 5 [6] = some (6, 27687, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_168_4 : step 4 [112014] 5 4359 5 11 5 [6] = none := by
  decide +kernel

theorem step_168_5 : step 5 [112014] 5 4359 5 11 5 [6] = none := by
  decide +kernel

theorem shape_168 : search 186 [112014] 5 4359 5 11 5 9 [6] =
    (((((search 185 [112014] 6 4359 5 11 5 9 [6] ++ search 185 [112014] 6 12135 4 10 5 9 [4]) ++ search 185 [112014] 6 19911 3 7 5 9 [2]) ++ search 185 [112014] 6 27687 2 2 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_168]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_168_0, step_168_1, step_168_2, step_168_3, step_168_4, step_168_5]

theorem empty_168 : search 186 [112014] 5 4359 5 11 5 9 [6] = [] := by
  rw [shape_168]
  rw [leaf_169, leaf_170, leaf_171, leaf_172]
  rfl
