import Conway.Z11Kernel
import Conway.Z11Kernel.L114
import Conway.Z11Kernel.L115
import Conway.Z11Kernel.E116

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_113 : rowOpen [112014] 6 13215 4 6 [4] = true := by
  decide +kernel

theorem step_113_0 : step 0 [112014] 6 13215 4 6 5 [4] = some (7, 13215, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_113_1 : step 1 [112014] 6 13215 4 6 5 [4] = some (7, 59871, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_113_2 : step 2 [112014] 6 13215 4 6 5 [4] = some (7, 106527, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_113_3 : step 3 [112014] 6 13215 4 6 5 [4] = none := by
  decide +kernel

theorem step_113_4 : step 4 [112014] 6 13215 4 6 5 [4] = none := by
  decide +kernel

theorem step_113_5 : step 5 [112014] 6 13215 4 6 5 [4] = none := by
  decide +kernel

theorem shape_113 : search 185 [112014] 6 13215 4 6 5 9 [4] =
    (((((search 184 [112014] 7 13215 4 6 5 9 [4] ++ search 184 [112014] 7 59871 3 5 5 9 [2]) ++ search 184 [112014] 7 106527 2 2 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_113]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_113_0, step_113_1, step_113_2, step_113_3, step_113_4, step_113_5]

theorem empty_113 : search 185 [112014] 6 13215 4 6 5 9 [4] = [] := by
  rw [shape_113]
  rw [leaf_114, leaf_115, empty_116]
  rfl
