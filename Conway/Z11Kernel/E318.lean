import Conway.Z11Kernel
import Conway.Z11Kernel.L319
import Conway.Z11Kernel.L320
import Conway.Z11Kernel.E321

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_318 : rowOpen [112014] 6 16899 5 13 [4] = true := by
  decide +kernel

theorem step_318_0 : step 0 [112014] 6 16899 5 13 5 [4] = some (7, 16899, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_318_1 : step 1 [112014] 6 16899 5 13 5 [4] = some (7, 63555, 4, 12, 5, [2]) := by
  decide +kernel

theorem step_318_2 : step 2 [112014] 6 16899 5 13 5 [4] = some (7, 110211, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_318_3 : step 3 [112014] 6 16899 5 13 5 [4] = none := by
  decide +kernel

theorem step_318_4 : step 4 [112014] 6 16899 5 13 5 [4] = none := by
  decide +kernel

theorem step_318_5 : step 5 [112014] 6 16899 5 13 5 [4] = none := by
  decide +kernel

theorem shape_318 : search 185 [112014] 6 16899 5 13 5 9 [4] =
    (((((search 184 [112014] 7 16899 5 13 5 9 [4] ++ search 184 [112014] 7 63555 4 12 5 9 [2]) ++ search 184 [112014] 7 110211 3 9 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_318]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_318_0, step_318_1, step_318_2, step_318_3, step_318_4, step_318_5]

theorem empty_318 : search 185 [112014] 6 16899 5 13 5 9 [4] = [] := by
  rw [shape_318]
  rw [leaf_319, leaf_320, empty_321]
  rfl
