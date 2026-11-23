import Conway.Z11Kernel
import Conway.Z11Kernel.L316
import Conway.Z11Kernel.L317
import Conway.Z11Kernel.E318
import Conway.Z11Kernel.L339
import Conway.Z11Kernel.L340

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_315 : rowOpen [112014] 5 1347 7 17 [8] = true := by
  decide +kernel

theorem step_315_0 : step 0 [112014] 5 1347 7 17 5 [8] = some (6, 1347, 7, 17, 5, [8]) := by
  decide +kernel

theorem step_315_1 : step 1 [112014] 5 1347 7 17 5 [8] = some (6, 9123, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_315_2 : step 2 [112014] 5 1347 7 17 5 [8] = some (6, 16899, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_315_3 : step 3 [112014] 5 1347 7 17 5 [8] = some (6, 24675, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_315_4 : step 4 [112014] 5 1347 7 17 5 [8] = some (6, 32451, 3, 1, 5, [0]) := by
  decide +kernel

theorem step_315_5 : step 5 [112014] 5 1347 7 17 5 [8] = none := by
  decide +kernel

theorem shape_315 : search 186 [112014] 5 1347 7 17 5 9 [8] =
    (((((search 185 [112014] 6 1347 7 17 5 9 [8] ++ search 185 [112014] 6 9123 6 16 5 9 [6]) ++ search 185 [112014] 6 16899 5 13 5 9 [4]) ++ search 185 [112014] 6 24675 4 8 5 9 [2]) ++ search 185 [112014] 6 32451 3 1 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_315]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_315_0, step_315_1, step_315_2, step_315_3, step_315_4, step_315_5]

theorem empty_315 : search 186 [112014] 5 1347 7 17 5 9 [8] = [] := by
  rw [shape_315]
  rw [leaf_316, leaf_317, empty_318, leaf_339, leaf_340]
  rfl
