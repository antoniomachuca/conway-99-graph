import Conway.Z11Kernel
import Conway.Z11Kernel.L8552
import Conway.Z11Kernel.L8553
import Conway.Z11Kernel.E8554
import Conway.Z11Kernel.L8581

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8551 : rowOpen [2015584] 6 9938 6 12 [6] = true := by
  decide +kernel

theorem step_8551_0 : step 0 [2015584] 6 9938 6 12 5 [6] = some (7, 9938, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_8551_1 : step 1 [2015584] 6 9938 6 12 5 [6] = some (7, 56594, 5, 11, 5, [5]) := by
  decide +kernel

theorem step_8551_2 : step 2 [2015584] 6 9938 6 12 5 [6] = some (7, 103250, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_8551_3 : step 3 [2015584] 6 9938 6 12 5 [6] = some (7, 149906, 3, 3, 5, [3]) := by
  decide +kernel

theorem step_8551_4 : step 4 [2015584] 6 9938 6 12 5 [6] = none := by
  decide +kernel

theorem step_8551_5 : step 5 [2015584] 6 9938 6 12 5 [6] = none := by
  decide +kernel

theorem shape_8551 : search 185 [2015584] 6 9938 6 12 5 9 [6] =
    (((((search 184 [2015584] 7 9938 6 12 5 9 [6] ++ search 184 [2015584] 7 56594 5 11 5 9 [5]) ++ search 184 [2015584] 7 103250 4 8 5 9 [4]) ++ search 184 [2015584] 7 149906 3 3 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8551]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8551_0, step_8551_1, step_8551_2, step_8551_3, step_8551_4, step_8551_5]

theorem empty_8551 : search 185 [2015584] 6 9938 6 12 5 9 [6] = [] := by
  rw [shape_8551]
  rw [leaf_8552, leaf_8553, empty_8554, leaf_8581]
  rfl
