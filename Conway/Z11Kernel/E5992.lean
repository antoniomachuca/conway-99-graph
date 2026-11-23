import Conway.Z11Kernel
import Conway.Z11Kernel.L5993
import Conway.Z11Kernel.E5994
import Conway.Z11Kernel.E6085

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5992 : rowOpen [2015584] 6 34130 4 6 [4] = true := by
  decide +kernel

theorem step_5992_0 : step 0 [2015584] 6 34130 4 6 5 [4] = some (7, 34130, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_5992_1 : step 1 [2015584] 6 34130 4 6 5 [4] = some (7, 80786, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_5992_2 : step 2 [2015584] 6 34130 4 6 5 [4] = some (7, 127442, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_5992_3 : step 3 [2015584] 6 34130 4 6 5 [4] = none := by
  decide +kernel

theorem step_5992_4 : step 4 [2015584] 6 34130 4 6 5 [4] = none := by
  decide +kernel

theorem step_5992_5 : step 5 [2015584] 6 34130 4 6 5 [4] = none := by
  decide +kernel

theorem shape_5992 : search 185 [2015584] 6 34130 4 6 5 9 [4] =
    (((((search 184 [2015584] 7 34130 4 6 5 9 [4] ++ search 184 [2015584] 7 80786 3 5 5 9 [3]) ++ search 184 [2015584] 7 127442 2 2 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5992]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5992_0, step_5992_1, step_5992_2, step_5992_3, step_5992_4, step_5992_5]

theorem empty_5992 : search 185 [2015584] 6 34130 4 6 5 9 [4] = [] := by
  rw [shape_5992]
  rw [leaf_5993, empty_5994, empty_6085]
  rfl
