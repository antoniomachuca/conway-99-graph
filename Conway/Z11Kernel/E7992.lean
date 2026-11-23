import Conway.Z11Kernel
import Conway.Z11Kernel.L7993
import Conway.Z11Kernel.L7994
import Conway.Z11Kernel.E7995

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7992 : rowOpen [2015584] 7 26570 4 8 [4] = true := by
  decide +kernel

theorem step_7992_0 : step 0 [2015584] 7 26570 4 8 5 [4] = some (8, 26570, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_7992_1 : step 1 [2015584] 7 26570 4 8 5 [4] = some (8, 306506, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_7992_2 : step 2 [2015584] 7 26570 4 8 5 [4] = some (8, 586442, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_7992_3 : step 3 [2015584] 7 26570 4 8 5 [4] = none := by
  decide +kernel

theorem step_7992_4 : step 4 [2015584] 7 26570 4 8 5 [4] = none := by
  decide +kernel

theorem step_7992_5 : step 5 [2015584] 7 26570 4 8 5 [4] = none := by
  decide +kernel

theorem shape_7992 : search 184 [2015584] 7 26570 4 8 5 9 [4] =
    (((((search 183 [2015584] 8 26570 4 8 5 9 [4] ++ search 183 [2015584] 8 306506 3 7 5 9 [3]) ++ search 183 [2015584] 8 586442 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7992]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7992_0, step_7992_1, step_7992_2, step_7992_3, step_7992_4, step_7992_5]

theorem empty_7992 : search 184 [2015584] 7 26570 4 8 5 9 [4] = [] := by
  rw [shape_7992]
  rw [leaf_7993, leaf_7994, empty_7995]
  rfl
