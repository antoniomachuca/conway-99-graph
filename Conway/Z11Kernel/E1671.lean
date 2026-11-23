import Conway.Z11Kernel
import Conway.Z11Kernel.L1672
import Conway.Z11Kernel.E1673
import Conway.Z11Kernel.E1691
import Conway.Z11Kernel.E1705
import Conway.Z11Kernel.L1745

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1671 : rowOpen [57584] 4 255 9 23 [8] = true := by
  decide +kernel

theorem step_1671_0 : step 0 [57584] 4 255 9 23 5 [8] = some (5, 255, 9, 23, 5, [8]) := by
  decide +kernel

theorem step_1671_1 : step 1 [57584] 4 255 9 23 5 [8] = some (5, 1551, 8, 22, 5, [6]) := by
  decide +kernel

theorem step_1671_2 : step 2 [57584] 4 255 9 23 5 [8] = some (5, 2847, 7, 19, 5, [4]) := by
  decide +kernel

theorem step_1671_3 : step 3 [57584] 4 255 9 23 5 [8] = some (5, 4143, 6, 14, 5, [2]) := by
  decide +kernel

theorem step_1671_4 : step 4 [57584] 4 255 9 23 5 [8] = some (5, 5439, 5, 7, 5, [0]) := by
  decide +kernel

theorem step_1671_5 : step 5 [57584] 4 255 9 23 5 [8] = none := by
  decide +kernel

theorem shape_1671 : search 187 [57584] 4 255 9 23 5 9 [8] =
    (((((search 186 [57584] 5 255 9 23 5 9 [8] ++ search 186 [57584] 5 1551 8 22 5 9 [6]) ++ search 186 [57584] 5 2847 7 19 5 9 [4]) ++ search 186 [57584] 5 4143 6 14 5 9 [2]) ++ search 186 [57584] 5 5439 5 7 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1671]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1671_0, step_1671_1, step_1671_2, step_1671_3, step_1671_4, step_1671_5]

theorem empty_1671 : search 187 [57584] 4 255 9 23 5 9 [8] = [] := by
  rw [shape_1671]
  rw [leaf_1672, empty_1673, empty_1691, empty_1705, leaf_1745]
  rfl
