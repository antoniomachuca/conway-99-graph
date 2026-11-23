import Conway.Z11Kernel
import Conway.Z11Kernel.L1608
import Conway.Z11Kernel.E1609
import Conway.Z11Kernel.E1619
import Conway.Z11Kernel.E1637
import Conway.Z11Kernel.L1646
import Conway.Z11Kernel.L1647

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1607 : rowOpen [57584] 3 3 11 25 [13] = true := by
  decide +kernel

theorem step_1607_0 : step 0 [57584] 3 3 11 25 5 [13] = some (4, 3, 11, 25, 5, [13]) := by
  decide +kernel

theorem step_1607_1 : step 1 [57584] 3 3 11 25 5 [13] = some (4, 219, 10, 24, 5, [11]) := by
  decide +kernel

theorem step_1607_2 : step 2 [57584] 3 3 11 25 5 [13] = some (4, 435, 9, 21, 5, [9]) := by
  decide +kernel

theorem step_1607_3 : step 3 [57584] 3 3 11 25 5 [13] = some (4, 651, 8, 16, 5, [7]) := by
  decide +kernel

theorem step_1607_4 : step 4 [57584] 3 3 11 25 5 [13] = some (4, 867, 7, 9, 5, [5]) := by
  decide +kernel

theorem step_1607_5 : step 5 [57584] 3 3 11 25 5 [13] = some (4, 1083, 6, 0, 5, [3]) := by
  decide +kernel

theorem shape_1607 : search 188 [57584] 3 3 11 25 5 9 [13] =
    (((((search 187 [57584] 4 3 11 25 5 9 [13] ++ search 187 [57584] 4 219 10 24 5 9 [11]) ++ search 187 [57584] 4 435 9 21 5 9 [9]) ++ search 187 [57584] 4 651 8 16 5 9 [7]) ++ search 187 [57584] 4 867 7 9 5 9 [5]) ++ search 187 [57584] 4 1083 6 0 5 9 [3]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1607]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1607_0, step_1607_1, step_1607_2, step_1607_3, step_1607_4, step_1607_5]

theorem empty_1607 : search 188 [57584] 3 3 11 25 5 9 [13] = [] := by
  rw [shape_1607]
  rw [leaf_1608, empty_1609, empty_1619, empty_1637, leaf_1646, leaf_1647]
  rfl
