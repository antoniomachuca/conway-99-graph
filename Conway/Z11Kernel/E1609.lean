import Conway.Z11Kernel
import Conway.Z11Kernel.L1610
import Conway.Z11Kernel.L1611
import Conway.Z11Kernel.L1612
import Conway.Z11Kernel.E1613
import Conway.Z11Kernel.L1618

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1609 : rowOpen [57584] 4 219 10 24 [11] = true := by
  decide +kernel

theorem step_1609_0 : step 0 [57584] 4 219 10 24 5 [11] = some (5, 219, 10, 24, 5, [11]) := by
  decide +kernel

theorem step_1609_1 : step 1 [57584] 4 219 10 24 5 [11] = some (5, 1515, 9, 23, 5, [9]) := by
  decide +kernel

theorem step_1609_2 : step 2 [57584] 4 219 10 24 5 [11] = some (5, 2811, 8, 20, 5, [7]) := by
  decide +kernel

theorem step_1609_3 : step 3 [57584] 4 219 10 24 5 [11] = some (5, 4107, 7, 15, 5, [5]) := by
  decide +kernel

theorem step_1609_4 : step 4 [57584] 4 219 10 24 5 [11] = some (5, 5403, 6, 8, 5, [3]) := by
  decide +kernel

theorem step_1609_5 : step 5 [57584] 4 219 10 24 5 [11] = none := by
  decide +kernel

theorem shape_1609 : search 187 [57584] 4 219 10 24 5 9 [11] =
    (((((search 186 [57584] 5 219 10 24 5 9 [11] ++ search 186 [57584] 5 1515 9 23 5 9 [9]) ++ search 186 [57584] 5 2811 8 20 5 9 [7]) ++ search 186 [57584] 5 4107 7 15 5 9 [5]) ++ search 186 [57584] 5 5403 6 8 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1609]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1609_0, step_1609_1, step_1609_2, step_1609_3, step_1609_4, step_1609_5]

theorem empty_1609 : search 187 [57584] 4 219 10 24 5 9 [11] = [] := by
  rw [shape_1609]
  rw [leaf_1610, leaf_1611, leaf_1612, empty_1613, leaf_1618]
  rfl
