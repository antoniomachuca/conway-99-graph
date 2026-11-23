import Conway.Z11Kernel
import Conway.Z11Kernel.E1649
import Conway.Z11Kernel.E1671
import Conway.Z11Kernel.E1746
import Conway.Z11Kernel.E1756
import Conway.Z11Kernel.L1793

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1648 : rowOpen [57584] 3 39 10 24 [10] = true := by
  decide +kernel

theorem step_1648_0 : step 0 [57584] 3 39 10 24 5 [10] = some (4, 39, 10, 24, 5, [10]) := by
  decide +kernel

theorem step_1648_1 : step 1 [57584] 3 39 10 24 5 [10] = some (4, 255, 9, 23, 5, [8]) := by
  decide +kernel

theorem step_1648_2 : step 2 [57584] 3 39 10 24 5 [10] = some (4, 471, 8, 20, 5, [6]) := by
  decide +kernel

theorem step_1648_3 : step 3 [57584] 3 39 10 24 5 [10] = some (4, 687, 7, 15, 5, [4]) := by
  decide +kernel

theorem step_1648_4 : step 4 [57584] 3 39 10 24 5 [10] = some (4, 903, 6, 8, 5, [2]) := by
  decide +kernel

theorem step_1648_5 : step 5 [57584] 3 39 10 24 5 [10] = none := by
  decide +kernel

theorem shape_1648 : search 188 [57584] 3 39 10 24 5 9 [10] =
    (((((search 187 [57584] 4 39 10 24 5 9 [10] ++ search 187 [57584] 4 255 9 23 5 9 [8]) ++ search 187 [57584] 4 471 8 20 5 9 [6]) ++ search 187 [57584] 4 687 7 15 5 9 [4]) ++ search 187 [57584] 4 903 6 8 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1648]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1648_0, step_1648_1, step_1648_2, step_1648_3, step_1648_4, step_1648_5]

theorem empty_1648 : search 188 [57584] 3 39 10 24 5 9 [10] = [] := by
  rw [shape_1648]
  rw [empty_1649, empty_1671, empty_1746, empty_1756, leaf_1793]
  rfl
