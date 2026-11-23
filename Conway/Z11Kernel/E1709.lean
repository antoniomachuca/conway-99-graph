import Conway.Z11Kernel
import Conway.Z11Kernel.L1710
import Conway.Z11Kernel.E1711
import Conway.Z11Kernel.L1719
import Conway.Z11Kernel.E1720

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1709 : rowOpen [57584] 7 97455 4 10 [0] = true := by
  decide +kernel

theorem step_1709_0 : step 0 [57584] 7 97455 4 10 5 [0] = some (8, 97455, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_1709_1 : step 1 [57584] 7 97455 4 10 5 [0] = some (8, 377391, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1709_2 : step 2 [57584] 7 97455 4 10 5 [0] = some (8, 657327, 2, 6, 5, [0]) := by
  decide +kernel

theorem step_1709_3 : step 3 [57584] 7 97455 4 10 5 [0] = some (8, 937263, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1709_4 : step 4 [57584] 7 97455 4 10 5 [0] = none := by
  decide +kernel

theorem step_1709_5 : step 5 [57584] 7 97455 4 10 5 [0] = none := by
  decide +kernel

theorem shape_1709 : search 184 [57584] 7 97455 4 10 5 9 [0] =
    (((((search 183 [57584] 8 97455 4 10 5 9 [0] ++ search 183 [57584] 8 377391 3 9 5 9 [0]) ++ search 183 [57584] 8 657327 2 6 5 9 [0]) ++ search 183 [57584] 8 937263 1 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1709]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1709_0, step_1709_1, step_1709_2, step_1709_3, step_1709_4, step_1709_5]

theorem empty_1709 : search 184 [57584] 7 97455 4 10 5 9 [0] = [] := by
  rw [shape_1709]
  rw [leaf_1710, empty_1711, leaf_1719, empty_1720]
  rfl
