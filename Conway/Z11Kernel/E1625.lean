import Conway.Z11Kernel
import Conway.Z11Kernel.L1626
import Conway.Z11Kernel.L1627
import Conway.Z11Kernel.L1628
import Conway.Z11Kernel.E1629

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1625 : rowOpen [57584] 6 18579 5 13 [3] = true := by
  decide +kernel

theorem step_1625_0 : step 0 [57584] 6 18579 5 13 5 [3] = some (7, 18579, 5, 13, 5, [3]) := by
  decide +kernel

theorem step_1625_1 : step 1 [57584] 6 18579 5 13 5 [3] = some (7, 65235, 4, 12, 5, [2]) := by
  decide +kernel

theorem step_1625_2 : step 2 [57584] 6 18579 5 13 5 [3] = some (7, 111891, 3, 9, 5, [1]) := by
  decide +kernel

theorem step_1625_3 : step 3 [57584] 6 18579 5 13 5 [3] = some (7, 158547, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1625_4 : step 4 [57584] 6 18579 5 13 5 [3] = none := by
  decide +kernel

theorem step_1625_5 : step 5 [57584] 6 18579 5 13 5 [3] = none := by
  decide +kernel

theorem shape_1625 : search 185 [57584] 6 18579 5 13 5 9 [3] =
    (((((search 184 [57584] 7 18579 5 13 5 9 [3] ++ search 184 [57584] 7 65235 4 12 5 9 [2]) ++ search 184 [57584] 7 111891 3 9 5 9 [1]) ++ search 184 [57584] 7 158547 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1625]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1625_0, step_1625_1, step_1625_2, step_1625_3, step_1625_4, step_1625_5]

theorem empty_1625 : search 185 [57584] 6 18579 5 13 5 9 [3] = [] := by
  rw [shape_1625]
  rw [leaf_1626, leaf_1627, leaf_1628, empty_1629]
  rfl
