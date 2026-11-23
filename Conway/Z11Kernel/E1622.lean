import Conway.Z11Kernel
import Conway.Z11Kernel.L1623
import Conway.Z11Kernel.L1624
import Conway.Z11Kernel.E1625
import Conway.Z11Kernel.L1633
import Conway.Z11Kernel.L1634

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1622 : rowOpen [57584] 5 3027 7 17 [5] = true := by
  decide +kernel

theorem step_1622_0 : step 0 [57584] 5 3027 7 17 5 [5] = some (6, 3027, 7, 17, 5, [5]) := by
  decide +kernel

theorem step_1622_1 : step 1 [57584] 5 3027 7 17 5 [5] = some (6, 10803, 6, 16, 5, [4]) := by
  decide +kernel

theorem step_1622_2 : step 2 [57584] 5 3027 7 17 5 [5] = some (6, 18579, 5, 13, 5, [3]) := by
  decide +kernel

theorem step_1622_3 : step 3 [57584] 5 3027 7 17 5 [5] = some (6, 26355, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_1622_4 : step 4 [57584] 5 3027 7 17 5 [5] = some (6, 34131, 3, 1, 5, [1]) := by
  decide +kernel

theorem step_1622_5 : step 5 [57584] 5 3027 7 17 5 [5] = none := by
  decide +kernel

theorem shape_1622 : search 186 [57584] 5 3027 7 17 5 9 [5] =
    (((((search 185 [57584] 6 3027 7 17 5 9 [5] ++ search 185 [57584] 6 10803 6 16 5 9 [4]) ++ search 185 [57584] 6 18579 5 13 5 9 [3]) ++ search 185 [57584] 6 26355 4 8 5 9 [2]) ++ search 185 [57584] 6 34131 3 1 5 9 [1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1622]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1622_0, step_1622_1, step_1622_2, step_1622_3, step_1622_4, step_1622_5]

theorem empty_1622 : search 186 [57584] 5 3027 7 17 5 9 [5] = [] := by
  rw [shape_1622]
  rw [leaf_1623, leaf_1624, empty_1625, leaf_1633, leaf_1634]
  rfl
