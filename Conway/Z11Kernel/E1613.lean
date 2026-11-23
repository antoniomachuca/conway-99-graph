import Conway.Z11Kernel
import Conway.Z11Kernel.L1614
import Conway.Z11Kernel.L1615
import Conway.Z11Kernel.L1616
import Conway.Z11Kernel.L1617

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1613 : rowOpen [57584] 5 4107 7 15 [5] = true := by
  decide +kernel

theorem step_1613_0 : step 0 [57584] 5 4107 7 15 5 [5] = some (6, 4107, 7, 15, 5, [5]) := by
  decide +kernel

theorem step_1613_1 : step 1 [57584] 5 4107 7 15 5 [5] = some (6, 11883, 6, 14, 5, [4]) := by
  decide +kernel

theorem step_1613_2 : step 2 [57584] 5 4107 7 15 5 [5] = some (6, 19659, 5, 11, 5, [3]) := by
  decide +kernel

theorem step_1613_3 : step 3 [57584] 5 4107 7 15 5 [5] = some (6, 27435, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1613_4 : step 4 [57584] 5 4107 7 15 5 [5] = none := by
  decide +kernel

theorem step_1613_5 : step 5 [57584] 5 4107 7 15 5 [5] = none := by
  decide +kernel

theorem shape_1613 : search 186 [57584] 5 4107 7 15 5 9 [5] =
    (((((search 185 [57584] 6 4107 7 15 5 9 [5] ++ search 185 [57584] 6 11883 6 14 5 9 [4]) ++ search 185 [57584] 6 19659 5 11 5 9 [3]) ++ search 185 [57584] 6 27435 4 6 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1613]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1613_0, step_1613_1, step_1613_2, step_1613_3, step_1613_4, step_1613_5]

theorem empty_1613 : search 186 [57584] 5 4107 7 15 5 9 [5] = [] := by
  rw [shape_1613]
  rw [leaf_1614, leaf_1615, leaf_1616, leaf_1617]
  rfl
