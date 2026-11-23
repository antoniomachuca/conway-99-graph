import Conway.Z11Kernel
import Conway.Z11Kernel.L1656
import Conway.Z11Kernel.L1657
import Conway.Z11Kernel.L1658
import Conway.Z11Kernel.E1659

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1655 : rowOpen [57584] 6 11703 6 14 [3] = true := by
  decide +kernel

theorem step_1655_0 : step 0 [57584] 6 11703 6 14 5 [3] = some (7, 11703, 6, 14, 5, [3]) := by
  decide +kernel

theorem step_1655_1 : step 1 [57584] 6 11703 6 14 5 [3] = some (7, 58359, 5, 13, 5, [2]) := by
  decide +kernel

theorem step_1655_2 : step 2 [57584] 6 11703 6 14 5 [3] = some (7, 105015, 4, 10, 5, [1]) := by
  decide +kernel

theorem step_1655_3 : step 3 [57584] 6 11703 6 14 5 [3] = some (7, 151671, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_1655_4 : step 4 [57584] 6 11703 6 14 5 [3] = none := by
  decide +kernel

theorem step_1655_5 : step 5 [57584] 6 11703 6 14 5 [3] = none := by
  decide +kernel

theorem shape_1655 : search 185 [57584] 6 11703 6 14 5 9 [3] =
    (((((search 184 [57584] 7 11703 6 14 5 9 [3] ++ search 184 [57584] 7 58359 5 13 5 9 [2]) ++ search 184 [57584] 7 105015 4 10 5 9 [1]) ++ search 184 [57584] 7 151671 3 5 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1655]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1655_0, step_1655_1, step_1655_2, step_1655_3, step_1655_4, step_1655_5]

theorem empty_1655 : search 185 [57584] 6 11703 6 14 5 9 [3] = [] := by
  rw [shape_1655]
  rw [leaf_1656, leaf_1657, leaf_1658, empty_1659]
  rfl
