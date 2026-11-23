import Conway.Z11Kernel
import Conway.Z11Kernel.L1692
import Conway.Z11Kernel.E1693
import Conway.Z11Kernel.L1702
import Conway.Z11Kernel.L1703
import Conway.Z11Kernel.L1704

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1691 : rowOpen [57584] 5 2847 7 19 [4] = true := by
  decide +kernel

theorem step_1691_0 : step 0 [57584] 5 2847 7 19 5 [4] = some (6, 2847, 7, 19, 5, [4]) := by
  decide +kernel

theorem step_1691_1 : step 1 [57584] 5 2847 7 19 5 [4] = some (6, 10623, 6, 18, 5, [3]) := by
  decide +kernel

theorem step_1691_2 : step 2 [57584] 5 2847 7 19 5 [4] = some (6, 18399, 5, 15, 5, [2]) := by
  decide +kernel

theorem step_1691_3 : step 3 [57584] 5 2847 7 19 5 [4] = some (6, 26175, 4, 10, 5, [1]) := by
  decide +kernel

theorem step_1691_4 : step 4 [57584] 5 2847 7 19 5 [4] = some (6, 33951, 3, 3, 5, [0]) := by
  decide +kernel

theorem step_1691_5 : step 5 [57584] 5 2847 7 19 5 [4] = none := by
  decide +kernel

theorem shape_1691 : search 186 [57584] 5 2847 7 19 5 9 [4] =
    (((((search 185 [57584] 6 2847 7 19 5 9 [4] ++ search 185 [57584] 6 10623 6 18 5 9 [3]) ++ search 185 [57584] 6 18399 5 15 5 9 [2]) ++ search 185 [57584] 6 26175 4 10 5 9 [1]) ++ search 185 [57584] 6 33951 3 3 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1691]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1691_0, step_1691_1, step_1691_2, step_1691_3, step_1691_4, step_1691_5]

theorem empty_1691 : search 186 [57584] 5 2847 7 19 5 9 [4] = [] := by
  rw [shape_1691]
  rw [leaf_1692, empty_1693, leaf_1702, leaf_1703, leaf_1704]
  rfl
