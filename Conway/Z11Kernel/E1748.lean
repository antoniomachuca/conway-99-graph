import Conway.Z11Kernel
import Conway.Z11Kernel.L1749
import Conway.Z11Kernel.L1750
import Conway.Z11Kernel.L1751
import Conway.Z11Kernel.L1752
import Conway.Z11Kernel.L1753

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1748 : rowOpen [57584] 5 1767 7 19 [4] = true := by
  decide +kernel

theorem step_1748_0 : step 0 [57584] 5 1767 7 19 5 [4] = some (6, 1767, 7, 19, 5, [4]) := by
  decide +kernel

theorem step_1748_1 : step 1 [57584] 5 1767 7 19 5 [4] = some (6, 9543, 6, 18, 5, [3]) := by
  decide +kernel

theorem step_1748_2 : step 2 [57584] 5 1767 7 19 5 [4] = some (6, 17319, 5, 15, 5, [2]) := by
  decide +kernel

theorem step_1748_3 : step 3 [57584] 5 1767 7 19 5 [4] = some (6, 25095, 4, 10, 5, [1]) := by
  decide +kernel

theorem step_1748_4 : step 4 [57584] 5 1767 7 19 5 [4] = some (6, 32871, 3, 3, 5, [0]) := by
  decide +kernel

theorem step_1748_5 : step 5 [57584] 5 1767 7 19 5 [4] = none := by
  decide +kernel

theorem shape_1748 : search 186 [57584] 5 1767 7 19 5 9 [4] =
    (((((search 185 [57584] 6 1767 7 19 5 9 [4] ++ search 185 [57584] 6 9543 6 18 5 9 [3]) ++ search 185 [57584] 6 17319 5 15 5 9 [2]) ++ search 185 [57584] 6 25095 4 10 5 9 [1]) ++ search 185 [57584] 6 32871 3 3 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1748]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1748_0, step_1748_1, step_1748_2, step_1748_3, step_1748_4, step_1748_5]

theorem empty_1748 : search 186 [57584] 5 1767 7 19 5 9 [4] = [] := by
  rw [shape_1748]
  rw [leaf_1749, leaf_1750, leaf_1751, leaf_1752, leaf_1753]
  rfl
