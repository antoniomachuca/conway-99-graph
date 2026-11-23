import Conway.Z11Kernel
import Conway.Z11Kernel.L1674
import Conway.Z11Kernel.L1675
import Conway.Z11Kernel.E1676
import Conway.Z11Kernel.L1689
import Conway.Z11Kernel.L1690

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1673 : rowOpen [57584] 5 1551 8 22 [6] = true := by
  decide +kernel

theorem step_1673_0 : step 0 [57584] 5 1551 8 22 5 [6] = some (6, 1551, 8, 22, 5, [6]) := by
  decide +kernel

theorem step_1673_1 : step 1 [57584] 5 1551 8 22 5 [6] = some (6, 9327, 7, 21, 5, [5]) := by
  decide +kernel

theorem step_1673_2 : step 2 [57584] 5 1551 8 22 5 [6] = some (6, 17103, 6, 18, 5, [4]) := by
  decide +kernel

theorem step_1673_3 : step 3 [57584] 5 1551 8 22 5 [6] = some (6, 24879, 5, 13, 5, [3]) := by
  decide +kernel

theorem step_1673_4 : step 4 [57584] 5 1551 8 22 5 [6] = some (6, 32655, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1673_5 : step 5 [57584] 5 1551 8 22 5 [6] = none := by
  decide +kernel

theorem shape_1673 : search 186 [57584] 5 1551 8 22 5 9 [6] =
    (((((search 185 [57584] 6 1551 8 22 5 9 [6] ++ search 185 [57584] 6 9327 7 21 5 9 [5]) ++ search 185 [57584] 6 17103 6 18 5 9 [4]) ++ search 185 [57584] 6 24879 5 13 5 9 [3]) ++ search 185 [57584] 6 32655 4 6 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1673]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1673_0, step_1673_1, step_1673_2, step_1673_3, step_1673_4, step_1673_5]

theorem empty_1673 : search 186 [57584] 5 1551 8 22 5 9 [6] = [] := by
  rw [shape_1673]
  rw [leaf_1674, leaf_1675, empty_1676, leaf_1689, leaf_1690]
  rfl
