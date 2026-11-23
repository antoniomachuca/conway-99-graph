import Conway.Z11Kernel
import Conway.Z11Kernel.E1757
import Conway.Z11Kernel.E1762
import Conway.Z11Kernel.L1792

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1756 : rowOpen [57584] 4 687 7 15 [4] = true := by
  decide +kernel

theorem step_1756_0 : step 0 [57584] 4 687 7 15 5 [4] = some (5, 687, 7, 15, 5, [4]) := by
  decide +kernel

theorem step_1756_1 : step 1 [57584] 4 687 7 15 5 [4] = some (5, 1983, 6, 14, 5, [2]) := by
  decide +kernel

theorem step_1756_2 : step 2 [57584] 4 687 7 15 5 [4] = some (5, 3279, 5, 11, 5, [0]) := by
  decide +kernel

theorem step_1756_3 : step 3 [57584] 4 687 7 15 5 [4] = none := by
  decide +kernel

theorem step_1756_4 : step 4 [57584] 4 687 7 15 5 [4] = none := by
  decide +kernel

theorem step_1756_5 : step 5 [57584] 4 687 7 15 5 [4] = none := by
  decide +kernel

theorem shape_1756 : search 187 [57584] 4 687 7 15 5 9 [4] =
    (((((search 186 [57584] 5 687 7 15 5 9 [4] ++ search 186 [57584] 5 1983 6 14 5 9 [2]) ++ search 186 [57584] 5 3279 5 11 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1756]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1756_0, step_1756_1, step_1756_2, step_1756_3, step_1756_4, step_1756_5]

theorem empty_1756 : search 187 [57584] 4 687 7 15 5 9 [4] = [] := by
  rw [shape_1756]
  rw [empty_1757, empty_1762, leaf_1792]
  rfl
