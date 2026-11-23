import Conway.Z11Kernel
import Conway.Z11Kernel.E1763
import Conway.Z11Kernel.L1778
import Conway.Z11Kernel.E1779

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1762 : rowOpen [57584] 5 1983 6 14 [2] = true := by
  decide +kernel

theorem step_1762_0 : step 0 [57584] 5 1983 6 14 5 [2] = some (6, 1983, 6, 14, 5, [2]) := by
  decide +kernel

theorem step_1762_1 : step 1 [57584] 5 1983 6 14 5 [2] = some (6, 9759, 5, 13, 5, [1]) := by
  decide +kernel

theorem step_1762_2 : step 2 [57584] 5 1983 6 14 5 [2] = some (6, 17535, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_1762_3 : step 3 [57584] 5 1983 6 14 5 [2] = none := by
  decide +kernel

theorem step_1762_4 : step 4 [57584] 5 1983 6 14 5 [2] = none := by
  decide +kernel

theorem step_1762_5 : step 5 [57584] 5 1983 6 14 5 [2] = none := by
  decide +kernel

theorem shape_1762 : search 186 [57584] 5 1983 6 14 5 9 [2] =
    (((((search 185 [57584] 6 1983 6 14 5 9 [2] ++ search 185 [57584] 6 9759 5 13 5 9 [1]) ++ search 185 [57584] 6 17535 4 10 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1762]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1762_0, step_1762_1, step_1762_2, step_1762_3, step_1762_4, step_1762_5]

theorem empty_1762 : search 186 [57584] 5 1983 6 14 5 9 [2] = [] := by
  rw [shape_1762]
  rw [empty_1763, leaf_1778, empty_1779]
  rfl
