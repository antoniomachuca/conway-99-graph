import Conway.Z11Kernel
import Conway.Z11Kernel.L1781
import Conway.Z11Kernel.E1782
import Conway.Z11Kernel.L1790
import Conway.Z11Kernel.L1791

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1780 : rowOpen [57584] 7 17535 4 10 [0] = true := by
  decide +kernel

theorem step_1780_0 : step 0 [57584] 7 17535 4 10 5 [0] = some (8, 17535, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_1780_1 : step 1 [57584] 7 17535 4 10 5 [0] = some (8, 297471, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1780_2 : step 2 [57584] 7 17535 4 10 5 [0] = some (8, 577407, 2, 6, 5, [0]) := by
  decide +kernel

theorem step_1780_3 : step 3 [57584] 7 17535 4 10 5 [0] = some (8, 857343, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1780_4 : step 4 [57584] 7 17535 4 10 5 [0] = none := by
  decide +kernel

theorem step_1780_5 : step 5 [57584] 7 17535 4 10 5 [0] = none := by
  decide +kernel

theorem shape_1780 : search 184 [57584] 7 17535 4 10 5 9 [0] =
    (((((search 183 [57584] 8 17535 4 10 5 9 [0] ++ search 183 [57584] 8 297471 3 9 5 9 [0]) ++ search 183 [57584] 8 577407 2 6 5 9 [0]) ++ search 183 [57584] 8 857343 1 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1780]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1780_0, step_1780_1, step_1780_2, step_1780_3, step_1780_4, step_1780_5]

theorem empty_1780 : search 184 [57584] 7 17535 4 10 5 9 [0] = [] := by
  rw [shape_1780]
  rw [leaf_1781, empty_1782, leaf_1790, leaf_1791]
  rfl
