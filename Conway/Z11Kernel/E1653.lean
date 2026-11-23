import Conway.Z11Kernel
import Conway.Z11Kernel.L1654
import Conway.Z11Kernel.E1655
import Conway.Z11Kernel.L1663
import Conway.Z11Kernel.E1664

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1653 : rowOpen [57584] 5 3927 7 15 [4] = true := by
  decide +kernel

theorem step_1653_0 : step 0 [57584] 5 3927 7 15 5 [4] = some (6, 3927, 7, 15, 5, [4]) := by
  decide +kernel

theorem step_1653_1 : step 1 [57584] 5 3927 7 15 5 [4] = some (6, 11703, 6, 14, 5, [3]) := by
  decide +kernel

theorem step_1653_2 : step 2 [57584] 5 3927 7 15 5 [4] = some (6, 19479, 5, 11, 5, [2]) := by
  decide +kernel

theorem step_1653_3 : step 3 [57584] 5 3927 7 15 5 [4] = some (6, 27255, 4, 6, 5, [1]) := by
  decide +kernel

theorem step_1653_4 : step 4 [57584] 5 3927 7 15 5 [4] = none := by
  decide +kernel

theorem step_1653_5 : step 5 [57584] 5 3927 7 15 5 [4] = none := by
  decide +kernel

theorem shape_1653 : search 186 [57584] 5 3927 7 15 5 9 [4] =
    (((((search 185 [57584] 6 3927 7 15 5 9 [4] ++ search 185 [57584] 6 11703 6 14 5 9 [3]) ++ search 185 [57584] 6 19479 5 11 5 9 [2]) ++ search 185 [57584] 6 27255 4 6 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1653]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1653_0, step_1653_1, step_1653_2, step_1653_3, step_1653_4, step_1653_5]

theorem empty_1653 : search 186 [57584] 5 3927 7 15 5 9 [4] = [] := by
  rw [shape_1653]
  rw [leaf_1654, empty_1655, leaf_1663, empty_1664]
  rfl
