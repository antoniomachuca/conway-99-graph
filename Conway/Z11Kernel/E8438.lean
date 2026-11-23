import Conway.Z11Kernel
import Conway.Z11Kernel.L8439
import Conway.Z11Kernel.L8440
import Conway.Z11Kernel.L8441
import Conway.Z11Kernel.L8442
import Conway.Z11Kernel.E8443

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8438 : rowOpen [2015584, 3472634] 7 110378 6 20 [6, 4] = true := by
  decide +kernel

theorem step_8438_0 : step 0 [2015584, 3472634] 7 110378 6 20 5 [6, 4] = some (8, 110378, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_8438_1 : step 1 [2015584, 3472634] 7 110378 6 20 5 [6, 4] = some (8, 390314, 5, 19, 5, [5, 4]) := by
  decide +kernel

theorem step_8438_2 : step 2 [2015584, 3472634] 7 110378 6 20 5 [6, 4] = some (8, 670250, 4, 16, 5, [4, 4]) := by
  decide +kernel

theorem step_8438_3 : step 3 [2015584, 3472634] 7 110378 6 20 5 [6, 4] = some (8, 950186, 3, 11, 5, [3, 4]) := by
  decide +kernel

theorem step_8438_4 : step 4 [2015584, 3472634] 7 110378 6 20 5 [6, 4] = some (8, 1230122, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_8438_5 : step 5 [2015584, 3472634] 7 110378 6 20 5 [6, 4] = none := by
  decide +kernel

theorem shape_8438 : search 176 [2015584, 3472634] 7 110378 6 20 5 9 [6, 4] =
    (((((search 175 [2015584, 3472634] 8 110378 6 20 5 9 [6, 4] ++ search 175 [2015584, 3472634] 8 390314 5 19 5 9 [5, 4]) ++ search 175 [2015584, 3472634] 8 670250 4 16 5 9 [4, 4]) ++ search 175 [2015584, 3472634] 8 950186 3 11 5 9 [3, 4]) ++ search 175 [2015584, 3472634] 8 1230122 2 4 5 9 [2, 4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8438]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8438_0, step_8438_1, step_8438_2, step_8438_3, step_8438_4, step_8438_5]

theorem empty_8438 : search 176 [2015584, 3472634] 7 110378 6 20 5 9 [6, 4] = [] := by
  rw [shape_8438]
  rw [leaf_8439, leaf_8440, leaf_8441, leaf_8442, empty_8443]
  rfl
