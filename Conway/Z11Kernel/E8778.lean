import Conway.Z11Kernel
import Conway.Z11Kernel.L8779
import Conway.Z11Kernel.L8780
import Conway.Z11Kernel.L8781
import Conway.Z11Kernel.L8782
import Conway.Z11Kernel.L8783
import Conway.Z11Kernel.L8784

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8778 : rowOpen [2015584] 3 38 11 29 [10] = true := by
  decide +kernel

theorem step_8778_0 : step 0 [2015584] 3 38 11 29 5 [10] = some (4, 38, 11, 29, 5, [10]) := by
  decide +kernel

theorem step_8778_1 : step 1 [2015584] 3 38 11 29 5 [10] = some (4, 254, 10, 28, 5, [9]) := by
  decide +kernel

theorem step_8778_2 : step 2 [2015584] 3 38 11 29 5 [10] = some (4, 470, 9, 25, 5, [8]) := by
  decide +kernel

theorem step_8778_3 : step 3 [2015584] 3 38 11 29 5 [10] = some (4, 686, 8, 20, 5, [7]) := by
  decide +kernel

theorem step_8778_4 : step 4 [2015584] 3 38 11 29 5 [10] = some (4, 902, 7, 13, 5, [6]) := by
  decide +kernel

theorem step_8778_5 : step 5 [2015584] 3 38 11 29 5 [10] = some (4, 1118, 6, 4, 5, [5]) := by
  decide +kernel

theorem shape_8778 : search 188 [2015584] 3 38 11 29 5 9 [10] =
    (((((search 187 [2015584] 4 38 11 29 5 9 [10] ++ search 187 [2015584] 4 254 10 28 5 9 [9]) ++ search 187 [2015584] 4 470 9 25 5 9 [8]) ++ search 187 [2015584] 4 686 8 20 5 9 [7]) ++ search 187 [2015584] 4 902 7 13 5 9 [6]) ++ search 187 [2015584] 4 1118 6 4 5 9 [5]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8778]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8778_0, step_8778_1, step_8778_2, step_8778_3, step_8778_4, step_8778_5]

theorem empty_8778 : search 188 [2015584] 3 38 11 29 5 9 [10] = [] := by
  rw [shape_8778]
  rw [leaf_8779, leaf_8780, leaf_8781, leaf_8782, leaf_8783, leaf_8784]
  rfl
