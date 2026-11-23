import Conway.Z11Kernel
import Conway.Z11Kernel.L7652
import Conway.Z11Kernel.L7653
import Conway.Z11Kernel.L7654
import Conway.Z11Kernel.L7655
import Conway.Z11Kernel.E7656
import Conway.Z11Kernel.L7676

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7651 : rowOpen [2015584, 4062314] 5 2810 9 25 [9, 11] = true := by
  decide +kernel

theorem step_7651_0 : step 0 [2015584, 4062314] 5 2810 9 25 5 [9, 11] = some (6, 2810, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_7651_1 : step 1 [2015584, 4062314] 5 2810 9 25 5 [9, 11] = some (6, 10586, 8, 24, 5, [8, 11]) := by
  decide +kernel

theorem step_7651_2 : step 2 [2015584, 4062314] 5 2810 9 25 5 [9, 11] = some (6, 18362, 7, 21, 5, [7, 11]) := by
  decide +kernel

theorem step_7651_3 : step 3 [2015584, 4062314] 5 2810 9 25 5 [9, 11] = some (6, 26138, 6, 16, 5, [6, 11]) := by
  decide +kernel

theorem step_7651_4 : step 4 [2015584, 4062314] 5 2810 9 25 5 [9, 11] = some (6, 33914, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_7651_5 : step 5 [2015584, 4062314] 5 2810 9 25 5 [9, 11] = some (6, 41690, 4, 0, 5, [4, 11]) := by
  decide +kernel

theorem shape_7651 : search 178 [2015584, 4062314] 5 2810 9 25 5 9 [9, 11] =
    (((((search 177 [2015584, 4062314] 6 2810 9 25 5 9 [9, 11] ++ search 177 [2015584, 4062314] 6 10586 8 24 5 9 [8, 11]) ++ search 177 [2015584, 4062314] 6 18362 7 21 5 9 [7, 11]) ++ search 177 [2015584, 4062314] 6 26138 6 16 5 9 [6, 11]) ++ search 177 [2015584, 4062314] 6 33914 5 9 5 9 [5, 11]) ++ search 177 [2015584, 4062314] 6 41690 4 0 5 9 [4, 11]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7651]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7651_0, step_7651_1, step_7651_2, step_7651_3, step_7651_4, step_7651_5]

theorem empty_7651 : search 178 [2015584, 4062314] 5 2810 9 25 5 9 [9, 11] = [] := by
  rw [shape_7651]
  rw [leaf_7652, leaf_7653, leaf_7654, leaf_7655, empty_7656, leaf_7676]
  rfl
