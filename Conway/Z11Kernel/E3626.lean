import Conway.Z11Kernel
import Conway.Z11Kernel.L3627
import Conway.Z11Kernel.E3628
import Conway.Z11Kernel.L3799
import Conway.Z11Kernel.E3800
import Conway.Z11Kernel.L3967

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3626 : rowOpen [2015584] 5 4106 8 20 [8] = true := by
  decide +kernel

theorem step_3626_0 : step 0 [2015584] 5 4106 8 20 5 [8] = some (6, 4106, 8, 20, 5, [8]) := by
  decide +kernel

theorem step_3626_1 : step 1 [2015584] 5 4106 8 20 5 [8] = some (6, 11882, 7, 19, 5, [7]) := by
  decide +kernel

theorem step_3626_2 : step 2 [2015584] 5 4106 8 20 5 [8] = some (6, 19658, 6, 16, 5, [6]) := by
  decide +kernel

theorem step_3626_3 : step 3 [2015584] 5 4106 8 20 5 [8] = some (6, 27434, 5, 11, 5, [5]) := by
  decide +kernel

theorem step_3626_4 : step 4 [2015584] 5 4106 8 20 5 [8] = some (6, 35210, 4, 4, 5, [4]) := by
  decide +kernel

theorem step_3626_5 : step 5 [2015584] 5 4106 8 20 5 [8] = none := by
  decide +kernel

theorem shape_3626 : search 186 [2015584] 5 4106 8 20 5 9 [8] =
    (((((search 185 [2015584] 6 4106 8 20 5 9 [8] ++ search 185 [2015584] 6 11882 7 19 5 9 [7]) ++ search 185 [2015584] 6 19658 6 16 5 9 [6]) ++ search 185 [2015584] 6 27434 5 11 5 9 [5]) ++ search 185 [2015584] 6 35210 4 4 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3626]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3626_0, step_3626_1, step_3626_2, step_3626_3, step_3626_4, step_3626_5]

theorem empty_3626 : search 186 [2015584] 5 4106 8 20 5 9 [8] = [] := by
  rw [shape_3626]
  rw [leaf_3627, empty_3628, leaf_3799, empty_3800, leaf_3967]
  rfl
