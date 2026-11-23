import Conway.Z11Kernel
import Conway.Z11Kernel.L7659
import Conway.Z11Kernel.L7660
import Conway.Z11Kernel.E7661

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7658 : rowOpen [2015584, 4062314] 7 80570 4 8 [4, 8] = true := by
  decide +kernel

theorem step_7658_0 : step 0 [2015584, 4062314] 7 80570 4 8 5 [4, 8] = some (8, 80570, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_7658_1 : step 1 [2015584, 4062314] 7 80570 4 8 5 [4, 8] = some (8, 360506, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_7658_2 : step 2 [2015584, 4062314] 7 80570 4 8 5 [4, 8] = some (8, 640442, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_7658_3 : step 3 [2015584, 4062314] 7 80570 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_7658_4 : step 4 [2015584, 4062314] 7 80570 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_7658_5 : step 5 [2015584, 4062314] 7 80570 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_7658 : search 176 [2015584, 4062314] 7 80570 4 8 5 9 [4, 8] =
    (((((search 175 [2015584, 4062314] 8 80570 4 8 5 9 [4, 8] ++ search 175 [2015584, 4062314] 8 360506 3 7 5 9 [3, 6]) ++ search 175 [2015584, 4062314] 8 640442 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7658]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7658_0, step_7658_1, step_7658_2, step_7658_3, step_7658_4, step_7658_5]

theorem empty_7658 : search 176 [2015584, 4062314] 7 80570 4 8 5 9 [4, 8] = [] := by
  rw [shape_7658]
  rw [leaf_7659, leaf_7660, empty_7661]
  rfl
