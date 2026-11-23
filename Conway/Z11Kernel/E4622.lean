import Conway.Z11Kernel
import Conway.Z11Kernel.L4623
import Conway.Z11Kernel.L4624
import Conway.Z11Kernel.L4625
import Conway.Z11Kernel.L4626
import Conway.Z11Kernel.E4627

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4622 : rowOpen [2015584] 8 623810 4 16 [4] = true := by
  decide +kernel

theorem step_4622_0 : step 0 [2015584] 8 623810 4 16 5 [4] = some (9, 623810, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_4622_1 : step 1 [2015584] 8 623810 4 16 5 [4] = some (9, 2303426, 3, 15, 5, [3]) := by
  decide +kernel

theorem step_4622_2 : step 2 [2015584] 8 623810 4 16 5 [4] = some (9, 3983042, 2, 12, 5, [2]) := by
  decide +kernel

theorem step_4622_3 : step 3 [2015584] 8 623810 4 16 5 [4] = some (9, 5662658, 1, 7, 5, [1]) := by
  decide +kernel

theorem step_4622_4 : step 4 [2015584] 8 623810 4 16 5 [4] = some (9, 7342274, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_4622_5 : step 5 [2015584] 8 623810 4 16 5 [4] = none := by
  decide +kernel

theorem shape_4622 : search 183 [2015584] 8 623810 4 16 5 9 [4] =
    (((((search 182 [2015584] 9 623810 4 16 5 9 [4] ++ search 182 [2015584] 9 2303426 3 15 5 9 [3]) ++ search 182 [2015584] 9 3983042 2 12 5 9 [2]) ++ search 182 [2015584] 9 5662658 1 7 5 9 [1]) ++ search 182 [2015584] 9 7342274 0 0 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4622]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4622_0, step_4622_1, step_4622_2, step_4622_3, step_4622_4, step_4622_5]

theorem empty_4622 : search 183 [2015584] 8 623810 4 16 5 9 [4] = [] := by
  rw [shape_4622]
  rw [leaf_4623, leaf_4624, leaf_4625, leaf_4626, empty_4627]
  rfl
