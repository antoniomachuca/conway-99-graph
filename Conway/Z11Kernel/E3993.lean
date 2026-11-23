import Conway.Z11Kernel
import Conway.Z11Kernel.L3994
import Conway.Z11Kernel.L3995
import Conway.Z11Kernel.E3996

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3993 : rowOpen [2015584, 4025594] 7 117290 4 8 [4, 8] = true := by
  decide +kernel

theorem step_3993_0 : step 0 [2015584, 4025594] 7 117290 4 8 5 [4, 8] = some (8, 117290, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_3993_1 : step 1 [2015584, 4025594] 7 117290 4 8 5 [4, 8] = some (8, 397226, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_3993_2 : step 2 [2015584, 4025594] 7 117290 4 8 5 [4, 8] = some (8, 677162, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3993_3 : step 3 [2015584, 4025594] 7 117290 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_3993_4 : step 4 [2015584, 4025594] 7 117290 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_3993_5 : step 5 [2015584, 4025594] 7 117290 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_3993 : search 176 [2015584, 4025594] 7 117290 4 8 5 9 [4, 8] =
    (((((search 175 [2015584, 4025594] 8 117290 4 8 5 9 [4, 8] ++ search 175 [2015584, 4025594] 8 397226 3 7 5 9 [3, 6]) ++ search 175 [2015584, 4025594] 8 677162 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3993]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3993_0, step_3993_1, step_3993_2, step_3993_3, step_3993_4, step_3993_5]

theorem empty_3993 : search 176 [2015584, 4025594] 7 117290 4 8 5 9 [4, 8] = [] := by
  rw [shape_3993]
  rw [leaf_3994, leaf_3995, empty_3996]
  rfl
