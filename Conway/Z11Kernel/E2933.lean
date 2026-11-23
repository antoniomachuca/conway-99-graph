import Conway.Z11Kernel
import Conway.Z11Kernel.L2934
import Conway.Z11Kernel.L2935
import Conway.Z11Kernel.L2936
import Conway.Z11Kernel.L2937
import Conway.Z11Kernel.L2938

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2933 : rowOpen [2015584, 5483594] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_2933_0 : step 0 [2015584, 5483594] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_2933_1 : step 1 [2015584, 5483594] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 17]) := by
  decide +kernel

theorem step_2933_2 : step 2 [2015584, 5483594] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 16]) := by
  decide +kernel

theorem step_2933_3 : step 3 [2015584, 5483594] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 15]) := by
  decide +kernel

theorem step_2933_4 : step 4 [2015584, 5483594] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 14]) := by
  decide +kernel

theorem step_2933_5 : step 5 [2015584, 5483594] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_2933 : search 180 [2015584, 5483594] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 5483594] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 5483594] 4 290 9 23 5 9 [7, 17]) ++ search 179 [2015584, 5483594] 4 506 8 20 5 9 [6, 16]) ++ search 179 [2015584, 5483594] 4 722 7 15 5 9 [5, 15]) ++ search 179 [2015584, 5483594] 4 938 6 8 5 9 [4, 14]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2933]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2933_0, step_2933_1, step_2933_2, step_2933_3, step_2933_4, step_2933_5]

theorem empty_2933 : search 180 [2015584, 5483594] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_2933]
  rw [leaf_2934, leaf_2935, leaf_2936, leaf_2937, leaf_2938]
  rfl
