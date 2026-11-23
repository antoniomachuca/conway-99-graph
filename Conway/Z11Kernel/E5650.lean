import Conway.Z11Kernel
import Conway.Z11Kernel.L5651
import Conway.Z11Kernel.L5652
import Conway.Z11Kernel.E5653
import Conway.Z11Kernel.L5668
import Conway.Z11Kernel.L5669

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5650 : rowOpen [2015584, 998354] 5 3026 8 22 [8, 10] = true := by
  decide +kernel

theorem step_5650_0 : step 0 [2015584, 998354] 5 3026 8 22 5 [8, 10] = some (6, 3026, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_5650_1 : step 1 [2015584, 998354] 5 3026 8 22 5 [8, 10] = some (6, 10802, 7, 21, 5, [7, 8]) := by
  decide +kernel

theorem step_5650_2 : step 2 [2015584, 998354] 5 3026 8 22 5 [8, 10] = some (6, 18578, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_5650_3 : step 3 [2015584, 998354] 5 3026 8 22 5 [8, 10] = some (6, 26354, 5, 13, 5, [5, 4]) := by
  decide +kernel

theorem step_5650_4 : step 4 [2015584, 998354] 5 3026 8 22 5 [8, 10] = some (6, 34130, 4, 6, 5, [4, 2]) := by
  decide +kernel

theorem step_5650_5 : step 5 [2015584, 998354] 5 3026 8 22 5 [8, 10] = none := by
  decide +kernel

theorem shape_5650 : search 178 [2015584, 998354] 5 3026 8 22 5 9 [8, 10] =
    (((((search 177 [2015584, 998354] 6 3026 8 22 5 9 [8, 10] ++ search 177 [2015584, 998354] 6 10802 7 21 5 9 [7, 8]) ++ search 177 [2015584, 998354] 6 18578 6 18 5 9 [6, 6]) ++ search 177 [2015584, 998354] 6 26354 5 13 5 9 [5, 4]) ++ search 177 [2015584, 998354] 6 34130 4 6 5 9 [4, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5650]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5650_0, step_5650_1, step_5650_2, step_5650_3, step_5650_4, step_5650_5]

theorem empty_5650 : search 178 [2015584, 998354] 5 3026 8 22 5 9 [8, 10] = [] := by
  rw [shape_5650]
  rw [leaf_5651, leaf_5652, empty_5653, leaf_5668, leaf_5669]
  rfl
