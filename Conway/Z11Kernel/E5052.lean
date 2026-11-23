import Conway.Z11Kernel
import Conway.Z11Kernel.L5053
import Conway.Z11Kernel.L5054
import Conway.Z11Kernel.L5055
import Conway.Z11Kernel.L5056
import Conway.Z11Kernel.E5057

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5052 : rowOpen [2015584, 5974994] 5 3026 8 22 [8, 10] = true := by
  decide +kernel

theorem step_5052_0 : step 0 [2015584, 5974994] 5 3026 8 22 5 [8, 10] = some (6, 3026, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_5052_1 : step 1 [2015584, 5974994] 5 3026 8 22 5 [8, 10] = some (6, 10802, 7, 21, 5, [7, 10]) := by
  decide +kernel

theorem step_5052_2 : step 2 [2015584, 5974994] 5 3026 8 22 5 [8, 10] = some (6, 18578, 6, 18, 5, [6, 10]) := by
  decide +kernel

theorem step_5052_3 : step 3 [2015584, 5974994] 5 3026 8 22 5 [8, 10] = some (6, 26354, 5, 13, 5, [5, 10]) := by
  decide +kernel

theorem step_5052_4 : step 4 [2015584, 5974994] 5 3026 8 22 5 [8, 10] = some (6, 34130, 4, 6, 5, [4, 10]) := by
  decide +kernel

theorem step_5052_5 : step 5 [2015584, 5974994] 5 3026 8 22 5 [8, 10] = none := by
  decide +kernel

theorem shape_5052 : search 178 [2015584, 5974994] 5 3026 8 22 5 9 [8, 10] =
    (((((search 177 [2015584, 5974994] 6 3026 8 22 5 9 [8, 10] ++ search 177 [2015584, 5974994] 6 10802 7 21 5 9 [7, 10]) ++ search 177 [2015584, 5974994] 6 18578 6 18 5 9 [6, 10]) ++ search 177 [2015584, 5974994] 6 26354 5 13 5 9 [5, 10]) ++ search 177 [2015584, 5974994] 6 34130 4 6 5 9 [4, 10]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5052]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5052_0, step_5052_1, step_5052_2, step_5052_3, step_5052_4, step_5052_5]

theorem empty_5052 : search 178 [2015584, 5974994] 5 3026 8 22 5 9 [8, 10] = [] := by
  rw [shape_5052]
  rw [leaf_5053, leaf_5054, leaf_5055, leaf_5056, empty_5057]
  rfl
