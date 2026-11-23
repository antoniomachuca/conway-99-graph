import Conway.Z11Kernel
import Conway.Z11Kernel.L5058
import Conway.Z11Kernel.L5059
import Conway.Z11Kernel.E5060

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5057 : rowOpen [2015584, 5974994] 6 34130 4 6 [4, 10] = true := by
  decide +kernel

theorem step_5057_0 : step 0 [2015584, 5974994] 6 34130 4 6 5 [4, 10] = some (7, 34130, 4, 6, 5, [4, 10]) := by
  decide +kernel

theorem step_5057_1 : step 1 [2015584, 5974994] 6 34130 4 6 5 [4, 10] = some (7, 80786, 3, 5, 5, [3, 8]) := by
  decide +kernel

theorem step_5057_2 : step 2 [2015584, 5974994] 6 34130 4 6 5 [4, 10] = some (7, 127442, 2, 2, 5, [2, 6]) := by
  decide +kernel

theorem step_5057_3 : step 3 [2015584, 5974994] 6 34130 4 6 5 [4, 10] = none := by
  decide +kernel

theorem step_5057_4 : step 4 [2015584, 5974994] 6 34130 4 6 5 [4, 10] = none := by
  decide +kernel

theorem step_5057_5 : step 5 [2015584, 5974994] 6 34130 4 6 5 [4, 10] = none := by
  decide +kernel

theorem shape_5057 : search 177 [2015584, 5974994] 6 34130 4 6 5 9 [4, 10] =
    (((((search 176 [2015584, 5974994] 7 34130 4 6 5 9 [4, 10] ++ search 176 [2015584, 5974994] 7 80786 3 5 5 9 [3, 8]) ++ search 176 [2015584, 5974994] 7 127442 2 2 5 9 [2, 6]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5057]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5057_0, step_5057_1, step_5057_2, step_5057_3, step_5057_4, step_5057_5]

theorem empty_5057 : search 177 [2015584, 5974994] 6 34130 4 6 5 9 [4, 10] = [] := by
  rw [shape_5057]
  rw [leaf_5058, leaf_5059, empty_5060]
  rfl
