import Conway.Z11Kernel
import Conway.Z11Kernel.L5656
import Conway.Z11Kernel.E5657

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5655 : rowOpen [2015584, 998354] 7 65234 5 17 [5, 3] = true := by
  decide +kernel

theorem step_5655_0 : step 0 [2015584, 998354] 7 65234 5 17 5 [5, 3] = some (8, 65234, 5, 17, 5, [5, 3]) := by
  decide +kernel

theorem step_5655_1 : step 1 [2015584, 998354] 7 65234 5 17 5 [5, 3] = some (8, 345170, 4, 16, 5, [4, 0]) := by
  decide +kernel

theorem step_5655_2 : step 2 [2015584, 998354] 7 65234 5 17 5 [5, 3] = none := by
  decide +kernel

theorem step_5655_3 : step 3 [2015584, 998354] 7 65234 5 17 5 [5, 3] = none := by
  decide +kernel

theorem step_5655_4 : step 4 [2015584, 998354] 7 65234 5 17 5 [5, 3] = none := by
  decide +kernel

theorem step_5655_5 : step 5 [2015584, 998354] 7 65234 5 17 5 [5, 3] = none := by
  decide +kernel

theorem shape_5655 : search 176 [2015584, 998354] 7 65234 5 17 5 9 [5, 3] =
    (((((search 175 [2015584, 998354] 8 65234 5 17 5 9 [5, 3] ++ search 175 [2015584, 998354] 8 345170 4 16 5 9 [4, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5655]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5655_0, step_5655_1, step_5655_2, step_5655_3, step_5655_4, step_5655_5]

theorem empty_5655 : search 176 [2015584, 998354] 7 65234 5 17 5 9 [5, 3] = [] := by
  rw [shape_5655]
  rw [leaf_5656, empty_5657]
  rfl
