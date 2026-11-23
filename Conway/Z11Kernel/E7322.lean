import Conway.Z11Kernel
import Conway.Z11Kernel.L7323
import Conway.Z11Kernel.L7324
import Conway.Z11Kernel.L7325
import Conway.Z11Kernel.E7326

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7322 : rowOpen [2015584, 2669114] 8 354026 3 9 [3, 3] = true := by
  decide +kernel

theorem step_7322_0 : step 0 [2015584, 2669114] 8 354026 3 9 5 [3, 3] = some (9, 354026, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_7322_1 : step 1 [2015584, 2669114] 8 354026 3 9 5 [3, 3] = some (9, 2033642, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_7322_2 : step 2 [2015584, 2669114] 8 354026 3 9 5 [3, 3] = some (9, 3713258, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_7322_3 : step 3 [2015584, 2669114] 8 354026 3 9 5 [3, 3] = some (9, 5392874, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_7322_4 : step 4 [2015584, 2669114] 8 354026 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_7322_5 : step 5 [2015584, 2669114] 8 354026 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_7322 : search 175 [2015584, 2669114] 8 354026 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2669114] 9 354026 3 9 5 9 [3, 3] ++ search 174 [2015584, 2669114] 9 2033642 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2669114] 9 3713258 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2669114] 9 5392874 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7322]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7322_0, step_7322_1, step_7322_2, step_7322_3, step_7322_4, step_7322_5]

theorem empty_7322 : search 175 [2015584, 2669114] 8 354026 3 9 5 9 [3, 3] = [] := by
  rw [shape_7322]
  rw [leaf_7323, leaf_7324, leaf_7325, empty_7326]
  rfl
