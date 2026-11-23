import Conway.Z11Kernel
import Conway.Z11Kernel.L3655
import Conway.Z11Kernel.E3656

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3654 : rowOpen [2015584, 5937194] 7 165242 2 2 [2, 6] = true := by
  decide +kernel

theorem step_3654_0 : step 0 [2015584, 5937194] 7 165242 2 2 5 [2, 6] = some (8, 165242, 2, 2, 5, [2, 6]) := by
  decide +kernel

theorem step_3654_1 : step 1 [2015584, 5937194] 7 165242 2 2 5 [2, 6] = some (8, 445178, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_3654_2 : step 2 [2015584, 5937194] 7 165242 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_3654_3 : step 3 [2015584, 5937194] 7 165242 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_3654_4 : step 4 [2015584, 5937194] 7 165242 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_3654_5 : step 5 [2015584, 5937194] 7 165242 2 2 5 [2, 6] = none := by
  decide +kernel

theorem shape_3654 : search 176 [2015584, 5937194] 7 165242 2 2 5 9 [2, 6] =
    (((((search 175 [2015584, 5937194] 8 165242 2 2 5 9 [2, 6] ++ search 175 [2015584, 5937194] 8 445178 1 1 5 9 [1, 3]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3654]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3654_0, step_3654_1, step_3654_2, step_3654_3, step_3654_4, step_3654_5]

theorem empty_3654 : search 176 [2015584, 5937194] 7 165242 2 2 5 9 [2, 6] = [] := by
  rw [shape_3654]
  rw [leaf_3655, empty_3656]
  rfl
