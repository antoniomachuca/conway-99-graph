import Conway.Z11Kernel
import Conway.Z11Kernel.L7096
import Conway.Z11Kernel.L7097
import Conway.Z11Kernel.E7098

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7095 : rowOpen [2015584, 4075274] 7 67610 4 8 [4, 8] = true := by
  decide +kernel

theorem step_7095_0 : step 0 [2015584, 4075274] 7 67610 4 8 5 [4, 8] = some (8, 67610, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_7095_1 : step 1 [2015584, 4075274] 7 67610 4 8 5 [4, 8] = some (8, 347546, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_7095_2 : step 2 [2015584, 4075274] 7 67610 4 8 5 [4, 8] = some (8, 627482, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_7095_3 : step 3 [2015584, 4075274] 7 67610 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_7095_4 : step 4 [2015584, 4075274] 7 67610 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_7095_5 : step 5 [2015584, 4075274] 7 67610 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_7095 : search 176 [2015584, 4075274] 7 67610 4 8 5 9 [4, 8] =
    (((((search 175 [2015584, 4075274] 8 67610 4 8 5 9 [4, 8] ++ search 175 [2015584, 4075274] 8 347546 3 7 5 9 [3, 6]) ++ search 175 [2015584, 4075274] 8 627482 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7095]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7095_0, step_7095_1, step_7095_2, step_7095_3, step_7095_4, step_7095_5]

theorem empty_7095 : search 176 [2015584, 4075274] 7 67610 4 8 5 9 [4, 8] = [] := by
  rw [shape_7095]
  rw [leaf_7096, leaf_7097, empty_7098]
  rfl
