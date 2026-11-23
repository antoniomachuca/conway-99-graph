import Conway.Z11Kernel
import Conway.Z11Kernel.L5250
import Conway.Z11Kernel.L5251
import Conway.Z11Kernel.E5252

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5249 : rowOpen [2015584, 4536434] 8 166322 2 4 [2, 4] = true := by
  decide +kernel

theorem step_5249_0 : step 0 [2015584, 4536434] 8 166322 2 4 5 [2, 4] = some (9, 166322, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_5249_1 : step 1 [2015584, 4536434] 8 166322 2 4 5 [2, 4] = some (9, 1845938, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_5249_2 : step 2 [2015584, 4536434] 8 166322 2 4 5 [2, 4] = some (9, 3525554, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5249_3 : step 3 [2015584, 4536434] 8 166322 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5249_4 : step 4 [2015584, 4536434] 8 166322 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5249_5 : step 5 [2015584, 4536434] 8 166322 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_5249 : search 175 [2015584, 4536434] 8 166322 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4536434] 9 166322 2 4 5 9 [2, 4] ++ search 174 [2015584, 4536434] 9 1845938 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4536434] 9 3525554 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5249]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5249_0, step_5249_1, step_5249_2, step_5249_3, step_5249_4, step_5249_5]

theorem empty_5249 : search 175 [2015584, 4536434] 8 166322 2 4 5 9 [2, 4] = [] := by
  rw [shape_5249]
  rw [leaf_5250, leaf_5251, empty_5252]
  rfl
