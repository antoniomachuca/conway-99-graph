import Conway.Z11Kernel
import Conway.Z11Kernel.E5249
import Conway.Z11Kernel.L5263

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5248 : rowOpen [2015584, 4536434] 7 166322 2 4 [2, 4] = true := by
  decide +kernel

theorem step_5248_0 : step 0 [2015584, 4536434] 7 166322 2 4 5 [2, 4] = some (8, 166322, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_5248_1 : step 1 [2015584, 4536434] 7 166322 2 4 5 [2, 4] = some (8, 446258, 1, 3, 5, [1, 0]) := by
  decide +kernel

theorem step_5248_2 : step 2 [2015584, 4536434] 7 166322 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5248_3 : step 3 [2015584, 4536434] 7 166322 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5248_4 : step 4 [2015584, 4536434] 7 166322 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_5248_5 : step 5 [2015584, 4536434] 7 166322 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_5248 : search 176 [2015584, 4536434] 7 166322 2 4 5 9 [2, 4] =
    (((((search 175 [2015584, 4536434] 8 166322 2 4 5 9 [2, 4] ++ search 175 [2015584, 4536434] 8 446258 1 3 5 9 [1, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5248]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5248_0, step_5248_1, step_5248_2, step_5248_3, step_5248_4, step_5248_5]

theorem empty_5248 : search 176 [2015584, 4536434] 7 166322 2 4 5 9 [2, 4] = [] := by
  rw [shape_5248]
  rw [empty_5249, leaf_5263]
  rfl
