import Conway.Z11Kernel
import Conway.Z11Kernel.E3081

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3080 : rowOpen [2015584, 7382234] 8 679754 0 0 [0, 0] = true := by
  decide +kernel

theorem step_3080_0 : step 0 [2015584, 7382234] 8 679754 0 0 5 [0, 0] = some (9, 679754, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3080_1 : step 1 [2015584, 7382234] 8 679754 0 0 5 [0, 0] = none := by
  decide +kernel

theorem step_3080_2 : step 2 [2015584, 7382234] 8 679754 0 0 5 [0, 0] = none := by
  decide +kernel

theorem step_3080_3 : step 3 [2015584, 7382234] 8 679754 0 0 5 [0, 0] = none := by
  decide +kernel

theorem step_3080_4 : step 4 [2015584, 7382234] 8 679754 0 0 5 [0, 0] = none := by
  decide +kernel

theorem step_3080_5 : step 5 [2015584, 7382234] 8 679754 0 0 5 [0, 0] = none := by
  decide +kernel

theorem shape_3080 : search 175 [2015584, 7382234] 8 679754 0 0 5 9 [0, 0] =
    (((((search 174 [2015584, 7382234] 9 679754 0 0 5 9 [0, 0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3080]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3080_0, step_3080_1, step_3080_2, step_3080_3, step_3080_4, step_3080_5]

theorem empty_3080 : search 175 [2015584, 7382234] 8 679754 0 0 5 9 [0, 0] = [] := by
  rw [shape_3080]
  rw [empty_3081]
  rfl
