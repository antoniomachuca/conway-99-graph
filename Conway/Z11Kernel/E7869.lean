import Conway.Z11Kernel
import Conway.Z11Kernel.L7870
import Conway.Z11Kernel.E7871

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7869 : rowOpen [2015584, 951914] 7 111674 5 17 [5, 3] = true := by
  decide +kernel

theorem step_7869_0 : step 0 [2015584, 951914] 7 111674 5 17 5 [5, 3] = some (8, 111674, 5, 17, 5, [5, 3]) := by
  decide +kernel

theorem step_7869_1 : step 1 [2015584, 951914] 7 111674 5 17 5 [5, 3] = some (8, 391610, 4, 16, 5, [4, 0]) := by
  decide +kernel

theorem step_7869_2 : step 2 [2015584, 951914] 7 111674 5 17 5 [5, 3] = none := by
  decide +kernel

theorem step_7869_3 : step 3 [2015584, 951914] 7 111674 5 17 5 [5, 3] = none := by
  decide +kernel

theorem step_7869_4 : step 4 [2015584, 951914] 7 111674 5 17 5 [5, 3] = none := by
  decide +kernel

theorem step_7869_5 : step 5 [2015584, 951914] 7 111674 5 17 5 [5, 3] = none := by
  decide +kernel

theorem shape_7869 : search 176 [2015584, 951914] 7 111674 5 17 5 9 [5, 3] =
    (((((search 175 [2015584, 951914] 8 111674 5 17 5 9 [5, 3] ++ search 175 [2015584, 951914] 8 391610 4 16 5 9 [4, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7869]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7869_0, step_7869_1, step_7869_2, step_7869_3, step_7869_4, step_7869_5]

theorem empty_7869 : search 176 [2015584, 951914] 7 111674 5 17 5 9 [5, 3] = [] := by
  rw [shape_7869]
  rw [leaf_7870, empty_7871]
  rfl
