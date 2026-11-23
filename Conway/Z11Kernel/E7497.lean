import Conway.Z11Kernel
import Conway.Z11Kernel.L7498
import Conway.Z11Kernel.L7499
import Conway.Z11Kernel.L7500
import Conway.Z11Kernel.E7501

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7497 : rowOpen [2015584, 2124794] 8 898346 3 9 [3, 3] = true := by
  decide +kernel

theorem step_7497_0 : step 0 [2015584, 2124794] 8 898346 3 9 5 [3, 3] = some (9, 898346, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_7497_1 : step 1 [2015584, 2124794] 8 898346 3 9 5 [3, 3] = some (9, 2577962, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_7497_2 : step 2 [2015584, 2124794] 8 898346 3 9 5 [3, 3] = some (9, 4257578, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_7497_3 : step 3 [2015584, 2124794] 8 898346 3 9 5 [3, 3] = some (9, 5937194, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_7497_4 : step 4 [2015584, 2124794] 8 898346 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_7497_5 : step 5 [2015584, 2124794] 8 898346 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_7497 : search 175 [2015584, 2124794] 8 898346 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2124794] 9 898346 3 9 5 9 [3, 3] ++ search 174 [2015584, 2124794] 9 2577962 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2124794] 9 4257578 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2124794] 9 5937194 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7497]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7497_0, step_7497_1, step_7497_2, step_7497_3, step_7497_4, step_7497_5]

theorem empty_7497 : search 175 [2015584, 2124794] 8 898346 3 9 5 9 [3, 3] = [] := by
  rw [shape_7497]
  rw [leaf_7498, leaf_7499, leaf_7500, empty_7501]
  rfl
