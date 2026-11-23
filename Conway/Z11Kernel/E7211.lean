import Conway.Z11Kernel
import Conway.Z11Kernel.L7212
import Conway.Z11Kernel.E7213

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7211 : rowOpen [2015584, 5935034] 7 167402 2 2 [2, 6] = true := by
  decide +kernel

theorem step_7211_0 : step 0 [2015584, 5935034] 7 167402 2 2 5 [2, 6] = some (8, 167402, 2, 2, 5, [2, 6]) := by
  decide +kernel

theorem step_7211_1 : step 1 [2015584, 5935034] 7 167402 2 2 5 [2, 6] = some (8, 447338, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_7211_2 : step 2 [2015584, 5935034] 7 167402 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_7211_3 : step 3 [2015584, 5935034] 7 167402 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_7211_4 : step 4 [2015584, 5935034] 7 167402 2 2 5 [2, 6] = none := by
  decide +kernel

theorem step_7211_5 : step 5 [2015584, 5935034] 7 167402 2 2 5 [2, 6] = none := by
  decide +kernel

theorem shape_7211 : search 176 [2015584, 5935034] 7 167402 2 2 5 9 [2, 6] =
    (((((search 175 [2015584, 5935034] 8 167402 2 2 5 9 [2, 6] ++ search 175 [2015584, 5935034] 8 447338 1 1 5 9 [1, 3]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7211]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7211_0, step_7211_1, step_7211_2, step_7211_3, step_7211_4, step_7211_5]

theorem empty_7211 : search 176 [2015584, 5935034] 7 167402 2 2 5 9 [2, 6] = [] := by
  rw [shape_7211]
  rw [leaf_7212, empty_7213]
  rfl
