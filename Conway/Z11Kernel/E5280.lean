import Conway.Z11Kernel
import Conway.Z11Kernel.L5281
import Conway.Z11Kernel.L5282
import Conway.Z11Kernel.L5283
import Conway.Z11Kernel.L5284
import Conway.Z11Kernel.E5285

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5280 : rowOpen [2015584] 8 384050 4 16 [4] = true := by
  decide +kernel

theorem step_5280_0 : step 0 [2015584] 8 384050 4 16 5 [4] = some (9, 384050, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_5280_1 : step 1 [2015584] 8 384050 4 16 5 [4] = some (9, 2063666, 3, 15, 5, [3]) := by
  decide +kernel

theorem step_5280_2 : step 2 [2015584] 8 384050 4 16 5 [4] = some (9, 3743282, 2, 12, 5, [2]) := by
  decide +kernel

theorem step_5280_3 : step 3 [2015584] 8 384050 4 16 5 [4] = some (9, 5422898, 1, 7, 5, [1]) := by
  decide +kernel

theorem step_5280_4 : step 4 [2015584] 8 384050 4 16 5 [4] = some (9, 7102514, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5280_5 : step 5 [2015584] 8 384050 4 16 5 [4] = none := by
  decide +kernel

theorem shape_5280 : search 183 [2015584] 8 384050 4 16 5 9 [4] =
    (((((search 182 [2015584] 9 384050 4 16 5 9 [4] ++ search 182 [2015584] 9 2063666 3 15 5 9 [3]) ++ search 182 [2015584] 9 3743282 2 12 5 9 [2]) ++ search 182 [2015584] 9 5422898 1 7 5 9 [1]) ++ search 182 [2015584] 9 7102514 0 0 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5280]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5280_0, step_5280_1, step_5280_2, step_5280_3, step_5280_4, step_5280_5]

theorem empty_5280 : search 183 [2015584] 8 384050 4 16 5 9 [4] = [] := by
  rw [shape_5280]
  rw [leaf_5281, leaf_5282, leaf_5283, leaf_5284, empty_5285]
  rfl
