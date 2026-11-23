import Conway.Z11Kernel
import Conway.Z11Kernel.L5185
import Conway.Z11Kernel.L5186
import Conway.Z11Kernel.L5187
import Conway.Z11Kernel.L5188
import Conway.Z11Kernel.E5189

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5184 : rowOpen [2015584] 8 617330 4 16 [4] = true := by
  decide +kernel

theorem step_5184_0 : step 0 [2015584] 8 617330 4 16 5 [4] = some (9, 617330, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_5184_1 : step 1 [2015584] 8 617330 4 16 5 [4] = some (9, 2296946, 3, 15, 5, [3]) := by
  decide +kernel

theorem step_5184_2 : step 2 [2015584] 8 617330 4 16 5 [4] = some (9, 3976562, 2, 12, 5, [2]) := by
  decide +kernel

theorem step_5184_3 : step 3 [2015584] 8 617330 4 16 5 [4] = some (9, 5656178, 1, 7, 5, [1]) := by
  decide +kernel

theorem step_5184_4 : step 4 [2015584] 8 617330 4 16 5 [4] = some (9, 7335794, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5184_5 : step 5 [2015584] 8 617330 4 16 5 [4] = none := by
  decide +kernel

theorem shape_5184 : search 183 [2015584] 8 617330 4 16 5 9 [4] =
    (((((search 182 [2015584] 9 617330 4 16 5 9 [4] ++ search 182 [2015584] 9 2296946 3 15 5 9 [3]) ++ search 182 [2015584] 9 3976562 2 12 5 9 [2]) ++ search 182 [2015584] 9 5656178 1 7 5 9 [1]) ++ search 182 [2015584] 9 7335794 0 0 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5184]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5184_0, step_5184_1, step_5184_2, step_5184_3, step_5184_4, step_5184_5]

theorem empty_5184 : search 183 [2015584] 8 617330 4 16 5 9 [4] = [] := by
  rw [shape_5184]
  rw [leaf_5185, leaf_5186, leaf_5187, leaf_5188, empty_5189]
  rfl
