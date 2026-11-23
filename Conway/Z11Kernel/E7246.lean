import Conway.Z11Kernel
import Conway.Z11Kernel.L7247
import Conway.Z11Kernel.E7248
import Conway.Z11Kernel.L7303
import Conway.Z11Kernel.E7304

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7246 : rowOpen [2015584] 7 149690 4 10 [4] = true := by
  decide +kernel

theorem step_7246_0 : step 0 [2015584] 7 149690 4 10 5 [4] = some (8, 149690, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_7246_1 : step 1 [2015584] 7 149690 4 10 5 [4] = some (8, 429626, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_7246_2 : step 2 [2015584] 7 149690 4 10 5 [4] = some (8, 709562, 2, 6, 5, [2]) := by
  decide +kernel

theorem step_7246_3 : step 3 [2015584] 7 149690 4 10 5 [4] = some (8, 989498, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_7246_4 : step 4 [2015584] 7 149690 4 10 5 [4] = none := by
  decide +kernel

theorem step_7246_5 : step 5 [2015584] 7 149690 4 10 5 [4] = none := by
  decide +kernel

theorem shape_7246 : search 184 [2015584] 7 149690 4 10 5 9 [4] =
    (((((search 183 [2015584] 8 149690 4 10 5 9 [4] ++ search 183 [2015584] 8 429626 3 9 5 9 [3]) ++ search 183 [2015584] 8 709562 2 6 5 9 [2]) ++ search 183 [2015584] 8 989498 1 1 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7246]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7246_0, step_7246_1, step_7246_2, step_7246_3, step_7246_4, step_7246_5]

theorem empty_7246 : search 184 [2015584] 7 149690 4 10 5 9 [4] = [] := by
  rw [shape_7246]
  rw [leaf_7247, empty_7248, leaf_7303, empty_7304]
  rfl
