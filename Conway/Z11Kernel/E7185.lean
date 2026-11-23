import Conway.Z11Kernel
import Conway.Z11Kernel.L7186
import Conway.Z11Kernel.E7187
import Conway.Z11Kernel.L7245
import Conway.Z11Kernel.E7246
import Conway.Z11Kernel.L7358

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7185 : rowOpen [2015584] 6 9722 7 19 [7] = true := by
  decide +kernel

theorem step_7185_0 : step 0 [2015584] 6 9722 7 19 5 [7] = some (7, 9722, 7, 19, 5, [7]) := by
  decide +kernel

theorem step_7185_1 : step 1 [2015584] 6 9722 7 19 5 [7] = some (7, 56378, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_7185_2 : step 2 [2015584] 6 9722 7 19 5 [7] = some (7, 103034, 5, 15, 5, [5]) := by
  decide +kernel

theorem step_7185_3 : step 3 [2015584] 6 9722 7 19 5 [7] = some (7, 149690, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_7185_4 : step 4 [2015584] 6 9722 7 19 5 [7] = some (7, 196346, 3, 3, 5, [3]) := by
  decide +kernel

theorem step_7185_5 : step 5 [2015584] 6 9722 7 19 5 [7] = none := by
  decide +kernel

theorem shape_7185 : search 185 [2015584] 6 9722 7 19 5 9 [7] =
    (((((search 184 [2015584] 7 9722 7 19 5 9 [7] ++ search 184 [2015584] 7 56378 6 18 5 9 [6]) ++ search 184 [2015584] 7 103034 5 15 5 9 [5]) ++ search 184 [2015584] 7 149690 4 10 5 9 [4]) ++ search 184 [2015584] 7 196346 3 3 5 9 [3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7185]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7185_0, step_7185_1, step_7185_2, step_7185_3, step_7185_4, step_7185_5]

theorem empty_7185 : search 185 [2015584] 6 9722 7 19 5 9 [7] = [] := by
  rw [shape_7185]
  rw [leaf_7186, empty_7187, leaf_7245, empty_7246, leaf_7358]
  rfl
