import Conway.Z11Kernel
import Conway.Z11Kernel.L7188
import Conway.Z11Kernel.L7189
import Conway.Z11Kernel.L7190
import Conway.Z11Kernel.E7191
import Conway.Z11Kernel.L7244

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7187 : rowOpen [2015584] 7 56378 6 18 [6] = true := by
  decide +kernel

theorem step_7187_0 : step 0 [2015584] 7 56378 6 18 5 [6] = some (8, 56378, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_7187_1 : step 1 [2015584] 7 56378 6 18 5 [6] = some (8, 336314, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_7187_2 : step 2 [2015584] 7 56378 6 18 5 [6] = some (8, 616250, 4, 14, 5, [4]) := by
  decide +kernel

theorem step_7187_3 : step 3 [2015584] 7 56378 6 18 5 [6] = some (8, 896186, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_7187_4 : step 4 [2015584] 7 56378 6 18 5 [6] = some (8, 1176122, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_7187_5 : step 5 [2015584] 7 56378 6 18 5 [6] = none := by
  decide +kernel

theorem shape_7187 : search 184 [2015584] 7 56378 6 18 5 9 [6] =
    (((((search 183 [2015584] 8 56378 6 18 5 9 [6] ++ search 183 [2015584] 8 336314 5 17 5 9 [5]) ++ search 183 [2015584] 8 616250 4 14 5 9 [4]) ++ search 183 [2015584] 8 896186 3 9 5 9 [3]) ++ search 183 [2015584] 8 1176122 2 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7187]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7187_0, step_7187_1, step_7187_2, step_7187_3, step_7187_4, step_7187_5]

theorem empty_7187 : search 184 [2015584] 7 56378 6 18 5 9 [6] = [] := by
  rw [shape_7187]
  rw [leaf_7188, leaf_7189, leaf_7190, empty_7191, leaf_7244]
  rfl
