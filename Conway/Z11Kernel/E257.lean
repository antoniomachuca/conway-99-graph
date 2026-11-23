import Conway.Z11Kernel
import Conway.Z11Kernel.L258
import Conway.Z11Kernel.E259
import Conway.Z11Kernel.L264
import Conway.Z11Kernel.L265
import Conway.Z11Kernel.L266

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_257 : rowOpen [112014] 4 111 8 16 [10] = true := by
  decide +kernel

theorem step_257_0 : step 0 [112014] 4 111 8 16 5 [10] = some (5, 111, 8, 16, 5, [10]) := by
  decide +kernel

theorem step_257_1 : step 1 [112014] 4 111 8 16 5 [10] = some (5, 1407, 7, 15, 5, [8]) := by
  decide +kernel

theorem step_257_2 : step 2 [112014] 4 111 8 16 5 [10] = some (5, 2703, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_257_3 : step 3 [112014] 4 111 8 16 5 [10] = some (5, 3999, 5, 7, 5, [4]) := by
  decide +kernel

theorem step_257_4 : step 4 [112014] 4 111 8 16 5 [10] = some (5, 5295, 4, 0, 5, [2]) := by
  decide +kernel

theorem step_257_5 : step 5 [112014] 4 111 8 16 5 [10] = none := by
  decide +kernel

theorem shape_257 : search 187 [112014] 4 111 8 16 5 9 [10] =
    (((((search 186 [112014] 5 111 8 16 5 9 [10] ++ search 186 [112014] 5 1407 7 15 5 9 [8]) ++ search 186 [112014] 5 2703 6 12 5 9 [6]) ++ search 186 [112014] 5 3999 5 7 5 9 [4]) ++ search 186 [112014] 5 5295 4 0 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_257]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_257_0, step_257_1, step_257_2, step_257_3, step_257_4, step_257_5]

theorem empty_257 : search 187 [112014] 4 111 8 16 5 9 [10] = [] := by
  rw [shape_257]
  rw [leaf_258, empty_259, leaf_264, leaf_265, leaf_266]
  rfl
