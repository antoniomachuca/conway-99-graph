import Conway.Z11Kernel
import Conway.Z11Kernel.L1296
import Conway.Z11Kernel.L1297
import Conway.Z11Kernel.E1298

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1295 : rowOpen [345264] 7 94876 3 5 [2] = true := by
  decide +kernel

theorem step_1295_0 : step 0 [345264] 7 94876 3 5 5 [2] = some (8, 94876, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_1295_1 : step 1 [345264] 7 94876 3 5 5 [2] = some (8, 374812, 2, 4, 5, [1]) := by
  decide +kernel

theorem step_1295_2 : step 2 [345264] 7 94876 3 5 5 [2] = some (8, 654748, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1295_3 : step 3 [345264] 7 94876 3 5 5 [2] = none := by
  decide +kernel

theorem step_1295_4 : step 4 [345264] 7 94876 3 5 5 [2] = none := by
  decide +kernel

theorem step_1295_5 : step 5 [345264] 7 94876 3 5 5 [2] = none := by
  decide +kernel

theorem shape_1295 : search 184 [345264] 7 94876 3 5 5 9 [2] =
    (((((search 183 [345264] 8 94876 3 5 5 9 [2] ++ search 183 [345264] 8 374812 2 4 5 9 [1]) ++ search 183 [345264] 8 654748 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1295]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1295_0, step_1295_1, step_1295_2, step_1295_3, step_1295_4, step_1295_5]

theorem empty_1295 : search 184 [345264] 7 94876 3 5 5 9 [2] = [] := by
  rw [shape_1295]
  rw [leaf_1296, leaf_1297, empty_1298]
  rfl
