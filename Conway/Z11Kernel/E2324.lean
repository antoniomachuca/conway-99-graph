import Conway.Z11Kernel
import Conway.Z11Kernel.L2325
import Conway.Z11Kernel.L2326
import Conway.Z11Kernel.L2327
import Conway.Z11Kernel.L2328

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2324 : rowOpen [336194, 5374984] 5 3968 6 14 [5, 8] = true := by
  decide +kernel

theorem step_2324_0 : step 0 [336194, 5374984] 5 3968 6 14 5 [5, 8] = some (6, 3968, 6, 14, 5, [5, 8]) := by
  decide +kernel

theorem step_2324_1 : step 1 [336194, 5374984] 5 3968 6 14 5 [5, 8] = some (6, 11744, 5, 13, 5, [4, 7]) := by
  decide +kernel

theorem step_2324_2 : step 2 [336194, 5374984] 5 3968 6 14 5 [5, 8] = some (6, 19520, 4, 10, 5, [3, 6]) := by
  decide +kernel

theorem step_2324_3 : step 3 [336194, 5374984] 5 3968 6 14 5 [5, 8] = some (6, 27296, 3, 5, 5, [2, 5]) := by
  decide +kernel

theorem step_2324_4 : step 4 [336194, 5374984] 5 3968 6 14 5 [5, 8] = none := by
  decide +kernel

theorem step_2324_5 : step 5 [336194, 5374984] 5 3968 6 14 5 [5, 8] = none := by
  decide +kernel

theorem shape_2324 : search 178 [336194, 5374984] 5 3968 6 14 5 9 [5, 8] =
    (((((search 177 [336194, 5374984] 6 3968 6 14 5 9 [5, 8] ++ search 177 [336194, 5374984] 6 11744 5 13 5 9 [4, 7]) ++ search 177 [336194, 5374984] 6 19520 4 10 5 9 [3, 6]) ++ search 177 [336194, 5374984] 6 27296 3 5 5 9 [2, 5]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2324]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2324_0, step_2324_1, step_2324_2, step_2324_3, step_2324_4, step_2324_5]

theorem empty_2324 : search 178 [336194, 5374984] 5 3968 6 14 5 9 [5, 8] = [] := by
  rw [shape_2324]
  rw [leaf_2325, leaf_2326, leaf_2327, leaf_2328]
  rfl
