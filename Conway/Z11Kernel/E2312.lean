import Conway.Z11Kernel
import Conway.Z11Kernel.L2313
import Conway.Z11Kernel.L2314
import Conway.Z11Kernel.L2315
import Conway.Z11Kernel.L2316
import Conway.Z11Kernel.L2317

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2312 : rowOpen [336194, 5374984] 5 1376 8 22 [7, 10] = true := by
  decide +kernel

theorem step_2312_0 : step 0 [336194, 5374984] 5 1376 8 22 5 [7, 10] = some (6, 1376, 8, 22, 5, [7, 10]) := by
  decide +kernel

theorem step_2312_1 : step 1 [336194, 5374984] 5 1376 8 22 5 [7, 10] = some (6, 9152, 7, 21, 5, [6, 9]) := by
  decide +kernel

theorem step_2312_2 : step 2 [336194, 5374984] 5 1376 8 22 5 [7, 10] = some (6, 16928, 6, 18, 5, [5, 8]) := by
  decide +kernel

theorem step_2312_3 : step 3 [336194, 5374984] 5 1376 8 22 5 [7, 10] = some (6, 24704, 5, 13, 5, [4, 7]) := by
  decide +kernel

theorem step_2312_4 : step 4 [336194, 5374984] 5 1376 8 22 5 [7, 10] = some (6, 32480, 4, 6, 5, [3, 6]) := by
  decide +kernel

theorem step_2312_5 : step 5 [336194, 5374984] 5 1376 8 22 5 [7, 10] = none := by
  decide +kernel

theorem shape_2312 : search 178 [336194, 5374984] 5 1376 8 22 5 9 [7, 10] =
    (((((search 177 [336194, 5374984] 6 1376 8 22 5 9 [7, 10] ++ search 177 [336194, 5374984] 6 9152 7 21 5 9 [6, 9]) ++ search 177 [336194, 5374984] 6 16928 6 18 5 9 [5, 8]) ++ search 177 [336194, 5374984] 6 24704 5 13 5 9 [4, 7]) ++ search 177 [336194, 5374984] 6 32480 4 6 5 9 [3, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2312]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2312_0, step_2312_1, step_2312_2, step_2312_3, step_2312_4, step_2312_5]

theorem empty_2312 : search 178 [336194, 5374984] 5 1376 8 22 5 9 [7, 10] = [] := by
  rw [shape_2312]
  rw [leaf_2313, leaf_2314, leaf_2315, leaf_2316, leaf_2317]
  rfl
