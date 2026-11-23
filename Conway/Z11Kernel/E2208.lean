import Conway.Z11Kernel
import Conway.Z11Kernel.L2209
import Conway.Z11Kernel.L2210
import Conway.Z11Kernel.L2211
import Conway.Z11Kernel.L2212
import Conway.Z11Kernel.L2213

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2208 : rowOpen [336194, 4015264] 4 296 8 22 [6, 10] = true := by
  decide +kernel

theorem step_2208_0 : step 0 [336194, 4015264] 4 296 8 22 5 [6, 10] = some (5, 296, 8, 22, 5, [6, 10]) := by
  decide +kernel

theorem step_2208_1 : step 1 [336194, 4015264] 4 296 8 22 5 [6, 10] = some (5, 1592, 7, 21, 5, [5, 8]) := by
  decide +kernel

theorem step_2208_2 : step 2 [336194, 4015264] 4 296 8 22 5 [6, 10] = some (5, 2888, 6, 18, 5, [4, 6]) := by
  decide +kernel

theorem step_2208_3 : step 3 [336194, 4015264] 4 296 8 22 5 [6, 10] = some (5, 4184, 5, 13, 5, [3, 4]) := by
  decide +kernel

theorem step_2208_4 : step 4 [336194, 4015264] 4 296 8 22 5 [6, 10] = some (5, 5480, 4, 6, 5, [2, 2]) := by
  decide +kernel

theorem step_2208_5 : step 5 [336194, 4015264] 4 296 8 22 5 [6, 10] = none := by
  decide +kernel

theorem shape_2208 : search 179 [336194, 4015264] 4 296 8 22 5 9 [6, 10] =
    (((((search 178 [336194, 4015264] 5 296 8 22 5 9 [6, 10] ++ search 178 [336194, 4015264] 5 1592 7 21 5 9 [5, 8]) ++ search 178 [336194, 4015264] 5 2888 6 18 5 9 [4, 6]) ++ search 178 [336194, 4015264] 5 4184 5 13 5 9 [3, 4]) ++ search 178 [336194, 4015264] 5 5480 4 6 5 9 [2, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2208]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2208_0, step_2208_1, step_2208_2, step_2208_3, step_2208_4, step_2208_5]

theorem empty_2208 : search 179 [336194, 4015264] 4 296 8 22 5 9 [6, 10] = [] := by
  rw [shape_2208]
  rw [leaf_2209, leaf_2210, leaf_2211, leaf_2212, leaf_2213]
  rfl
