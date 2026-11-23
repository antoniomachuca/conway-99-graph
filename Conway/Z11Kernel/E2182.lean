import Conway.Z11Kernel
import Conway.Z11Kernel.L2183
import Conway.Z11Kernel.L2184
import Conway.Z11Kernel.L2185
import Conway.Z11Kernel.L2186
import Conway.Z11Kernel.L2187

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2182 : rowOpen [336194, 3710704] 4 296 8 22 [6, 10] = true := by
  decide +kernel

theorem step_2182_0 : step 0 [336194, 3710704] 4 296 8 22 5 [6, 10] = some (5, 296, 8, 22, 5, [6, 10]) := by
  decide +kernel

theorem step_2182_1 : step 1 [336194, 3710704] 4 296 8 22 5 [6, 10] = some (5, 1592, 7, 21, 5, [5, 9]) := by
  decide +kernel

theorem step_2182_2 : step 2 [336194, 3710704] 4 296 8 22 5 [6, 10] = some (5, 2888, 6, 18, 5, [4, 8]) := by
  decide +kernel

theorem step_2182_3 : step 3 [336194, 3710704] 4 296 8 22 5 [6, 10] = some (5, 4184, 5, 13, 5, [3, 7]) := by
  decide +kernel

theorem step_2182_4 : step 4 [336194, 3710704] 4 296 8 22 5 [6, 10] = some (5, 5480, 4, 6, 5, [2, 6]) := by
  decide +kernel

theorem step_2182_5 : step 5 [336194, 3710704] 4 296 8 22 5 [6, 10] = none := by
  decide +kernel

theorem shape_2182 : search 179 [336194, 3710704] 4 296 8 22 5 9 [6, 10] =
    (((((search 178 [336194, 3710704] 5 296 8 22 5 9 [6, 10] ++ search 178 [336194, 3710704] 5 1592 7 21 5 9 [5, 9]) ++ search 178 [336194, 3710704] 5 2888 6 18 5 9 [4, 8]) ++ search 178 [336194, 3710704] 5 4184 5 13 5 9 [3, 7]) ++ search 178 [336194, 3710704] 5 5480 4 6 5 9 [2, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2182]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2182_0, step_2182_1, step_2182_2, step_2182_3, step_2182_4, step_2182_5]

theorem empty_2182 : search 179 [336194, 3710704] 4 296 8 22 5 9 [6, 10] = [] := by
  rw [shape_2182]
  rw [leaf_2183, leaf_2184, leaf_2185, leaf_2186, leaf_2187]
  rfl
