import Conway.Z11Kernel
import Conway.Z11Kernel.L2253
import Conway.Z11Kernel.L2254
import Conway.Z11Kernel.L2255
import Conway.Z11Kernel.L2256
import Conway.Z11Kernel.L2257

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2252 : rowOpen [336194, 3470944] 4 296 8 22 [6, 10] = true := by
  decide +kernel

theorem step_2252_0 : step 0 [336194, 3470944] 4 296 8 22 5 [6, 10] = some (5, 296, 8, 22, 5, [6, 10]) := by
  decide +kernel

theorem step_2252_1 : step 1 [336194, 3470944] 4 296 8 22 5 [6, 10] = some (5, 1592, 7, 21, 5, [5, 8]) := by
  decide +kernel

theorem step_2252_2 : step 2 [336194, 3470944] 4 296 8 22 5 [6, 10] = some (5, 2888, 6, 18, 5, [4, 6]) := by
  decide +kernel

theorem step_2252_3 : step 3 [336194, 3470944] 4 296 8 22 5 [6, 10] = some (5, 4184, 5, 13, 5, [3, 4]) := by
  decide +kernel

theorem step_2252_4 : step 4 [336194, 3470944] 4 296 8 22 5 [6, 10] = some (5, 5480, 4, 6, 5, [2, 2]) := by
  decide +kernel

theorem step_2252_5 : step 5 [336194, 3470944] 4 296 8 22 5 [6, 10] = none := by
  decide +kernel

theorem shape_2252 : search 179 [336194, 3470944] 4 296 8 22 5 9 [6, 10] =
    (((((search 178 [336194, 3470944] 5 296 8 22 5 9 [6, 10] ++ search 178 [336194, 3470944] 5 1592 7 21 5 9 [5, 8]) ++ search 178 [336194, 3470944] 5 2888 6 18 5 9 [4, 6]) ++ search 178 [336194, 3470944] 5 4184 5 13 5 9 [3, 4]) ++ search 178 [336194, 3470944] 5 5480 4 6 5 9 [2, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2252]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2252_0, step_2252_1, step_2252_2, step_2252_3, step_2252_4, step_2252_5]

theorem empty_2252 : search 179 [336194, 3470944] 4 296 8 22 5 9 [6, 10] = [] := by
  rw [shape_2252]
  rw [leaf_2253, leaf_2254, leaf_2255, leaf_2256, leaf_2257]
  rfl
