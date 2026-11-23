import Conway.Z11Kernel
import Conway.Z11Kernel.L2110
import Conway.Z11Kernel.L2111
import Conway.Z11Kernel.L2112
import Conway.Z11Kernel.L2113
import Conway.Z11Kernel.L2114

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2109 : rowOpen [336194, 4028224] 4 296 8 22 [6, 10] = true := by
  decide +kernel

theorem step_2109_0 : step 0 [336194, 4028224] 4 296 8 22 5 [6, 10] = some (5, 296, 8, 22, 5, [6, 10]) := by
  decide +kernel

theorem step_2109_1 : step 1 [336194, 4028224] 4 296 8 22 5 [6, 10] = some (5, 1592, 7, 21, 5, [5, 10]) := by
  decide +kernel

theorem step_2109_2 : step 2 [336194, 4028224] 4 296 8 22 5 [6, 10] = some (5, 2888, 6, 18, 5, [4, 10]) := by
  decide +kernel

theorem step_2109_3 : step 3 [336194, 4028224] 4 296 8 22 5 [6, 10] = some (5, 4184, 5, 13, 5, [3, 10]) := by
  decide +kernel

theorem step_2109_4 : step 4 [336194, 4028224] 4 296 8 22 5 [6, 10] = some (5, 5480, 4, 6, 5, [2, 10]) := by
  decide +kernel

theorem step_2109_5 : step 5 [336194, 4028224] 4 296 8 22 5 [6, 10] = none := by
  decide +kernel

theorem shape_2109 : search 179 [336194, 4028224] 4 296 8 22 5 9 [6, 10] =
    (((((search 178 [336194, 4028224] 5 296 8 22 5 9 [6, 10] ++ search 178 [336194, 4028224] 5 1592 7 21 5 9 [5, 10]) ++ search 178 [336194, 4028224] 5 2888 6 18 5 9 [4, 10]) ++ search 178 [336194, 4028224] 5 4184 5 13 5 9 [3, 10]) ++ search 178 [336194, 4028224] 5 5480 4 6 5 9 [2, 10]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2109]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2109_0, step_2109_1, step_2109_2, step_2109_3, step_2109_4, step_2109_5]

theorem empty_2109 : search 179 [336194, 4028224] 4 296 8 22 5 9 [6, 10] = [] := by
  rw [shape_2109]
  rw [leaf_2110, leaf_2111, leaf_2112, leaf_2113, leaf_2114]
  rfl
