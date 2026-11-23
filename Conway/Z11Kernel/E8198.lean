import Conway.Z11Kernel
import Conway.Z11Kernel.L8199
import Conway.Z11Kernel.E8200
import Conway.Z11Kernel.L8256
import Conway.Z11Kernel.E8257

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8198 : rowOpen [2015584] 7 58970 4 10 [4] = true := by
  decide +kernel

theorem step_8198_0 : step 0 [2015584] 7 58970 4 10 5 [4] = some (8, 58970, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_8198_1 : step 1 [2015584] 7 58970 4 10 5 [4] = some (8, 338906, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_8198_2 : step 2 [2015584] 7 58970 4 10 5 [4] = some (8, 618842, 2, 6, 5, [2]) := by
  decide +kernel

theorem step_8198_3 : step 3 [2015584] 7 58970 4 10 5 [4] = some (8, 898778, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_8198_4 : step 4 [2015584] 7 58970 4 10 5 [4] = none := by
  decide +kernel

theorem step_8198_5 : step 5 [2015584] 7 58970 4 10 5 [4] = none := by
  decide +kernel

theorem shape_8198 : search 184 [2015584] 7 58970 4 10 5 9 [4] =
    (((((search 183 [2015584] 8 58970 4 10 5 9 [4] ++ search 183 [2015584] 8 338906 3 9 5 9 [3]) ++ search 183 [2015584] 8 618842 2 6 5 9 [2]) ++ search 183 [2015584] 8 898778 1 1 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8198]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8198_0, step_8198_1, step_8198_2, step_8198_3, step_8198_4, step_8198_5]

theorem empty_8198 : search 184 [2015584] 7 58970 4 10 5 9 [4] = [] := by
  rw [shape_8198]
  rw [leaf_8199, empty_8200, leaf_8256, empty_8257]
  rfl
