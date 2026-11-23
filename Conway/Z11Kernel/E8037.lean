import Conway.Z11Kernel
import Conway.Z11Kernel.L8038
import Conway.Z11Kernel.L8039
import Conway.Z11Kernel.L8040
import Conway.Z11Kernel.L8041
import Conway.Z11Kernel.L8042

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8037 : rowOpen [2015584, 3945674] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_8037_0 : step 0 [2015584, 3945674] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_8037_1 : step 1 [2015584, 3945674] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 15]) := by
  decide +kernel

theorem step_8037_2 : step 2 [2015584, 3945674] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 12]) := by
  decide +kernel

theorem step_8037_3 : step 3 [2015584, 3945674] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 9]) := by
  decide +kernel

theorem step_8037_4 : step 4 [2015584, 3945674] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 6]) := by
  decide +kernel

theorem step_8037_5 : step 5 [2015584, 3945674] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_8037 : search 180 [2015584, 3945674] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 3945674] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 3945674] 4 290 9 23 5 9 [7, 15]) ++ search 179 [2015584, 3945674] 4 506 8 20 5 9 [6, 12]) ++ search 179 [2015584, 3945674] 4 722 7 15 5 9 [5, 9]) ++ search 179 [2015584, 3945674] 4 938 6 8 5 9 [4, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8037]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8037_0, step_8037_1, step_8037_2, step_8037_3, step_8037_4, step_8037_5]

theorem empty_8037 : search 180 [2015584, 3945674] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_8037]
  rw [leaf_8038, leaf_8039, leaf_8040, leaf_8041, leaf_8042]
  rfl
