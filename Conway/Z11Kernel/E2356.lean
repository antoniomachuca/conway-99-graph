import Conway.Z11Kernel
import Conway.Z11Kernel.L2357
import Conway.Z11Kernel.L2358
import Conway.Z11Kernel.L2359
import Conway.Z11Kernel.L2360

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2356 : rowOpen [336194] 6 10444 5 9 [3] = true := by
  decide +kernel

theorem step_2356_0 : step 0 [336194] 6 10444 5 9 5 [3] = some (7, 10444, 5, 9, 5, [3]) := by
  decide +kernel

theorem step_2356_1 : step 1 [336194] 6 10444 5 9 5 [3] = some (7, 57100, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_2356_2 : step 2 [336194] 6 10444 5 9 5 [3] = some (7, 103756, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_2356_3 : step 3 [336194] 6 10444 5 9 5 [3] = some (7, 150412, 2, 0, 5, [0]) := by
  decide +kernel

theorem step_2356_4 : step 4 [336194] 6 10444 5 9 5 [3] = none := by
  decide +kernel

theorem step_2356_5 : step 5 [336194] 6 10444 5 9 5 [3] = none := by
  decide +kernel

theorem shape_2356 : search 185 [336194] 6 10444 5 9 5 9 [3] =
    (((((search 184 [336194] 7 10444 5 9 5 9 [3] ++ search 184 [336194] 7 57100 4 8 5 9 [2]) ++ search 184 [336194] 7 103756 3 5 5 9 [1]) ++ search 184 [336194] 7 150412 2 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2356]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2356_0, step_2356_1, step_2356_2, step_2356_3, step_2356_4, step_2356_5]

theorem empty_2356 : search 185 [336194] 6 10444 5 9 5 9 [3] = [] := by
  rw [shape_2356]
  rw [leaf_2357, leaf_2358, leaf_2359, leaf_2360]
  rfl
