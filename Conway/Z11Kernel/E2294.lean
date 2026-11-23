import Conway.Z11Kernel
import Conway.Z11Kernel.L2295
import Conway.Z11Kernel.E2296
import Conway.Z11Kernel.L2338
import Conway.Z11Kernel.L2339

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2294 : rowOpen [336194] 4 472 7 13 [4] = true := by
  decide +kernel

theorem step_2294_0 : step 0 [336194] 4 472 7 13 5 [4] = some (5, 472, 7, 13, 5, [4]) := by
  decide +kernel

theorem step_2294_1 : step 1 [336194] 4 472 7 13 5 [4] = some (5, 1768, 6, 12, 5, [3]) := by
  decide +kernel

theorem step_2294_2 : step 2 [336194] 4 472 7 13 5 [4] = some (5, 3064, 5, 9, 5, [2]) := by
  decide +kernel

theorem step_2294_3 : step 3 [336194] 4 472 7 13 5 [4] = some (5, 4360, 4, 4, 5, [1]) := by
  decide +kernel

theorem step_2294_4 : step 4 [336194] 4 472 7 13 5 [4] = none := by
  decide +kernel

theorem step_2294_5 : step 5 [336194] 4 472 7 13 5 [4] = none := by
  decide +kernel

theorem shape_2294 : search 187 [336194] 4 472 7 13 5 9 [4] =
    (((((search 186 [336194] 5 472 7 13 5 9 [4] ++ search 186 [336194] 5 1768 6 12 5 9 [3]) ++ search 186 [336194] 5 3064 5 9 5 9 [2]) ++ search 186 [336194] 5 4360 4 4 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2294]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2294_0, step_2294_1, step_2294_2, step_2294_3, step_2294_4, step_2294_5]

theorem empty_2294 : search 187 [336194] 4 472 7 13 5 9 [4] = [] := by
  rw [shape_2294]
  rw [leaf_2295, empty_2296, leaf_2338, leaf_2339]
  rfl
