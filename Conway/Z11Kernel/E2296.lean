import Conway.Z11Kernel
import Conway.Z11Kernel.L2297
import Conway.Z11Kernel.E2298
import Conway.Z11Kernel.L2336
import Conway.Z11Kernel.L2337

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2296 : rowOpen [336194] 5 1768 6 12 [3] = true := by
  decide +kernel

theorem step_2296_0 : step 0 [336194] 5 1768 6 12 5 [3] = some (6, 1768, 6, 12, 5, [3]) := by
  decide +kernel

theorem step_2296_1 : step 1 [336194] 5 1768 6 12 5 [3] = some (6, 9544, 5, 11, 5, [2]) := by
  decide +kernel

theorem step_2296_2 : step 2 [336194] 5 1768 6 12 5 [3] = some (6, 17320, 4, 8, 5, [1]) := by
  decide +kernel

theorem step_2296_3 : step 3 [336194] 5 1768 6 12 5 [3] = some (6, 25096, 3, 3, 5, [0]) := by
  decide +kernel

theorem step_2296_4 : step 4 [336194] 5 1768 6 12 5 [3] = none := by
  decide +kernel

theorem step_2296_5 : step 5 [336194] 5 1768 6 12 5 [3] = none := by
  decide +kernel

theorem shape_2296 : search 186 [336194] 5 1768 6 12 5 9 [3] =
    (((((search 185 [336194] 6 1768 6 12 5 9 [3] ++ search 185 [336194] 6 9544 5 11 5 9 [2]) ++ search 185 [336194] 6 17320 4 8 5 9 [1]) ++ search 185 [336194] 6 25096 3 3 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2296]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2296_0, step_2296_1, step_2296_2, step_2296_3, step_2296_4, step_2296_5]

theorem empty_2296 : search 186 [336194] 5 1768 6 12 5 9 [3] = [] := by
  rw [shape_2296]
  rw [leaf_2297, empty_2298, leaf_2336, leaf_2337]
  rfl
