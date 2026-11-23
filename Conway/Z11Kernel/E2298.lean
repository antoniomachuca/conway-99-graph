import Conway.Z11Kernel
import Conway.Z11Kernel.L2299
import Conway.Z11Kernel.E2300
import Conway.Z11Kernel.L2335

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2298 : rowOpen [336194] 6 9544 5 11 [2] = true := by
  decide +kernel

theorem step_2298_0 : step 0 [336194] 6 9544 5 11 5 [2] = some (7, 9544, 5, 11, 5, [2]) := by
  decide +kernel

theorem step_2298_1 : step 1 [336194] 6 9544 5 11 5 [2] = some (7, 56200, 4, 10, 5, [1]) := by
  decide +kernel

theorem step_2298_2 : step 2 [336194] 6 9544 5 11 5 [2] = some (7, 102856, 3, 7, 5, [0]) := by
  decide +kernel

theorem step_2298_3 : step 3 [336194] 6 9544 5 11 5 [2] = none := by
  decide +kernel

theorem step_2298_4 : step 4 [336194] 6 9544 5 11 5 [2] = none := by
  decide +kernel

theorem step_2298_5 : step 5 [336194] 6 9544 5 11 5 [2] = none := by
  decide +kernel

theorem shape_2298 : search 185 [336194] 6 9544 5 11 5 9 [2] =
    (((((search 184 [336194] 7 9544 5 11 5 9 [2] ++ search 184 [336194] 7 56200 4 10 5 9 [1]) ++ search 184 [336194] 7 102856 3 7 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2298]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2298_0, step_2298_1, step_2298_2, step_2298_3, step_2298_4, step_2298_5]

theorem empty_2298 : search 185 [336194] 6 9544 5 11 5 9 [2] = [] := by
  rw [shape_2298]
  rw [leaf_2299, empty_2300, leaf_2335]
  rfl
