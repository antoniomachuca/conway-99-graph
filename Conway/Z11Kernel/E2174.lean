import Conway.Z11Kernel
import Conway.Z11Kernel.L2175
import Conway.Z11Kernel.L2176
import Conway.Z11Kernel.E2177

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2174 : rowOpen [336194] 8 351472 2 4 [0] = true := by
  decide +kernel

theorem step_2174_0 : step 0 [336194] 8 351472 2 4 5 [0] = some (9, 351472, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_2174_1 : step 1 [336194] 8 351472 2 4 5 [0] = some (9, 2031088, 1, 3, 5, [0]) := by
  decide +kernel

theorem step_2174_2 : step 2 [336194] 8 351472 2 4 5 [0] = some (9, 3710704, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2174_3 : step 3 [336194] 8 351472 2 4 5 [0] = none := by
  decide +kernel

theorem step_2174_4 : step 4 [336194] 8 351472 2 4 5 [0] = none := by
  decide +kernel

theorem step_2174_5 : step 5 [336194] 8 351472 2 4 5 [0] = none := by
  decide +kernel

theorem shape_2174 : search 183 [336194] 8 351472 2 4 5 9 [0] =
    (((((search 182 [336194] 9 351472 2 4 5 9 [0] ++ search 182 [336194] 9 2031088 1 3 5 9 [0]) ++ search 182 [336194] 9 3710704 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2174]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2174_0, step_2174_1, step_2174_2, step_2174_3, step_2174_4, step_2174_5]

theorem empty_2174 : search 183 [336194] 8 351472 2 4 5 9 [0] = [] := by
  rw [shape_2174]
  rw [leaf_2175, leaf_2176, empty_2177]
  rfl
