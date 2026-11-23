import Conway.Z11Kernel
import Conway.Z11Kernel.L2035
import Conway.Z11Kernel.L2036
import Conway.Z11Kernel.L2037
import Conway.Z11Kernel.L2038

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2034 : rowOpen [336194] 6 17284 5 9 [3] = true := by
  decide +kernel

theorem step_2034_0 : step 0 [336194] 6 17284 5 9 5 [3] = some (7, 17284, 5, 9, 5, [3]) := by
  decide +kernel

theorem step_2034_1 : step 1 [336194] 6 17284 5 9 5 [3] = some (7, 63940, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_2034_2 : step 2 [336194] 6 17284 5 9 5 [3] = some (7, 110596, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_2034_3 : step 3 [336194] 6 17284 5 9 5 [3] = some (7, 157252, 2, 0, 5, [0]) := by
  decide +kernel

theorem step_2034_4 : step 4 [336194] 6 17284 5 9 5 [3] = none := by
  decide +kernel

theorem step_2034_5 : step 5 [336194] 6 17284 5 9 5 [3] = none := by
  decide +kernel

theorem shape_2034 : search 185 [336194] 6 17284 5 9 5 9 [3] =
    (((((search 184 [336194] 7 17284 5 9 5 9 [3] ++ search 184 [336194] 7 63940 4 8 5 9 [2]) ++ search 184 [336194] 7 110596 3 5 5 9 [1]) ++ search 184 [336194] 7 157252 2 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2034]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2034_0, step_2034_1, step_2034_2, step_2034_3, step_2034_4, step_2034_5]

theorem empty_2034 : search 185 [336194] 6 17284 5 9 5 9 [3] = [] := by
  rw [shape_2034]
  rw [leaf_2035, leaf_2036, leaf_2037, leaf_2038]
  rfl
