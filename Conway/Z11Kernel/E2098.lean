import Conway.Z11Kernel
import Conway.Z11Kernel.L2099
import Conway.Z11Kernel.L2100
import Conway.Z11Kernel.E2101

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2098 : rowOpen [336194] 7 109120 4 8 [2] = true := by
  decide +kernel

theorem step_2098_0 : step 0 [336194] 7 109120 4 8 5 [2] = some (8, 109120, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_2098_1 : step 1 [336194] 7 109120 4 8 5 [2] = some (8, 389056, 3, 7, 5, [1]) := by
  decide +kernel

theorem step_2098_2 : step 2 [336194] 7 109120 4 8 5 [2] = some (8, 668992, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_2098_3 : step 3 [336194] 7 109120 4 8 5 [2] = none := by
  decide +kernel

theorem step_2098_4 : step 4 [336194] 7 109120 4 8 5 [2] = none := by
  decide +kernel

theorem step_2098_5 : step 5 [336194] 7 109120 4 8 5 [2] = none := by
  decide +kernel

theorem shape_2098 : search 184 [336194] 7 109120 4 8 5 9 [2] =
    (((((search 183 [336194] 8 109120 4 8 5 9 [2] ++ search 183 [336194] 8 389056 3 7 5 9 [1]) ++ search 183 [336194] 8 668992 2 4 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2098]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2098_0, step_2098_1, step_2098_2, step_2098_3, step_2098_4, step_2098_5]

theorem empty_2098 : search 184 [336194] 7 109120 4 8 5 9 [2] = [] := by
  rw [shape_2098]
  rw [leaf_2099, leaf_2100, empty_2101]
  rfl
