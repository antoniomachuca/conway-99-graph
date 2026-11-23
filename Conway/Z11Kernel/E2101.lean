import Conway.Z11Kernel
import Conway.Z11Kernel.L2102
import Conway.Z11Kernel.L2103
import Conway.Z11Kernel.E2104

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2101 : rowOpen [336194] 8 668992 2 4 [0] = true := by
  decide +kernel

theorem step_2101_0 : step 0 [336194] 8 668992 2 4 5 [0] = some (9, 668992, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_2101_1 : step 1 [336194] 8 668992 2 4 5 [0] = some (9, 2348608, 1, 3, 5, [0]) := by
  decide +kernel

theorem step_2101_2 : step 2 [336194] 8 668992 2 4 5 [0] = some (9, 4028224, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2101_3 : step 3 [336194] 8 668992 2 4 5 [0] = none := by
  decide +kernel

theorem step_2101_4 : step 4 [336194] 8 668992 2 4 5 [0] = none := by
  decide +kernel

theorem step_2101_5 : step 5 [336194] 8 668992 2 4 5 [0] = none := by
  decide +kernel

theorem shape_2101 : search 183 [336194] 8 668992 2 4 5 9 [0] =
    (((((search 182 [336194] 9 668992 2 4 5 9 [0] ++ search 182 [336194] 9 2348608 1 3 5 9 [0]) ++ search 182 [336194] 9 4028224 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2101]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2101_0, step_2101_1, step_2101_2, step_2101_3, step_2101_4, step_2101_5]

theorem empty_2101 : search 183 [336194] 8 668992 2 4 5 9 [0] = [] := by
  rw [shape_2101]
  rw [leaf_2102, leaf_2103, empty_2104]
  rfl
