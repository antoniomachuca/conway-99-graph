import Conway.Z11Kernel
import Conway.Z11Kernel.L2066
import Conway.Z11Kernel.E2067

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2065 : rowOpen [336194] 8 671368 1 1 [0] = true := by
  decide +kernel

theorem step_2065_0 : step 0 [336194] 8 671368 1 1 5 [0] = some (9, 671368, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_2065_1 : step 1 [336194] 8 671368 1 1 5 [0] = some (9, 2350984, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2065_2 : step 2 [336194] 8 671368 1 1 5 [0] = none := by
  decide +kernel

theorem step_2065_3 : step 3 [336194] 8 671368 1 1 5 [0] = none := by
  decide +kernel

theorem step_2065_4 : step 4 [336194] 8 671368 1 1 5 [0] = none := by
  decide +kernel

theorem step_2065_5 : step 5 [336194] 8 671368 1 1 5 [0] = none := by
  decide +kernel

theorem shape_2065 : search 183 [336194] 8 671368 1 1 5 9 [0] =
    (((((search 182 [336194] 9 671368 1 1 5 9 [0] ++ search 182 [336194] 9 2350984 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2065]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2065_0, step_2065_1, step_2065_2, step_2065_3, step_2065_4, step_2065_5]

theorem empty_2065 : search 183 [336194] 8 671368 1 1 5 9 [0] = [] := by
  rw [shape_2065]
  rw [leaf_2066, empty_2067]
  rfl
