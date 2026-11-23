import Conway.Z11Kernel
import Conway.Z11Kernel.L2173
import Conway.Z11Kernel.E2174

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2172 : rowOpen [336194] 7 71536 3 5 [1] = true := by
  decide +kernel

theorem step_2172_0 : step 0 [336194] 7 71536 3 5 5 [1] = some (8, 71536, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_2172_1 : step 1 [336194] 7 71536 3 5 5 [1] = some (8, 351472, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_2172_2 : step 2 [336194] 7 71536 3 5 5 [1] = none := by
  decide +kernel

theorem step_2172_3 : step 3 [336194] 7 71536 3 5 5 [1] = none := by
  decide +kernel

theorem step_2172_4 : step 4 [336194] 7 71536 3 5 5 [1] = none := by
  decide +kernel

theorem step_2172_5 : step 5 [336194] 7 71536 3 5 5 [1] = none := by
  decide +kernel

theorem shape_2172 : search 184 [336194] 7 71536 3 5 5 9 [1] =
    (((((search 183 [336194] 8 71536 3 5 5 9 [1] ++ search 183 [336194] 8 351472 2 4 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2172]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2172_0, step_2172_1, step_2172_2, step_2172_3, step_2172_4, step_2172_5]

theorem empty_2172 : search 184 [336194] 7 71536 3 5 5 9 [1] = [] := by
  rw [shape_2172]
  rw [leaf_2173, empty_2174]
  rfl
