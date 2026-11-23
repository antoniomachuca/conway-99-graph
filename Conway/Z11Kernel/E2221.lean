import Conway.Z11Kernel
import Conway.Z11Kernel.L2222
import Conway.Z11Kernel.L2223
import Conway.Z11Kernel.E2224

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2221 : rowOpen [336194] 7 18400 4 8 [2] = true := by
  decide +kernel

theorem step_2221_0 : step 0 [336194] 7 18400 4 8 5 [2] = some (8, 18400, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_2221_1 : step 1 [336194] 7 18400 4 8 5 [2] = some (8, 298336, 3, 7, 5, [1]) := by
  decide +kernel

theorem step_2221_2 : step 2 [336194] 7 18400 4 8 5 [2] = some (8, 578272, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_2221_3 : step 3 [336194] 7 18400 4 8 5 [2] = none := by
  decide +kernel

theorem step_2221_4 : step 4 [336194] 7 18400 4 8 5 [2] = none := by
  decide +kernel

theorem step_2221_5 : step 5 [336194] 7 18400 4 8 5 [2] = none := by
  decide +kernel

theorem shape_2221 : search 184 [336194] 7 18400 4 8 5 9 [2] =
    (((((search 183 [336194] 8 18400 4 8 5 9 [2] ++ search 183 [336194] 8 298336 3 7 5 9 [1]) ++ search 183 [336194] 8 578272 2 4 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2221]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2221_0, step_2221_1, step_2221_2, step_2221_3, step_2221_4, step_2221_5]

theorem empty_2221 : search 184 [336194] 7 18400 4 8 5 9 [2] = [] := by
  rw [shape_2221]
  rw [leaf_2222, leaf_2223, empty_2224]
  rfl
