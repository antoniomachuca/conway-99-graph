import Conway.Z11Kernel
import Conway.Z11Kernel.L2030
import Conway.Z11Kernel.E2031
import Conway.Z11Kernel.E2040
import Conway.Z11Kernel.L2049

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2029 : rowOpen [336194] 4 436 8 14 [6] = true := by
  decide +kernel

theorem step_2029_0 : step 0 [336194] 4 436 8 14 5 [6] = some (5, 436, 8, 14, 5, [6]) := by
  decide +kernel

theorem step_2029_1 : step 1 [336194] 4 436 8 14 5 [6] = some (5, 1732, 7, 13, 5, [5]) := by
  decide +kernel

theorem step_2029_2 : step 2 [336194] 4 436 8 14 5 [6] = some (5, 3028, 6, 10, 5, [4]) := by
  decide +kernel

theorem step_2029_3 : step 3 [336194] 4 436 8 14 5 [6] = some (5, 4324, 5, 5, 5, [3]) := by
  decide +kernel

theorem step_2029_4 : step 4 [336194] 4 436 8 14 5 [6] = none := by
  decide +kernel

theorem step_2029_5 : step 5 [336194] 4 436 8 14 5 [6] = none := by
  decide +kernel

theorem shape_2029 : search 187 [336194] 4 436 8 14 5 9 [6] =
    (((((search 186 [336194] 5 436 8 14 5 9 [6] ++ search 186 [336194] 5 1732 7 13 5 9 [5]) ++ search 186 [336194] 5 3028 6 10 5 9 [4]) ++ search 186 [336194] 5 4324 5 5 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2029]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2029_0, step_2029_1, step_2029_2, step_2029_3, step_2029_4, step_2029_5]

theorem empty_2029 : search 187 [336194] 4 436 8 14 5 9 [6] = [] := by
  rw [shape_2029]
  rw [leaf_2030, empty_2031, empty_2040, leaf_2049]
  rfl
