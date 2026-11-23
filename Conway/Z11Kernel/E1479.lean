import Conway.Z11Kernel
import Conway.Z11Kernel.L1480
import Conway.Z11Kernel.E1481
import Conway.Z11Kernel.L1485

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1479 : rowOpen [345264] 3 88 6 8 [6] = true := by
  decide +kernel

theorem step_1479_0 : step 0 [345264] 3 88 6 8 5 [6] = some (4, 88, 6, 8, 5, [6]) := by
  decide +kernel

theorem step_1479_1 : step 1 [345264] 3 88 6 8 5 [6] = some (4, 304, 5, 7, 5, [4]) := by
  decide +kernel

theorem step_1479_2 : step 2 [345264] 3 88 6 8 5 [6] = some (4, 520, 4, 4, 5, [2]) := by
  decide +kernel

theorem step_1479_3 : step 3 [345264] 3 88 6 8 5 [6] = none := by
  decide +kernel

theorem step_1479_4 : step 4 [345264] 3 88 6 8 5 [6] = none := by
  decide +kernel

theorem step_1479_5 : step 5 [345264] 3 88 6 8 5 [6] = none := by
  decide +kernel

theorem shape_1479 : search 188 [345264] 3 88 6 8 5 9 [6] =
    (((((search 187 [345264] 4 88 6 8 5 9 [6] ++ search 187 [345264] 4 304 5 7 5 9 [4]) ++ search 187 [345264] 4 520 4 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1479]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1479_0, step_1479_1, step_1479_2, step_1479_3, step_1479_4, step_1479_5]

theorem empty_1479 : search 188 [345264] 3 88 6 8 5 9 [6] = [] := by
  rw [shape_1479]
  rw [leaf_1480, empty_1481, leaf_1485]
  rfl
