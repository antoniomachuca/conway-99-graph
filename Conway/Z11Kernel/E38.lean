import Conway.Z11Kernel
import Conway.Z11Kernel.L39
import Conway.Z11Kernel.E40
import Conway.Z11Kernel.E70
import Conway.Z11Kernel.E99
import Conway.Z11Kernel.E111

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_38 : rowOpen [112014] 4 255 9 23 [14] = true := by
  decide +kernel

theorem step_38_0 : step 0 [112014] 4 255 9 23 5 [14] = some (5, 255, 9, 23, 5, [14]) := by
  decide +kernel

theorem step_38_1 : step 1 [112014] 4 255 9 23 5 [14] = some (5, 1551, 8, 22, 5, [12]) := by
  decide +kernel

theorem step_38_2 : step 2 [112014] 4 255 9 23 5 [14] = some (5, 2847, 7, 19, 5, [10]) := by
  decide +kernel

theorem step_38_3 : step 3 [112014] 4 255 9 23 5 [14] = some (5, 4143, 6, 14, 5, [8]) := by
  decide +kernel

theorem step_38_4 : step 4 [112014] 4 255 9 23 5 [14] = some (5, 5439, 5, 7, 5, [6]) := by
  decide +kernel

theorem step_38_5 : step 5 [112014] 4 255 9 23 5 [14] = none := by
  decide +kernel

theorem shape_38 : search 187 [112014] 4 255 9 23 5 9 [14] =
    (((((search 186 [112014] 5 255 9 23 5 9 [14] ++ search 186 [112014] 5 1551 8 22 5 9 [12]) ++ search 186 [112014] 5 2847 7 19 5 9 [10]) ++ search 186 [112014] 5 4143 6 14 5 9 [8]) ++ search 186 [112014] 5 5439 5 7 5 9 [6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_38]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_38_0, step_38_1, step_38_2, step_38_3, step_38_4, step_38_5]

theorem empty_38 : search 187 [112014] 4 255 9 23 5 9 [14] = [] := by
  rw [shape_38]
  rw [leaf_39, empty_40, empty_70, empty_99, empty_111]
  rfl
