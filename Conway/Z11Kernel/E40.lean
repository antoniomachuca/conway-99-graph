import Conway.Z11Kernel
import Conway.Z11Kernel.L41
import Conway.Z11Kernel.L42
import Conway.Z11Kernel.E43
import Conway.Z11Kernel.L57
import Conway.Z11Kernel.E58

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_40 : rowOpen [112014] 5 1551 8 22 [12] = true := by
  decide +kernel

theorem step_40_0 : step 0 [112014] 5 1551 8 22 5 [12] = some (6, 1551, 8, 22, 5, [12]) := by
  decide +kernel

theorem step_40_1 : step 1 [112014] 5 1551 8 22 5 [12] = some (6, 9327, 7, 21, 5, [10]) := by
  decide +kernel

theorem step_40_2 : step 2 [112014] 5 1551 8 22 5 [12] = some (6, 17103, 6, 18, 5, [8]) := by
  decide +kernel

theorem step_40_3 : step 3 [112014] 5 1551 8 22 5 [12] = some (6, 24879, 5, 13, 5, [6]) := by
  decide +kernel

theorem step_40_4 : step 4 [112014] 5 1551 8 22 5 [12] = some (6, 32655, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_40_5 : step 5 [112014] 5 1551 8 22 5 [12] = none := by
  decide +kernel

theorem shape_40 : search 186 [112014] 5 1551 8 22 5 9 [12] =
    (((((search 185 [112014] 6 1551 8 22 5 9 [12] ++ search 185 [112014] 6 9327 7 21 5 9 [10]) ++ search 185 [112014] 6 17103 6 18 5 9 [8]) ++ search 185 [112014] 6 24879 5 13 5 9 [6]) ++ search 185 [112014] 6 32655 4 6 5 9 [4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_40]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_40_0, step_40_1, step_40_2, step_40_3, step_40_4, step_40_5]

theorem empty_40 : search 186 [112014] 5 1551 8 22 5 9 [12] = [] := by
  rw [shape_40]
  rw [leaf_41, leaf_42, empty_43, leaf_57, empty_58]
  rfl
