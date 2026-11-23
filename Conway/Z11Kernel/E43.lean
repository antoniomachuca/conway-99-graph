import Conway.Z11Kernel
import Conway.Z11Kernel.L44
import Conway.Z11Kernel.L45
import Conway.Z11Kernel.L46
import Conway.Z11Kernel.L47
import Conway.Z11Kernel.E48

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_43 : rowOpen [112014] 6 17103 6 18 [8] = true := by
  decide +kernel

theorem step_43_0 : step 0 [112014] 6 17103 6 18 5 [8] = some (7, 17103, 6, 18, 5, [8]) := by
  decide +kernel

theorem step_43_1 : step 1 [112014] 6 17103 6 18 5 [8] = some (7, 63759, 5, 17, 5, [6]) := by
  decide +kernel

theorem step_43_2 : step 2 [112014] 6 17103 6 18 5 [8] = some (7, 110415, 4, 14, 5, [4]) := by
  decide +kernel

theorem step_43_3 : step 3 [112014] 6 17103 6 18 5 [8] = some (7, 157071, 3, 9, 5, [2]) := by
  decide +kernel

theorem step_43_4 : step 4 [112014] 6 17103 6 18 5 [8] = some (7, 203727, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_43_5 : step 5 [112014] 6 17103 6 18 5 [8] = none := by
  decide +kernel

theorem shape_43 : search 185 [112014] 6 17103 6 18 5 9 [8] =
    (((((search 184 [112014] 7 17103 6 18 5 9 [8] ++ search 184 [112014] 7 63759 5 17 5 9 [6]) ++ search 184 [112014] 7 110415 4 14 5 9 [4]) ++ search 184 [112014] 7 157071 3 9 5 9 [2]) ++ search 184 [112014] 7 203727 2 2 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_43]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_43_0, step_43_1, step_43_2, step_43_3, step_43_4, step_43_5]

theorem empty_43 : search 185 [112014] 6 17103 6 18 5 9 [8] = [] := by
  rw [shape_43]
  rw [leaf_44, leaf_45, leaf_46, leaf_47, empty_48]
  rfl
