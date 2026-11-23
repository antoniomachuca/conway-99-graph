import Conway.Z11Kernel
import Conway.Z11Kernel.L112
import Conway.Z11Kernel.E113
import Conway.Z11Kernel.E125

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_111 : rowOpen [112014] 5 5439 5 7 [6] = true := by
  decide +kernel

theorem step_111_0 : step 0 [112014] 5 5439 5 7 5 [6] = some (6, 5439, 5, 7, 5, [6]) := by
  decide +kernel

theorem step_111_1 : step 1 [112014] 5 5439 5 7 5 [6] = some (6, 13215, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_111_2 : step 2 [112014] 5 5439 5 7 5 [6] = some (6, 20991, 3, 3, 5, [2]) := by
  decide +kernel

theorem step_111_3 : step 3 [112014] 5 5439 5 7 5 [6] = none := by
  decide +kernel

theorem step_111_4 : step 4 [112014] 5 5439 5 7 5 [6] = none := by
  decide +kernel

theorem step_111_5 : step 5 [112014] 5 5439 5 7 5 [6] = none := by
  decide +kernel

theorem shape_111 : search 186 [112014] 5 5439 5 7 5 9 [6] =
    (((((search 185 [112014] 6 5439 5 7 5 9 [6] ++ search 185 [112014] 6 13215 4 6 5 9 [4]) ++ search 185 [112014] 6 20991 3 3 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_111]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_111_0, step_111_1, step_111_2, step_111_3, step_111_4, step_111_5]

theorem empty_111 : search 186 [112014] 5 5439 5 7 5 9 [6] = [] := by
  rw [shape_111]
  rw [leaf_112, empty_113, empty_125]
  rfl
