import Conway.Z11Kernel
import Conway.Z11Kernel.L89
import Conway.Z11Kernel.E90

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_88 : rowOpen [112014] 6 33951 3 3 [2] = true := by
  decide +kernel

theorem step_88_0 : step 0 [112014] 6 33951 3 3 5 [2] = some (7, 33951, 3, 3, 5, [2]) := by
  decide +kernel

theorem step_88_1 : step 1 [112014] 6 33951 3 3 5 [2] = some (7, 80607, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_88_2 : step 2 [112014] 6 33951 3 3 5 [2] = none := by
  decide +kernel

theorem step_88_3 : step 3 [112014] 6 33951 3 3 5 [2] = none := by
  decide +kernel

theorem step_88_4 : step 4 [112014] 6 33951 3 3 5 [2] = none := by
  decide +kernel

theorem step_88_5 : step 5 [112014] 6 33951 3 3 5 [2] = none := by
  decide +kernel

theorem shape_88 : search 185 [112014] 6 33951 3 3 5 9 [2] =
    (((((search 184 [112014] 7 33951 3 3 5 9 [2] ++ search 184 [112014] 7 80607 2 2 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_88]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_88_0, step_88_1, step_88_2, step_88_3, step_88_4, step_88_5]

theorem empty_88 : search 185 [112014] 6 33951 3 3 5 9 [2] = [] := by
  rw [shape_88]
  rw [leaf_89, empty_90]
  rfl
