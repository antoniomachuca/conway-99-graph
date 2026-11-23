import Conway.Z11Kernel
import Conway.Z11Kernel.L91
import Conway.Z11Kernel.E92

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_90 : rowOpen [112014] 7 80607 2 2 [0] = true := by
  decide +kernel

theorem step_90_0 : step 0 [112014] 7 80607 2 2 5 [0] = some (8, 80607, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_90_1 : step 1 [112014] 7 80607 2 2 5 [0] = some (8, 360543, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_90_2 : step 2 [112014] 7 80607 2 2 5 [0] = none := by
  decide +kernel

theorem step_90_3 : step 3 [112014] 7 80607 2 2 5 [0] = none := by
  decide +kernel

theorem step_90_4 : step 4 [112014] 7 80607 2 2 5 [0] = none := by
  decide +kernel

theorem step_90_5 : step 5 [112014] 7 80607 2 2 5 [0] = none := by
  decide +kernel

theorem shape_90 : search 184 [112014] 7 80607 2 2 5 9 [0] =
    (((((search 183 [112014] 8 80607 2 2 5 9 [0] ++ search 183 [112014] 8 360543 1 1 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_90]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_90_0, step_90_1, step_90_2, step_90_3, step_90_4, step_90_5]

theorem empty_90 : search 184 [112014] 7 80607 2 2 5 9 [0] = [] := by
  rw [shape_90]
  rw [leaf_91, empty_92]
  rfl
