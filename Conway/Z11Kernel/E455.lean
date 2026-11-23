import Conway.Z11Kernel
import Conway.Z11Kernel.E456

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_455 : rowOpen [112014] 8 935979 0 0 [0] = true := by
  decide +kernel

theorem step_455_0 : step 0 [112014] 8 935979 0 0 5 [0] = some (9, 935979, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_455_1 : step 1 [112014] 8 935979 0 0 5 [0] = none := by
  decide +kernel

theorem step_455_2 : step 2 [112014] 8 935979 0 0 5 [0] = none := by
  decide +kernel

theorem step_455_3 : step 3 [112014] 8 935979 0 0 5 [0] = none := by
  decide +kernel

theorem step_455_4 : step 4 [112014] 8 935979 0 0 5 [0] = none := by
  decide +kernel

theorem step_455_5 : step 5 [112014] 8 935979 0 0 5 [0] = none := by
  decide +kernel

theorem shape_455 : search 183 [112014] 8 935979 0 0 5 9 [0] =
    (((((search 182 [112014] 9 935979 0 0 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_455]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_455_0, step_455_1, step_455_2, step_455_3, step_455_4, step_455_5]

theorem empty_455 : search 183 [112014] 8 935979 0 0 5 9 [0] = [] := by
  rw [shape_455]
  rw [empty_456]
  rfl
