import Conway.Z11Kernel
import Conway.Z11Kernel.E593

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_592 : rowOpen [112014] 6 4371 3 5 [0] = true := by
  decide +kernel

theorem step_592_0 : step 0 [112014] 6 4371 3 5 5 [0] = some (7, 4371, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_592_1 : step 1 [112014] 6 4371 3 5 5 [0] = none := by
  decide +kernel

theorem step_592_2 : step 2 [112014] 6 4371 3 5 5 [0] = none := by
  decide +kernel

theorem step_592_3 : step 3 [112014] 6 4371 3 5 5 [0] = none := by
  decide +kernel

theorem step_592_4 : step 4 [112014] 6 4371 3 5 5 [0] = none := by
  decide +kernel

theorem step_592_5 : step 5 [112014] 6 4371 3 5 5 [0] = none := by
  decide +kernel

theorem shape_592 : search 185 [112014] 6 4371 3 5 5 9 [0] =
    (((((search 184 [112014] 7 4371 3 5 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_592]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_592_0, step_592_1, step_592_2, step_592_3, step_592_4, step_592_5]

theorem empty_592 : search 185 [112014] 6 4371 3 5 5 9 [0] = [] := by
  rw [shape_592]
  rw [empty_593]
  rfl
