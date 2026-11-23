import Conway.Z11Kernel
import Conway.Z11Kernel.E614

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_613 : rowOpen [112014] 5 3291 3 5 [0] = true := by
  decide +kernel

theorem step_613_0 : step 0 [112014] 5 3291 3 5 5 [0] = some (6, 3291, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_613_1 : step 1 [112014] 5 3291 3 5 5 [0] = none := by
  decide +kernel

theorem step_613_2 : step 2 [112014] 5 3291 3 5 5 [0] = none := by
  decide +kernel

theorem step_613_3 : step 3 [112014] 5 3291 3 5 5 [0] = none := by
  decide +kernel

theorem step_613_4 : step 4 [112014] 5 3291 3 5 5 [0] = none := by
  decide +kernel

theorem step_613_5 : step 5 [112014] 5 3291 3 5 5 [0] = none := by
  decide +kernel

theorem shape_613 : search 186 [112014] 5 3291 3 5 5 9 [0] =
    (((((search 185 [112014] 6 3291 3 5 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_613]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_613_0, step_613_1, step_613_2, step_613_3, step_613_4, step_613_5]

theorem empty_613 : search 186 [112014] 5 3291 3 5 5 9 [0] = [] := by
  rw [shape_613]
  rw [empty_614]
  rfl
