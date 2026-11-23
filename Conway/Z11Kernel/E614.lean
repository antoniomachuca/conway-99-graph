import Conway.Z11Kernel
import Conway.Z11Kernel.E615

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_614 : rowOpen [112014] 6 3291 3 5 [0] = true := by
  decide +kernel

theorem step_614_0 : step 0 [112014] 6 3291 3 5 5 [0] = some (7, 3291, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_614_1 : step 1 [112014] 6 3291 3 5 5 [0] = none := by
  decide +kernel

theorem step_614_2 : step 2 [112014] 6 3291 3 5 5 [0] = none := by
  decide +kernel

theorem step_614_3 : step 3 [112014] 6 3291 3 5 5 [0] = none := by
  decide +kernel

theorem step_614_4 : step 4 [112014] 6 3291 3 5 5 [0] = none := by
  decide +kernel

theorem step_614_5 : step 5 [112014] 6 3291 3 5 5 [0] = none := by
  decide +kernel

theorem shape_614 : search 185 [112014] 6 3291 3 5 5 9 [0] =
    (((((search 184 [112014] 7 3291 3 5 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_614]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_614_0, step_614_1, step_614_2, step_614_3, step_614_4, step_614_5]

theorem empty_614 : search 185 [112014] 6 3291 3 5 5 9 [0] = [] := by
  rw [shape_614]
  rw [empty_615]
  rfl
