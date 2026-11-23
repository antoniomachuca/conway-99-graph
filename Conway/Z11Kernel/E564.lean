import Conway.Z11Kernel
import Conway.Z11Kernel.E565
import Conway.Z11Kernel.L574
import Conway.Z11Kernel.L575
import Conway.Z11Kernel.L576

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_564 : rowOpen [112014] 7 49731 3 9 [0] = true := by
  decide +kernel

theorem step_564_0 : step 0 [112014] 7 49731 3 9 5 [0] = some (8, 49731, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_564_1 : step 1 [112014] 7 49731 3 9 5 [0] = some (8, 329667, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_564_2 : step 2 [112014] 7 49731 3 9 5 [0] = some (8, 609603, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_564_3 : step 3 [112014] 7 49731 3 9 5 [0] = some (8, 889539, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_564_4 : step 4 [112014] 7 49731 3 9 5 [0] = none := by
  decide +kernel

theorem step_564_5 : step 5 [112014] 7 49731 3 9 5 [0] = none := by
  decide +kernel

theorem shape_564 : search 184 [112014] 7 49731 3 9 5 9 [0] =
    (((((search 183 [112014] 8 49731 3 9 5 9 [0] ++ search 183 [112014] 8 329667 2 8 5 9 [0]) ++ search 183 [112014] 8 609603 1 5 5 9 [0]) ++ search 183 [112014] 8 889539 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_564]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_564_0, step_564_1, step_564_2, step_564_3, step_564_4, step_564_5]

theorem empty_564 : search 184 [112014] 7 49731 3 9 5 9 [0] = [] := by
  rw [shape_564]
  rw [empty_565, leaf_574, leaf_575, leaf_576]
  rfl
