import Conway.Z11Kernel
import Conway.Z11Kernel.L62
import Conway.Z11Kernel.E63

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_61 : rowOpen [112014] 7 125967 2 2 [0] = true := by
  decide +kernel

theorem step_61_0 : step 0 [112014] 7 125967 2 2 5 [0] = some (8, 125967, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_61_1 : step 1 [112014] 7 125967 2 2 5 [0] = some (8, 405903, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_61_2 : step 2 [112014] 7 125967 2 2 5 [0] = none := by
  decide +kernel

theorem step_61_3 : step 3 [112014] 7 125967 2 2 5 [0] = none := by
  decide +kernel

theorem step_61_4 : step 4 [112014] 7 125967 2 2 5 [0] = none := by
  decide +kernel

theorem step_61_5 : step 5 [112014] 7 125967 2 2 5 [0] = none := by
  decide +kernel

theorem shape_61 : search 184 [112014] 7 125967 2 2 5 9 [0] =
    (((((search 183 [112014] 8 125967 2 2 5 9 [0] ++ search 183 [112014] 8 405903 1 1 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_61]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_61_0, step_61_1, step_61_2, step_61_3, step_61_4, step_61_5]

theorem empty_61 : search 184 [112014] 7 125967 2 2 5 9 [0] = [] := by
  rw [shape_61]
  rw [leaf_62, empty_63]
  rfl
