import Conway.Z11Kernel
import Conway.Z11Kernel.L128
import Conway.Z11Kernel.E129

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_127 : rowOpen [112014] 7 67647 2 2 [0] = true := by
  decide +kernel

theorem step_127_0 : step 0 [112014] 7 67647 2 2 5 [0] = some (8, 67647, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_127_1 : step 1 [112014] 7 67647 2 2 5 [0] = some (8, 347583, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_127_2 : step 2 [112014] 7 67647 2 2 5 [0] = none := by
  decide +kernel

theorem step_127_3 : step 3 [112014] 7 67647 2 2 5 [0] = none := by
  decide +kernel

theorem step_127_4 : step 4 [112014] 7 67647 2 2 5 [0] = none := by
  decide +kernel

theorem step_127_5 : step 5 [112014] 7 67647 2 2 5 [0] = none := by
  decide +kernel

theorem shape_127 : search 184 [112014] 7 67647 2 2 5 9 [0] =
    (((((search 183 [112014] 8 67647 2 2 5 9 [0] ++ search 183 [112014] 8 347583 1 1 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_127]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_127_0, step_127_1, step_127_2, step_127_3, step_127_4, step_127_5]

theorem empty_127 : search 184 [112014] 7 67647 2 2 5 9 [0] = [] := by
  rw [shape_127]
  rw [leaf_128, empty_129]
  rfl
