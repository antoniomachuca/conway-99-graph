import Conway.Z11Kernel
import Conway.Z11Kernel.L148
import Conway.Z11Kernel.E149

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_147 : rowOpen [112014] 8 476103 1 1 [0] = true := by
  decide +kernel

theorem step_147_0 : step 0 [112014] 8 476103 1 1 5 [0] = some (9, 476103, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_147_1 : step 1 [112014] 8 476103 1 1 5 [0] = some (9, 2155719, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_147_2 : step 2 [112014] 8 476103 1 1 5 [0] = none := by
  decide +kernel

theorem step_147_3 : step 3 [112014] 8 476103 1 1 5 [0] = none := by
  decide +kernel

theorem step_147_4 : step 4 [112014] 8 476103 1 1 5 [0] = none := by
  decide +kernel

theorem step_147_5 : step 5 [112014] 8 476103 1 1 5 [0] = none := by
  decide +kernel

theorem shape_147 : search 183 [112014] 8 476103 1 1 5 9 [0] =
    (((((search 182 [112014] 9 476103 1 1 5 9 [0] ++ search 182 [112014] 9 2155719 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_147]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_147_0, step_147_1, step_147_2, step_147_3, step_147_4, step_147_5]

theorem empty_147 : search 183 [112014] 8 476103 1 1 5 9 [0] = [] := by
  rw [shape_147]
  rw [leaf_148, empty_149]
  rfl
