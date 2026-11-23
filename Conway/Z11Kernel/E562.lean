import Conway.Z11Kernel
import Conway.Z11Kernel.L563
import Conway.Z11Kernel.E564

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_562 : rowOpen [112014] 6 3075 4 10 [2] = true := by
  decide +kernel

theorem step_562_0 : step 0 [112014] 6 3075 4 10 5 [2] = some (7, 3075, 4, 10, 5, [2]) := by
  decide +kernel

theorem step_562_1 : step 1 [112014] 6 3075 4 10 5 [2] = some (7, 49731, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_562_2 : step 2 [112014] 6 3075 4 10 5 [2] = none := by
  decide +kernel

theorem step_562_3 : step 3 [112014] 6 3075 4 10 5 [2] = none := by
  decide +kernel

theorem step_562_4 : step 4 [112014] 6 3075 4 10 5 [2] = none := by
  decide +kernel

theorem step_562_5 : step 5 [112014] 6 3075 4 10 5 [2] = none := by
  decide +kernel

theorem shape_562 : search 185 [112014] 6 3075 4 10 5 9 [2] =
    (((((search 184 [112014] 7 3075 4 10 5 9 [2] ++ search 184 [112014] 7 49731 3 9 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_562]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_562_0, step_562_1, step_562_2, step_562_3, step_562_4, step_562_5]

theorem empty_562 : search 185 [112014] 6 3075 4 10 5 9 [2] = [] := by
  rw [shape_562]
  rw [leaf_563, empty_564]
  rfl
