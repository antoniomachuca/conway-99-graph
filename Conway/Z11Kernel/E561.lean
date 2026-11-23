import Conway.Z11Kernel
import Conway.Z11Kernel.E562
import Conway.Z11Kernel.E577

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_561 : rowOpen [112014] 5 3075 4 10 [2] = true := by
  decide +kernel

theorem step_561_0 : step 0 [112014] 5 3075 4 10 5 [2] = some (6, 3075, 4, 10, 5, [2]) := by
  decide +kernel

theorem step_561_1 : step 1 [112014] 5 3075 4 10 5 [2] = some (6, 10851, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_561_2 : step 2 [112014] 5 3075 4 10 5 [2] = none := by
  decide +kernel

theorem step_561_3 : step 3 [112014] 5 3075 4 10 5 [2] = none := by
  decide +kernel

theorem step_561_4 : step 4 [112014] 5 3075 4 10 5 [2] = none := by
  decide +kernel

theorem step_561_5 : step 5 [112014] 5 3075 4 10 5 [2] = none := by
  decide +kernel

theorem shape_561 : search 186 [112014] 5 3075 4 10 5 9 [2] =
    (((((search 185 [112014] 6 3075 4 10 5 9 [2] ++ search 185 [112014] 6 10851 3 9 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_561]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_561_0, step_561_1, step_561_2, step_561_3, step_561_4, step_561_5]

theorem empty_561 : search 186 [112014] 5 3075 4 10 5 9 [2] = [] := by
  rw [shape_561]
  rw [empty_562, empty_577]
  rfl
