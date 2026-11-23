import Conway.Z11Kernel
import Conway.Z11Kernel.L5555
import Conway.Z11Kernel.E5556

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5554 : rowOpen [2015584] 8 1184978 1 1 [1] = true := by
  decide +kernel

theorem step_5554_0 : step 0 [2015584] 8 1184978 1 1 5 [1] = some (9, 1184978, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_5554_1 : step 1 [2015584] 8 1184978 1 1 5 [1] = some (9, 2864594, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5554_2 : step 2 [2015584] 8 1184978 1 1 5 [1] = none := by
  decide +kernel

theorem step_5554_3 : step 3 [2015584] 8 1184978 1 1 5 [1] = none := by
  decide +kernel

theorem step_5554_4 : step 4 [2015584] 8 1184978 1 1 5 [1] = none := by
  decide +kernel

theorem step_5554_5 : step 5 [2015584] 8 1184978 1 1 5 [1] = none := by
  decide +kernel

theorem shape_5554 : search 183 [2015584] 8 1184978 1 1 5 9 [1] =
    (((((search 182 [2015584] 9 1184978 1 1 5 9 [1] ++ search 182 [2015584] 9 2864594 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5554]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5554_0, step_5554_1, step_5554_2, step_5554_3, step_5554_4, step_5554_5]

theorem empty_5554 : search 183 [2015584] 8 1184978 1 1 5 9 [1] = [] := by
  rw [shape_5554]
  rw [leaf_5555, empty_5556]
  rfl
