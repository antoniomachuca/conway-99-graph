import Conway.Z11Kernel
import Conway.Z11Kernel.E6655

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6654 : rowOpen [2015584] 8 680834 0 0 [0] = true := by
  decide +kernel

theorem step_6654_0 : step 0 [2015584] 8 680834 0 0 5 [0] = some (9, 680834, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6654_1 : step 1 [2015584] 8 680834 0 0 5 [0] = none := by
  decide +kernel

theorem step_6654_2 : step 2 [2015584] 8 680834 0 0 5 [0] = none := by
  decide +kernel

theorem step_6654_3 : step 3 [2015584] 8 680834 0 0 5 [0] = none := by
  decide +kernel

theorem step_6654_4 : step 4 [2015584] 8 680834 0 0 5 [0] = none := by
  decide +kernel

theorem step_6654_5 : step 5 [2015584] 8 680834 0 0 5 [0] = none := by
  decide +kernel

theorem shape_6654 : search 183 [2015584] 8 680834 0 0 5 9 [0] =
    (((((search 182 [2015584] 9 680834 0 0 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6654]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6654_0, step_6654_1, step_6654_2, step_6654_3, step_6654_4, step_6654_5]

theorem empty_6654 : search 183 [2015584] 8 680834 0 0 5 9 [0] = [] := by
  rw [shape_6654]
  rw [empty_6655]
  rfl
