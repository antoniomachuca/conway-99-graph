import Conway.Z11Kernel
import Conway.Z11Kernel.L5573
import Conway.Z11Kernel.L5574
import Conway.Z11Kernel.L5575
import Conway.Z11Kernel.E5576

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5572 : rowOpen [2015584, 2864594] 8 158546 3 9 [3, 3] = true := by
  decide +kernel

theorem step_5572_0 : step 0 [2015584, 2864594] 8 158546 3 9 5 [3, 3] = some (9, 158546, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_5572_1 : step 1 [2015584, 2864594] 8 158546 3 9 5 [3, 3] = some (9, 1838162, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_5572_2 : step 2 [2015584, 2864594] 8 158546 3 9 5 [3, 3] = some (9, 3517778, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_5572_3 : step 3 [2015584, 2864594] 8 158546 3 9 5 [3, 3] = some (9, 5197394, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5572_4 : step 4 [2015584, 2864594] 8 158546 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_5572_5 : step 5 [2015584, 2864594] 8 158546 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_5572 : search 175 [2015584, 2864594] 8 158546 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2864594] 9 158546 3 9 5 9 [3, 3] ++ search 174 [2015584, 2864594] 9 1838162 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2864594] 9 3517778 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2864594] 9 5197394 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5572]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5572_0, step_5572_1, step_5572_2, step_5572_3, step_5572_4, step_5572_5]

theorem empty_5572 : search 175 [2015584, 2864594] 8 158546 3 9 5 9 [3, 3] = [] := by
  rw [shape_5572]
  rw [leaf_5573, leaf_5574, leaf_5575, empty_5576]
  rfl
