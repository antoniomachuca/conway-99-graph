import Conway.Z11Kernel
import Conway.Z11Kernel.E5572

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5571 : rowOpen [2015584, 2864594] 7 158546 3 9 [3, 3] = true := by
  decide +kernel

theorem step_5571_0 : step 0 [2015584, 2864594] 7 158546 3 9 5 [3, 3] = some (8, 158546, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_5571_1 : step 1 [2015584, 2864594] 7 158546 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_5571_2 : step 2 [2015584, 2864594] 7 158546 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_5571_3 : step 3 [2015584, 2864594] 7 158546 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_5571_4 : step 4 [2015584, 2864594] 7 158546 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_5571_5 : step 5 [2015584, 2864594] 7 158546 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_5571 : search 176 [2015584, 2864594] 7 158546 3 9 5 9 [3, 3] =
    (((((search 175 [2015584, 2864594] 8 158546 3 9 5 9 [3, 3] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5571]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5571_0, step_5571_1, step_5571_2, step_5571_3, step_5571_4, step_5571_5]

theorem empty_5571 : search 176 [2015584, 2864594] 7 158546 3 9 5 9 [3, 3] = [] := by
  rw [shape_5571]
  rw [empty_5572]
  rfl
