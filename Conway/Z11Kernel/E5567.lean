import Conway.Z11Kernel
import Conway.Z11Kernel.L5568
import Conway.Z11Kernel.L5569
import Conway.Z11Kernel.L5570
import Conway.Z11Kernel.E5571
import Conway.Z11Kernel.L5581

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5567 : rowOpen [2015584, 2864594] 6 18578 6 18 [6, 6] = true := by
  decide +kernel

theorem step_5567_0 : step 0 [2015584, 2864594] 6 18578 6 18 5 [6, 6] = some (7, 18578, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_5567_1 : step 1 [2015584, 2864594] 6 18578 6 18 5 [6, 6] = some (7, 65234, 5, 17, 5, [5, 5]) := by
  decide +kernel

theorem step_5567_2 : step 2 [2015584, 2864594] 6 18578 6 18 5 [6, 6] = some (7, 111890, 4, 14, 5, [4, 4]) := by
  decide +kernel

theorem step_5567_3 : step 3 [2015584, 2864594] 6 18578 6 18 5 [6, 6] = some (7, 158546, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_5567_4 : step 4 [2015584, 2864594] 6 18578 6 18 5 [6, 6] = some (7, 205202, 2, 2, 5, [2, 2]) := by
  decide +kernel

theorem step_5567_5 : step 5 [2015584, 2864594] 6 18578 6 18 5 [6, 6] = none := by
  decide +kernel

theorem shape_5567 : search 177 [2015584, 2864594] 6 18578 6 18 5 9 [6, 6] =
    (((((search 176 [2015584, 2864594] 7 18578 6 18 5 9 [6, 6] ++ search 176 [2015584, 2864594] 7 65234 5 17 5 9 [5, 5]) ++ search 176 [2015584, 2864594] 7 111890 4 14 5 9 [4, 4]) ++ search 176 [2015584, 2864594] 7 158546 3 9 5 9 [3, 3]) ++ search 176 [2015584, 2864594] 7 205202 2 2 5 9 [2, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5567]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5567_0, step_5567_1, step_5567_2, step_5567_3, step_5567_4, step_5567_5]

theorem empty_5567 : search 177 [2015584, 2864594] 6 18578 6 18 5 9 [6, 6] = [] := by
  rw [shape_5567]
  rw [leaf_5568, leaf_5569, leaf_5570, empty_5571, leaf_5581]
  rfl
