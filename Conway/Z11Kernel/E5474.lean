import Conway.Z11Kernel
import Conway.Z11Kernel.L5475
import Conway.Z11Kernel.L5476
import Conway.Z11Kernel.L5477
import Conway.Z11Kernel.L5478
import Conway.Z11Kernel.E5479

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5474 : rowOpen [2015584, 5897234] 6 18578 6 18 [6, 6] = true := by
  decide +kernel

theorem step_5474_0 : step 0 [2015584, 5897234] 6 18578 6 18 5 [6, 6] = some (7, 18578, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_5474_1 : step 1 [2015584, 5897234] 6 18578 6 18 5 [6, 6] = some (7, 65234, 5, 17, 5, [5, 6]) := by
  decide +kernel

theorem step_5474_2 : step 2 [2015584, 5897234] 6 18578 6 18 5 [6, 6] = some (7, 111890, 4, 14, 5, [4, 6]) := by
  decide +kernel

theorem step_5474_3 : step 3 [2015584, 5897234] 6 18578 6 18 5 [6, 6] = some (7, 158546, 3, 9, 5, [3, 6]) := by
  decide +kernel

theorem step_5474_4 : step 4 [2015584, 5897234] 6 18578 6 18 5 [6, 6] = some (7, 205202, 2, 2, 5, [2, 6]) := by
  decide +kernel

theorem step_5474_5 : step 5 [2015584, 5897234] 6 18578 6 18 5 [6, 6] = none := by
  decide +kernel

theorem shape_5474 : search 177 [2015584, 5897234] 6 18578 6 18 5 9 [6, 6] =
    (((((search 176 [2015584, 5897234] 7 18578 6 18 5 9 [6, 6] ++ search 176 [2015584, 5897234] 7 65234 5 17 5 9 [5, 6]) ++ search 176 [2015584, 5897234] 7 111890 4 14 5 9 [4, 6]) ++ search 176 [2015584, 5897234] 7 158546 3 9 5 9 [3, 6]) ++ search 176 [2015584, 5897234] 7 205202 2 2 5 9 [2, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5474]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5474_0, step_5474_1, step_5474_2, step_5474_3, step_5474_4, step_5474_5]

theorem empty_5474 : search 177 [2015584, 5897234] 6 18578 6 18 5 9 [6, 6] = [] := by
  rw [shape_5474]
  rw [leaf_5475, leaf_5476, leaf_5477, leaf_5478, empty_5479]
  rfl
