import Conway.Z11Kernel
import Conway.Z11Kernel.E5455
import Conway.Z11Kernel.E5504
import Conway.Z11Kernel.L5592
import Conway.Z11Kernel.E5593
import Conway.Z11Kernel.E5678

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5454 : rowOpen [2015584] 6 18578 6 18 [6] = true := by
  decide +kernel

theorem step_5454_0 : step 0 [2015584] 6 18578 6 18 5 [6] = some (7, 18578, 6, 18, 5, [6]) := by
  decide +kernel

theorem step_5454_1 : step 1 [2015584] 6 18578 6 18 5 [6] = some (7, 65234, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_5454_2 : step 2 [2015584] 6 18578 6 18 5 [6] = some (7, 111890, 4, 14, 5, [4]) := by
  decide +kernel

theorem step_5454_3 : step 3 [2015584] 6 18578 6 18 5 [6] = some (7, 158546, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_5454_4 : step 4 [2015584] 6 18578 6 18 5 [6] = some (7, 205202, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_5454_5 : step 5 [2015584] 6 18578 6 18 5 [6] = none := by
  decide +kernel

theorem shape_5454 : search 185 [2015584] 6 18578 6 18 5 9 [6] =
    (((((search 184 [2015584] 7 18578 6 18 5 9 [6] ++ search 184 [2015584] 7 65234 5 17 5 9 [5]) ++ search 184 [2015584] 7 111890 4 14 5 9 [4]) ++ search 184 [2015584] 7 158546 3 9 5 9 [3]) ++ search 184 [2015584] 7 205202 2 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5454]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5454_0, step_5454_1, step_5454_2, step_5454_3, step_5454_4, step_5454_5]

theorem empty_5454 : search 185 [2015584] 6 18578 6 18 5 9 [6] = [] := by
  rw [shape_5454]
  rw [empty_5455, empty_5504, leaf_5592, empty_5593, empty_5678]
  rfl
