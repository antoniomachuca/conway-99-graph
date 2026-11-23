import Conway.Z11Kernel
import Conway.Z11Kernel.L5654
import Conway.Z11Kernel.E5655
import Conway.Z11Kernel.L5667

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5653 : rowOpen [2015584, 998354] 6 18578 6 18 [6, 6] = true := by
  decide +kernel

theorem step_5653_0 : step 0 [2015584, 998354] 6 18578 6 18 5 [6, 6] = some (7, 18578, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_5653_1 : step 1 [2015584, 998354] 6 18578 6 18 5 [6, 6] = some (7, 65234, 5, 17, 5, [5, 3]) := by
  decide +kernel

theorem step_5653_2 : step 2 [2015584, 998354] 6 18578 6 18 5 [6, 6] = some (7, 111890, 4, 14, 5, [4, 0]) := by
  decide +kernel

theorem step_5653_3 : step 3 [2015584, 998354] 6 18578 6 18 5 [6, 6] = none := by
  decide +kernel

theorem step_5653_4 : step 4 [2015584, 998354] 6 18578 6 18 5 [6, 6] = none := by
  decide +kernel

theorem step_5653_5 : step 5 [2015584, 998354] 6 18578 6 18 5 [6, 6] = none := by
  decide +kernel

theorem shape_5653 : search 177 [2015584, 998354] 6 18578 6 18 5 9 [6, 6] =
    (((((search 176 [2015584, 998354] 7 18578 6 18 5 9 [6, 6] ++ search 176 [2015584, 998354] 7 65234 5 17 5 9 [5, 3]) ++ search 176 [2015584, 998354] 7 111890 4 14 5 9 [4, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5653]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5653_0, step_5653_1, step_5653_2, step_5653_3, step_5653_4, step_5653_5]

theorem empty_5653 : search 177 [2015584, 998354] 6 18578 6 18 5 9 [6, 6] = [] := by
  rw [shape_5653]
  rw [leaf_5654, empty_5655, leaf_5667]
  rfl
