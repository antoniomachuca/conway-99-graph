import Conway.Z11Kernel
import Conway.Z11Kernel.L7159
import Conway.Z11Kernel.L7160
import Conway.Z11Kernel.L7161
import Conway.Z11Kernel.L7162
import Conway.Z11Kernel.L7163

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7158 : rowOpen [2015584, 4036394, 4025594] 4 55 9 23 [9, 17, 19] = true := by
  decide +kernel

theorem step_7158_0 : step 0 [2015584, 4036394, 4025594] 4 55 9 23 5 [9, 17, 19] = some (5, 55, 9, 23, 5, [9, 17, 19]) := by
  decide +kernel

theorem step_7158_1 : step 1 [2015584, 4036394, 4025594] 4 55 9 23 5 [9, 17, 19] = some (5, 1351, 8, 22, 5, [8, 17, 15]) := by
  decide +kernel

theorem step_7158_2 : step 2 [2015584, 4036394, 4025594] 4 55 9 23 5 [9, 17, 19] = some (5, 2647, 7, 19, 5, [7, 17, 11]) := by
  decide +kernel

theorem step_7158_3 : step 3 [2015584, 4036394, 4025594] 4 55 9 23 5 [9, 17, 19] = some (5, 3943, 6, 14, 5, [6, 17, 7]) := by
  decide +kernel

theorem step_7158_4 : step 4 [2015584, 4036394, 4025594] 4 55 9 23 5 [9, 17, 19] = some (5, 5239, 5, 7, 5, [5, 17, 3]) := by
  decide +kernel

theorem step_7158_5 : step 5 [2015584, 4036394, 4025594] 4 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem shape_7158 : search 172 [2015584, 4036394, 4025594] 4 55 9 23 5 9 [9, 17, 19] =
    (((((search 171 [2015584, 4036394, 4025594] 5 55 9 23 5 9 [9, 17, 19] ++ search 171 [2015584, 4036394, 4025594] 5 1351 8 22 5 9 [8, 17, 15]) ++ search 171 [2015584, 4036394, 4025594] 5 2647 7 19 5 9 [7, 17, 11]) ++ search 171 [2015584, 4036394, 4025594] 5 3943 6 14 5 9 [6, 17, 7]) ++ search 171 [2015584, 4036394, 4025594] 5 5239 5 7 5 9 [5, 17, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7158]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7158_0, step_7158_1, step_7158_2, step_7158_3, step_7158_4, step_7158_5]

theorem empty_7158 : search 172 [2015584, 4036394, 4025594] 4 55 9 23 5 9 [9, 17, 19] = [] := by
  rw [shape_7158]
  rw [leaf_7159, leaf_7160, leaf_7161, leaf_7162, leaf_7163]
  rfl
