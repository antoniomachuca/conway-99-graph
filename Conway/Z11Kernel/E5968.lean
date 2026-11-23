import Conway.Z11Kernel
import Conway.Z11Kernel.L5969
import Conway.Z11Kernel.L5970
import Conway.Z11Kernel.E5971

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5968 : rowOpen [2015584, 726194] 7 57458 6 20 [6, 4] = true := by
  decide +kernel

theorem step_5968_0 : step 0 [2015584, 726194] 7 57458 6 20 5 [6, 4] = some (8, 57458, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_5968_1 : step 1 [2015584, 726194] 7 57458 6 20 5 [6, 4] = some (8, 337394, 5, 19, 5, [5, 2]) := by
  decide +kernel

theorem step_5968_2 : step 2 [2015584, 726194] 7 57458 6 20 5 [6, 4] = some (8, 617330, 4, 16, 5, [4, 0]) := by
  decide +kernel

theorem step_5968_3 : step 3 [2015584, 726194] 7 57458 6 20 5 [6, 4] = none := by
  decide +kernel

theorem step_5968_4 : step 4 [2015584, 726194] 7 57458 6 20 5 [6, 4] = none := by
  decide +kernel

theorem step_5968_5 : step 5 [2015584, 726194] 7 57458 6 20 5 [6, 4] = none := by
  decide +kernel

theorem shape_5968 : search 176 [2015584, 726194] 7 57458 6 20 5 9 [6, 4] =
    (((((search 175 [2015584, 726194] 8 57458 6 20 5 9 [6, 4] ++ search 175 [2015584, 726194] 8 337394 5 19 5 9 [5, 2]) ++ search 175 [2015584, 726194] 8 617330 4 16 5 9 [4, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5968]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5968_0, step_5968_1, step_5968_2, step_5968_3, step_5968_4, step_5968_5]

theorem empty_5968 : search 176 [2015584, 726194] 7 57458 6 20 5 9 [6, 4] = [] := by
  rw [shape_5968]
  rw [leaf_5969, leaf_5970, empty_5971]
  rfl
