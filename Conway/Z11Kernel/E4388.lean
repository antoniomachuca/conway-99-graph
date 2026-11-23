import Conway.Z11Kernel
import Conway.Z11Kernel.L4389
import Conway.Z11Kernel.E4390
import Conway.Z11Kernel.L4403

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4388 : rowOpen [2015584, 4316114] 7 106706 3 5 [3, 7] = true := by
  decide +kernel

theorem step_4388_0 : step 0 [2015584, 4316114] 7 106706 3 5 5 [3, 7] = some (8, 106706, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_4388_1 : step 1 [2015584, 4316114] 7 106706 3 5 5 [3, 7] = some (8, 386642, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4388_2 : step 2 [2015584, 4316114] 7 106706 3 5 5 [3, 7] = some (8, 666578, 1, 1, 5, [1, 1]) := by
  decide +kernel

theorem step_4388_3 : step 3 [2015584, 4316114] 7 106706 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_4388_4 : step 4 [2015584, 4316114] 7 106706 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_4388_5 : step 5 [2015584, 4316114] 7 106706 3 5 5 [3, 7] = none := by
  decide +kernel

theorem shape_4388 : search 176 [2015584, 4316114] 7 106706 3 5 5 9 [3, 7] =
    (((((search 175 [2015584, 4316114] 8 106706 3 5 5 9 [3, 7] ++ search 175 [2015584, 4316114] 8 386642 2 4 5 9 [2, 4]) ++ search 175 [2015584, 4316114] 8 666578 1 1 5 9 [1, 1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4388]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4388_0, step_4388_1, step_4388_2, step_4388_3, step_4388_4, step_4388_5]

theorem empty_4388 : search 176 [2015584, 4316114] 7 106706 3 5 5 9 [3, 7] = [] := by
  rw [shape_4388]
  rw [leaf_4389, empty_4390, leaf_4403]
  rfl
