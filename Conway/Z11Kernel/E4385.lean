import Conway.Z11Kernel
import Conway.Z11Kernel.L4386
import Conway.Z11Kernel.L4387
import Conway.Z11Kernel.E4388
import Conway.Z11Kernel.L4404

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4385 : rowOpen [2015584, 4316114] 6 13394 5 9 [5, 11] = true := by
  decide +kernel

theorem step_4385_0 : step 0 [2015584, 4316114] 6 13394 5 9 5 [5, 11] = some (7, 13394, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_4385_1 : step 1 [2015584, 4316114] 6 13394 5 9 5 [5, 11] = some (7, 60050, 4, 8, 5, [4, 9]) := by
  decide +kernel

theorem step_4385_2 : step 2 [2015584, 4316114] 6 13394 5 9 5 [5, 11] = some (7, 106706, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_4385_3 : step 3 [2015584, 4316114] 6 13394 5 9 5 [5, 11] = some (7, 153362, 2, 0, 5, [2, 5]) := by
  decide +kernel

theorem step_4385_4 : step 4 [2015584, 4316114] 6 13394 5 9 5 [5, 11] = none := by
  decide +kernel

theorem step_4385_5 : step 5 [2015584, 4316114] 6 13394 5 9 5 [5, 11] = none := by
  decide +kernel

theorem shape_4385 : search 177 [2015584, 4316114] 6 13394 5 9 5 9 [5, 11] =
    (((((search 176 [2015584, 4316114] 7 13394 5 9 5 9 [5, 11] ++ search 176 [2015584, 4316114] 7 60050 4 8 5 9 [4, 9]) ++ search 176 [2015584, 4316114] 7 106706 3 5 5 9 [3, 7]) ++ search 176 [2015584, 4316114] 7 153362 2 0 5 9 [2, 5]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4385]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4385_0, step_4385_1, step_4385_2, step_4385_3, step_4385_4, step_4385_5]

theorem empty_4385 : search 177 [2015584, 4316114] 6 13394 5 9 5 9 [5, 11] = [] := by
  rw [shape_4385]
  rw [leaf_4386, leaf_4387, empty_4388, leaf_4404]
  rfl
