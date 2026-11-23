import Conway.Z11Kernel
import Conway.Z11Kernel.L4344
import Conway.Z11Kernel.L4345
import Conway.Z11Kernel.E4346
import Conway.Z11Kernel.L4356

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4343 : rowOpen [2015584, 5715794] 6 13394 5 9 [5, 11] = true := by
  decide +kernel

theorem step_4343_0 : step 0 [2015584, 5715794] 6 13394 5 9 5 [5, 11] = some (7, 13394, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_4343_1 : step 1 [2015584, 5715794] 6 13394 5 9 5 [5, 11] = some (7, 60050, 4, 8, 5, [4, 9]) := by
  decide +kernel

theorem step_4343_2 : step 2 [2015584, 5715794] 6 13394 5 9 5 [5, 11] = some (7, 106706, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_4343_3 : step 3 [2015584, 5715794] 6 13394 5 9 5 [5, 11] = some (7, 153362, 2, 0, 5, [2, 5]) := by
  decide +kernel

theorem step_4343_4 : step 4 [2015584, 5715794] 6 13394 5 9 5 [5, 11] = none := by
  decide +kernel

theorem step_4343_5 : step 5 [2015584, 5715794] 6 13394 5 9 5 [5, 11] = none := by
  decide +kernel

theorem shape_4343 : search 177 [2015584, 5715794] 6 13394 5 9 5 9 [5, 11] =
    (((((search 176 [2015584, 5715794] 7 13394 5 9 5 9 [5, 11] ++ search 176 [2015584, 5715794] 7 60050 4 8 5 9 [4, 9]) ++ search 176 [2015584, 5715794] 7 106706 3 5 5 9 [3, 7]) ++ search 176 [2015584, 5715794] 7 153362 2 0 5 9 [2, 5]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4343]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4343_0, step_4343_1, step_4343_2, step_4343_3, step_4343_4, step_4343_5]

theorem empty_4343 : search 177 [2015584, 5715794] 6 13394 5 9 5 9 [5, 11] = [] := by
  rw [shape_4343]
  rw [leaf_4344, leaf_4345, empty_4346, leaf_4356]
  rfl
