import Conway.Z11Kernel
import Conway.Z11Kernel.L4347
import Conway.Z11Kernel.L4348
import Conway.Z11Kernel.E4349

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4346 : rowOpen [2015584, 5715794] 7 106706 3 5 [3, 7] = true := by
  decide +kernel

theorem step_4346_0 : step 0 [2015584, 5715794] 7 106706 3 5 5 [3, 7] = some (8, 106706, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_4346_1 : step 1 [2015584, 5715794] 7 106706 3 5 5 [3, 7] = some (8, 386642, 2, 4, 5, [2, 5]) := by
  decide +kernel

theorem step_4346_2 : step 2 [2015584, 5715794] 7 106706 3 5 5 [3, 7] = some (8, 666578, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_4346_3 : step 3 [2015584, 5715794] 7 106706 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_4346_4 : step 4 [2015584, 5715794] 7 106706 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_4346_5 : step 5 [2015584, 5715794] 7 106706 3 5 5 [3, 7] = none := by
  decide +kernel

theorem shape_4346 : search 176 [2015584, 5715794] 7 106706 3 5 5 9 [3, 7] =
    (((((search 175 [2015584, 5715794] 8 106706 3 5 5 9 [3, 7] ++ search 175 [2015584, 5715794] 8 386642 2 4 5 9 [2, 5]) ++ search 175 [2015584, 5715794] 8 666578 1 1 5 9 [1, 3]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4346]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4346_0, step_4346_1, step_4346_2, step_4346_3, step_4346_4, step_4346_5]

theorem empty_4346 : search 176 [2015584, 5715794] 7 106706 3 5 5 9 [3, 7] = [] := by
  rw [shape_4346]
  rw [leaf_4347, leaf_4348, empty_4349]
  rfl
