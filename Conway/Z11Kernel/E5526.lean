import Conway.Z11Kernel
import Conway.Z11Kernel.L5527
import Conway.Z11Kernel.L5528
import Conway.Z11Kernel.L5529
import Conway.Z11Kernel.E5530

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5526 : rowOpen [2015584, 7063634] 7 158546 3 9 [3, 3] = true := by
  decide +kernel

theorem step_5526_0 : step 0 [2015584, 7063634] 7 158546 3 9 5 [3, 3] = some (8, 158546, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_5526_1 : step 1 [2015584, 7063634] 7 158546 3 9 5 [3, 3] = some (8, 438482, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_5526_2 : step 2 [2015584, 7063634] 7 158546 3 9 5 [3, 3] = some (8, 718418, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_5526_3 : step 3 [2015584, 7063634] 7 158546 3 9 5 [3, 3] = some (8, 998354, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5526_4 : step 4 [2015584, 7063634] 7 158546 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_5526_5 : step 5 [2015584, 7063634] 7 158546 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_5526 : search 176 [2015584, 7063634] 7 158546 3 9 5 9 [3, 3] =
    (((((search 175 [2015584, 7063634] 8 158546 3 9 5 9 [3, 3] ++ search 175 [2015584, 7063634] 8 438482 2 8 5 9 [2, 2]) ++ search 175 [2015584, 7063634] 8 718418 1 5 5 9 [1, 1]) ++ search 175 [2015584, 7063634] 8 998354 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5526]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5526_0, step_5526_1, step_5526_2, step_5526_3, step_5526_4, step_5526_5]

theorem empty_5526 : search 176 [2015584, 7063634] 7 158546 3 9 5 9 [3, 3] = [] := by
  rw [shape_5526]
  rw [leaf_5527, leaf_5528, leaf_5529, empty_5530]
  rfl
