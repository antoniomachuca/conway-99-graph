import Conway.Z11Kernel
import Conway.Z11Kernel.L5658
import Conway.Z11Kernel.L5659
import Conway.Z11Kernel.L5660
import Conway.Z11Kernel.L5661
import Conway.Z11Kernel.E5662

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5657 : rowOpen [2015584, 998354] 8 345170 4 16 [4, 0] = true := by
  decide +kernel

theorem step_5657_0 : step 0 [2015584, 998354] 8 345170 4 16 5 [4, 0] = some (9, 345170, 4, 16, 5, [4, 0]) := by
  decide +kernel

theorem step_5657_1 : step 1 [2015584, 998354] 8 345170 4 16 5 [4, 0] = some (9, 2024786, 3, 15, 5, [3, 0]) := by
  decide +kernel

theorem step_5657_2 : step 2 [2015584, 998354] 8 345170 4 16 5 [4, 0] = some (9, 3704402, 2, 12, 5, [2, 0]) := by
  decide +kernel

theorem step_5657_3 : step 3 [2015584, 998354] 8 345170 4 16 5 [4, 0] = some (9, 5384018, 1, 7, 5, [1, 0]) := by
  decide +kernel

theorem step_5657_4 : step 4 [2015584, 998354] 8 345170 4 16 5 [4, 0] = some (9, 7063634, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5657_5 : step 5 [2015584, 998354] 8 345170 4 16 5 [4, 0] = none := by
  decide +kernel

theorem shape_5657 : search 175 [2015584, 998354] 8 345170 4 16 5 9 [4, 0] =
    (((((search 174 [2015584, 998354] 9 345170 4 16 5 9 [4, 0] ++ search 174 [2015584, 998354] 9 2024786 3 15 5 9 [3, 0]) ++ search 174 [2015584, 998354] 9 3704402 2 12 5 9 [2, 0]) ++ search 174 [2015584, 998354] 9 5384018 1 7 5 9 [1, 0]) ++ search 174 [2015584, 998354] 9 7063634 0 0 5 9 [0, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5657]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5657_0, step_5657_1, step_5657_2, step_5657_3, step_5657_4, step_5657_5]

theorem empty_5657 : search 175 [2015584, 998354] 8 345170 4 16 5 9 [4, 0] = [] := by
  rw [shape_5657]
  rw [leaf_5658, leaf_5659, leaf_5660, leaf_5661, empty_5662]
  rfl
