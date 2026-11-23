import Conway.Z11Kernel
import Conway.Z11Kernel.L5507
import Conway.Z11Kernel.L5508
import Conway.Z11Kernel.L5509
import Conway.Z11Kernel.L5510
import Conway.Z11Kernel.E5511

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5506 : rowOpen [2015584] 8 345170 4 16 [4] = true := by
  decide +kernel

theorem step_5506_0 : step 0 [2015584] 8 345170 4 16 5 [4] = some (9, 345170, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_5506_1 : step 1 [2015584] 8 345170 4 16 5 [4] = some (9, 2024786, 3, 15, 5, [3]) := by
  decide +kernel

theorem step_5506_2 : step 2 [2015584] 8 345170 4 16 5 [4] = some (9, 3704402, 2, 12, 5, [2]) := by
  decide +kernel

theorem step_5506_3 : step 3 [2015584] 8 345170 4 16 5 [4] = some (9, 5384018, 1, 7, 5, [1]) := by
  decide +kernel

theorem step_5506_4 : step 4 [2015584] 8 345170 4 16 5 [4] = some (9, 7063634, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5506_5 : step 5 [2015584] 8 345170 4 16 5 [4] = none := by
  decide +kernel

theorem shape_5506 : search 183 [2015584] 8 345170 4 16 5 9 [4] =
    (((((search 182 [2015584] 9 345170 4 16 5 9 [4] ++ search 182 [2015584] 9 2024786 3 15 5 9 [3]) ++ search 182 [2015584] 9 3704402 2 12 5 9 [2]) ++ search 182 [2015584] 9 5384018 1 7 5 9 [1]) ++ search 182 [2015584] 9 7063634 0 0 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5506]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5506_0, step_5506_1, step_5506_2, step_5506_3, step_5506_4, step_5506_5]

theorem empty_5506 : search 183 [2015584] 8 345170 4 16 5 9 [4] = [] := by
  rw [shape_5506]
  rw [leaf_5507, leaf_5508, leaf_5509, leaf_5510, empty_5511]
  rfl
