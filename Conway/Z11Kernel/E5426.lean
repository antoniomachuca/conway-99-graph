import Conway.Z11Kernel
import Conway.Z11Kernel.L5427
import Conway.Z11Kernel.L5428
import Conway.Z11Kernel.L5429
import Conway.Z11Kernel.E5430
import Conway.Z11Kernel.L5445

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5426 : rowOpen [2015584, 2436914] 5 3026 8 22 [8, 10] = true := by
  decide +kernel

theorem step_5426_0 : step 0 [2015584, 2436914] 5 3026 8 22 5 [8, 10] = some (6, 3026, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_5426_1 : step 1 [2015584, 2436914] 5 3026 8 22 5 [8, 10] = some (6, 10802, 7, 21, 5, [7, 9]) := by
  decide +kernel

theorem step_5426_2 : step 2 [2015584, 2436914] 5 3026 8 22 5 [8, 10] = some (6, 18578, 6, 18, 5, [6, 8]) := by
  decide +kernel

theorem step_5426_3 : step 3 [2015584, 2436914] 5 3026 8 22 5 [8, 10] = some (6, 26354, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_5426_4 : step 4 [2015584, 2436914] 5 3026 8 22 5 [8, 10] = some (6, 34130, 4, 6, 5, [4, 6]) := by
  decide +kernel

theorem step_5426_5 : step 5 [2015584, 2436914] 5 3026 8 22 5 [8, 10] = none := by
  decide +kernel

theorem shape_5426 : search 178 [2015584, 2436914] 5 3026 8 22 5 9 [8, 10] =
    (((((search 177 [2015584, 2436914] 6 3026 8 22 5 9 [8, 10] ++ search 177 [2015584, 2436914] 6 10802 7 21 5 9 [7, 9]) ++ search 177 [2015584, 2436914] 6 18578 6 18 5 9 [6, 8]) ++ search 177 [2015584, 2436914] 6 26354 5 13 5 9 [5, 7]) ++ search 177 [2015584, 2436914] 6 34130 4 6 5 9 [4, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5426]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5426_0, step_5426_1, step_5426_2, step_5426_3, step_5426_4, step_5426_5]

theorem empty_5426 : search 178 [2015584, 2436914] 5 3026 8 22 5 9 [8, 10] = [] := by
  rw [shape_5426]
  rw [leaf_5427, leaf_5428, leaf_5429, empty_5430, leaf_5445]
  rfl
