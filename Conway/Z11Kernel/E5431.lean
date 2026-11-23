import Conway.Z11Kernel
import Conway.Z11Kernel.L5432
import Conway.Z11Kernel.L5433
import Conway.Z11Kernel.E5434
import Conway.Z11Kernel.L5443

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5431 : rowOpen [2015584, 2436914] 7 26354 5 13 [5, 7] = true := by
  decide +kernel

theorem step_5431_0 : step 0 [2015584, 2436914] 7 26354 5 13 5 [5, 7] = some (8, 26354, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_5431_1 : step 1 [2015584, 2436914] 7 26354 5 13 5 [5, 7] = some (8, 306290, 4, 12, 5, [4, 5]) := by
  decide +kernel

theorem step_5431_2 : step 2 [2015584, 2436914] 7 26354 5 13 5 [5, 7] = some (8, 586226, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_5431_3 : step 3 [2015584, 2436914] 7 26354 5 13 5 [5, 7] = some (8, 866162, 2, 4, 5, [2, 1]) := by
  decide +kernel

theorem step_5431_4 : step 4 [2015584, 2436914] 7 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_5431_5 : step 5 [2015584, 2436914] 7 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_5431 : search 176 [2015584, 2436914] 7 26354 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 2436914] 8 26354 5 13 5 9 [5, 7] ++ search 175 [2015584, 2436914] 8 306290 4 12 5 9 [4, 5]) ++ search 175 [2015584, 2436914] 8 586226 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2436914] 8 866162 2 4 5 9 [2, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5431]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5431_0, step_5431_1, step_5431_2, step_5431_3, step_5431_4, step_5431_5]

theorem empty_5431 : search 176 [2015584, 2436914] 7 26354 5 13 5 9 [5, 7] = [] := by
  rw [shape_5431]
  rw [leaf_5432, leaf_5433, empty_5434, leaf_5443]
  rfl
