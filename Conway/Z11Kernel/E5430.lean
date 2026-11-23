import Conway.Z11Kernel
import Conway.Z11Kernel.E5431
import Conway.Z11Kernel.L5444

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5430 : rowOpen [2015584, 2436914] 6 26354 5 13 [5, 7] = true := by
  decide +kernel

theorem step_5430_0 : step 0 [2015584, 2436914] 6 26354 5 13 5 [5, 7] = some (7, 26354, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_5430_1 : step 1 [2015584, 2436914] 6 26354 5 13 5 [5, 7] = some (7, 73010, 4, 12, 5, [4, 3]) := by
  decide +kernel

theorem step_5430_2 : step 2 [2015584, 2436914] 6 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_5430_3 : step 3 [2015584, 2436914] 6 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_5430_4 : step 4 [2015584, 2436914] 6 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_5430_5 : step 5 [2015584, 2436914] 6 26354 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_5430 : search 177 [2015584, 2436914] 6 26354 5 13 5 9 [5, 7] =
    (((((search 176 [2015584, 2436914] 7 26354 5 13 5 9 [5, 7] ++ search 176 [2015584, 2436914] 7 73010 4 12 5 9 [4, 3]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5430]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5430_0, step_5430_1, step_5430_2, step_5430_3, step_5430_4, step_5430_5]

theorem empty_5430 : search 177 [2015584, 2436914] 6 26354 5 13 5 9 [5, 7] = [] := by
  rw [shape_5430]
  rw [empty_5431, leaf_5444]
  rfl
