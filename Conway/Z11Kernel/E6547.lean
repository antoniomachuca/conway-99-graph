import Conway.Z11Kernel
import Conway.Z11Kernel.E6548
import Conway.Z11Kernel.L6600
import Conway.Z11Kernel.E6601

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6547 : rowOpen [2015584] 6 27650 4 8 [4] = true := by
  decide +kernel

theorem step_6547_0 : step 0 [2015584] 6 27650 4 8 5 [4] = some (7, 27650, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_6547_1 : step 1 [2015584] 6 27650 4 8 5 [4] = some (7, 74306, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_6547_2 : step 2 [2015584] 6 27650 4 8 5 [4] = some (7, 120962, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6547_3 : step 3 [2015584] 6 27650 4 8 5 [4] = none := by
  decide +kernel

theorem step_6547_4 : step 4 [2015584] 6 27650 4 8 5 [4] = none := by
  decide +kernel

theorem step_6547_5 : step 5 [2015584] 6 27650 4 8 5 [4] = none := by
  decide +kernel

theorem shape_6547 : search 185 [2015584] 6 27650 4 8 5 9 [4] =
    (((((search 184 [2015584] 7 27650 4 8 5 9 [4] ++ search 184 [2015584] 7 74306 3 7 5 9 [3]) ++ search 184 [2015584] 7 120962 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6547]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6547_0, step_6547_1, step_6547_2, step_6547_3, step_6547_4, step_6547_5]

theorem empty_6547 : search 185 [2015584] 6 27650 4 8 5 9 [4] = [] := by
  rw [shape_6547]
  rw [empty_6548, leaf_6600, empty_6601]
  rfl
