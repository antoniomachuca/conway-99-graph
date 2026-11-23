import Conway.Z11Kernel
import Conway.Z11Kernel.E8139
import Conway.Z11Kernel.E8196
import Conway.Z11Kernel.E8366
import Conway.Z11Kernel.E8495

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8138 : rowOpen [2015584] 5 4538 6 12 [6] = true := by
  decide +kernel

theorem step_8138_0 : step 0 [2015584] 5 4538 6 12 5 [6] = some (6, 4538, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_8138_1 : step 1 [2015584] 5 4538 6 12 5 [6] = some (6, 12314, 5, 11, 5, [5]) := by
  decide +kernel

theorem step_8138_2 : step 2 [2015584] 5 4538 6 12 5 [6] = some (6, 20090, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_8138_3 : step 3 [2015584] 5 4538 6 12 5 [6] = some (6, 27866, 3, 3, 5, [3]) := by
  decide +kernel

theorem step_8138_4 : step 4 [2015584] 5 4538 6 12 5 [6] = none := by
  decide +kernel

theorem step_8138_5 : step 5 [2015584] 5 4538 6 12 5 [6] = none := by
  decide +kernel

theorem shape_8138 : search 186 [2015584] 5 4538 6 12 5 9 [6] =
    (((((search 185 [2015584] 6 4538 6 12 5 9 [6] ++ search 185 [2015584] 6 12314 5 11 5 9 [5]) ++ search 185 [2015584] 6 20090 4 8 5 9 [4]) ++ search 185 [2015584] 6 27866 3 3 5 9 [3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8138]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8138_0, step_8138_1, step_8138_2, step_8138_3, step_8138_4, step_8138_5]

theorem empty_8138 : search 186 [2015584] 5 4538 6 12 5 9 [6] = [] := by
  rw [shape_8138]
  rw [empty_8139, empty_8196, empty_8366, empty_8495]
  rfl
