import Conway.Z11Kernel
import Conway.Z11Kernel.E3451
import Conway.Z11Kernel.L3469

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3450 : rowOpen [2015584, 2444474] 6 18794 5 13 [5, 7] = true := by
  decide +kernel

theorem step_3450_0 : step 0 [2015584, 2444474] 6 18794 5 13 5 [5, 7] = some (7, 18794, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_3450_1 : step 1 [2015584, 2444474] 6 18794 5 13 5 [5, 7] = some (7, 65450, 4, 12, 5, [4, 3]) := by
  decide +kernel

theorem step_3450_2 : step 2 [2015584, 2444474] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_3450_3 : step 3 [2015584, 2444474] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_3450_4 : step 4 [2015584, 2444474] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_3450_5 : step 5 [2015584, 2444474] 6 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_3450 : search 177 [2015584, 2444474] 6 18794 5 13 5 9 [5, 7] =
    (((((search 176 [2015584, 2444474] 7 18794 5 13 5 9 [5, 7] ++ search 176 [2015584, 2444474] 7 65450 4 12 5 9 [4, 3]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3450]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3450_0, step_3450_1, step_3450_2, step_3450_3, step_3450_4, step_3450_5]

theorem empty_3450 : search 177 [2015584, 2444474] 6 18794 5 13 5 9 [5, 7] = [] := by
  rw [shape_3450]
  rw [empty_3451, leaf_3469]
  rfl
