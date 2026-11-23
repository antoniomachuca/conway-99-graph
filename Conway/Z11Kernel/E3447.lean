import Conway.Z11Kernel
import Conway.Z11Kernel.L3448
import Conway.Z11Kernel.L3449
import Conway.Z11Kernel.E3450
import Conway.Z11Kernel.L3470
import Conway.Z11Kernel.L3471

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3447 : rowOpen [2015584, 2444474] 5 3242 7 17 [7, 11] = true := by
  decide +kernel

theorem step_3447_0 : step 0 [2015584, 2444474] 5 3242 7 17 5 [7, 11] = some (6, 3242, 7, 17, 5, [7, 11]) := by
  decide +kernel

theorem step_3447_1 : step 1 [2015584, 2444474] 5 3242 7 17 5 [7, 11] = some (6, 11018, 6, 16, 5, [6, 9]) := by
  decide +kernel

theorem step_3447_2 : step 2 [2015584, 2444474] 5 3242 7 17 5 [7, 11] = some (6, 18794, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_3447_3 : step 3 [2015584, 2444474] 5 3242 7 17 5 [7, 11] = some (6, 26570, 4, 8, 5, [4, 5]) := by
  decide +kernel

theorem step_3447_4 : step 4 [2015584, 2444474] 5 3242 7 17 5 [7, 11] = some (6, 34346, 3, 1, 5, [3, 3]) := by
  decide +kernel

theorem step_3447_5 : step 5 [2015584, 2444474] 5 3242 7 17 5 [7, 11] = none := by
  decide +kernel

theorem shape_3447 : search 178 [2015584, 2444474] 5 3242 7 17 5 9 [7, 11] =
    (((((search 177 [2015584, 2444474] 6 3242 7 17 5 9 [7, 11] ++ search 177 [2015584, 2444474] 6 11018 6 16 5 9 [6, 9]) ++ search 177 [2015584, 2444474] 6 18794 5 13 5 9 [5, 7]) ++ search 177 [2015584, 2444474] 6 26570 4 8 5 9 [4, 5]) ++ search 177 [2015584, 2444474] 6 34346 3 1 5 9 [3, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3447]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3447_0, step_3447_1, step_3447_2, step_3447_3, step_3447_4, step_3447_5]

theorem empty_3447 : search 178 [2015584, 2444474] 5 3242 7 17 5 9 [7, 11] = [] := by
  rw [shape_3447]
  rw [leaf_3448, leaf_3449, empty_3450, leaf_3470, leaf_3471]
  rfl
