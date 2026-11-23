import Conway.Z11Kernel
import Conway.Z11Kernel.L6971
import Conway.Z11Kernel.L6972
import Conway.Z11Kernel.E6973
import Conway.Z11Kernel.E7127
import Conway.Z11Kernel.L7182

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6970 : rowOpen [2015584] 5 650 9 21 [9] = true := by
  decide +kernel

theorem step_6970_0 : step 0 [2015584] 5 650 9 21 5 [9] = some (6, 650, 9, 21, 5, [9]) := by
  decide +kernel

theorem step_6970_1 : step 1 [2015584] 5 650 9 21 5 [9] = some (6, 8426, 8, 20, 5, [8]) := by
  decide +kernel

theorem step_6970_2 : step 2 [2015584] 5 650 9 21 5 [9] = some (6, 16202, 7, 17, 5, [7]) := by
  decide +kernel

theorem step_6970_3 : step 3 [2015584] 5 650 9 21 5 [9] = some (6, 23978, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_6970_4 : step 4 [2015584] 5 650 9 21 5 [9] = some (6, 31754, 5, 5, 5, [5]) := by
  decide +kernel

theorem step_6970_5 : step 5 [2015584] 5 650 9 21 5 [9] = none := by
  decide +kernel

theorem shape_6970 : search 186 [2015584] 5 650 9 21 5 9 [9] =
    (((((search 185 [2015584] 6 650 9 21 5 9 [9] ++ search 185 [2015584] 6 8426 8 20 5 9 [8]) ++ search 185 [2015584] 6 16202 7 17 5 9 [7]) ++ search 185 [2015584] 6 23978 6 12 5 9 [6]) ++ search 185 [2015584] 6 31754 5 5 5 9 [5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6970]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6970_0, step_6970_1, step_6970_2, step_6970_3, step_6970_4, step_6970_5]

theorem empty_6970 : search 186 [2015584] 5 650 9 21 5 9 [9] = [] := by
  rw [shape_6970]
  rw [leaf_6971, leaf_6972, empty_6973, empty_7127, leaf_7182]
  rfl
