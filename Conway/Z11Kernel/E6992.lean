import Conway.Z11Kernel
import Conway.Z11Kernel.L6993
import Conway.Z11Kernel.L6994
import Conway.Z11Kernel.E6995
import Conway.Z11Kernel.L7014

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6992 : rowOpen [2015584, 5708234] 5 5402 7 13 [7, 15] = true := by
  decide +kernel

theorem step_6992_0 : step 0 [2015584, 5708234] 5 5402 7 13 5 [7, 15] = some (6, 5402, 7, 13, 5, [7, 15]) := by
  decide +kernel

theorem step_6992_1 : step 1 [2015584, 5708234] 5 5402 7 13 5 [7, 15] = some (6, 13178, 6, 12, 5, [6, 13]) := by
  decide +kernel

theorem step_6992_2 : step 2 [2015584, 5708234] 5 5402 7 13 5 [7, 15] = some (6, 20954, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_6992_3 : step 3 [2015584, 5708234] 5 5402 7 13 5 [7, 15] = some (6, 28730, 4, 4, 5, [4, 9]) := by
  decide +kernel

theorem step_6992_4 : step 4 [2015584, 5708234] 5 5402 7 13 5 [7, 15] = none := by
  decide +kernel

theorem step_6992_5 : step 5 [2015584, 5708234] 5 5402 7 13 5 [7, 15] = none := by
  decide +kernel

theorem shape_6992 : search 178 [2015584, 5708234] 5 5402 7 13 5 9 [7, 15] =
    (((((search 177 [2015584, 5708234] 6 5402 7 13 5 9 [7, 15] ++ search 177 [2015584, 5708234] 6 13178 6 12 5 9 [6, 13]) ++ search 177 [2015584, 5708234] 6 20954 5 9 5 9 [5, 11]) ++ search 177 [2015584, 5708234] 6 28730 4 4 5 9 [4, 9]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6992]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6992_0, step_6992_1, step_6992_2, step_6992_3, step_6992_4, step_6992_5]

theorem empty_6992 : search 178 [2015584, 5708234] 5 5402 7 13 5 9 [7, 15] = [] := by
  rw [shape_6992]
  rw [leaf_6993, leaf_6994, empty_6995, leaf_7014]
  rfl
