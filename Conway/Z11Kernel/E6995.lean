import Conway.Z11Kernel
import Conway.Z11Kernel.L6996
import Conway.Z11Kernel.L6997
import Conway.Z11Kernel.E6998
import Conway.Z11Kernel.L7013

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6995 : rowOpen [2015584, 5708234] 6 20954 5 9 [5, 11] = true := by
  decide +kernel

theorem step_6995_0 : step 0 [2015584, 5708234] 6 20954 5 9 5 [5, 11] = some (7, 20954, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_6995_1 : step 1 [2015584, 5708234] 6 20954 5 9 5 [5, 11] = some (7, 67610, 4, 8, 5, [4, 9]) := by
  decide +kernel

theorem step_6995_2 : step 2 [2015584, 5708234] 6 20954 5 9 5 [5, 11] = some (7, 114266, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_6995_3 : step 3 [2015584, 5708234] 6 20954 5 9 5 [5, 11] = some (7, 160922, 2, 0, 5, [2, 5]) := by
  decide +kernel

theorem step_6995_4 : step 4 [2015584, 5708234] 6 20954 5 9 5 [5, 11] = none := by
  decide +kernel

theorem step_6995_5 : step 5 [2015584, 5708234] 6 20954 5 9 5 [5, 11] = none := by
  decide +kernel

theorem shape_6995 : search 177 [2015584, 5708234] 6 20954 5 9 5 9 [5, 11] =
    (((((search 176 [2015584, 5708234] 7 20954 5 9 5 9 [5, 11] ++ search 176 [2015584, 5708234] 7 67610 4 8 5 9 [4, 9]) ++ search 176 [2015584, 5708234] 7 114266 3 5 5 9 [3, 7]) ++ search 176 [2015584, 5708234] 7 160922 2 0 5 9 [2, 5]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6995]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6995_0, step_6995_1, step_6995_2, step_6995_3, step_6995_4, step_6995_5]

theorem empty_6995 : search 177 [2015584, 5708234] 6 20954 5 9 5 9 [5, 11] = [] := by
  rw [shape_6995]
  rw [leaf_6996, leaf_6997, empty_6998, leaf_7013]
  rfl
