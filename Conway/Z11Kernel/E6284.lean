import Conway.Z11Kernel
import Conway.Z11Kernel.L6285
import Conway.Z11Kernel.L6286
import Conway.Z11Kernel.E6287
import Conway.Z11Kernel.E6332

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6284 : rowOpen [2015584] 7 19874 5 13 [5] = true := by
  decide +kernel

theorem step_6284_0 : step 0 [2015584] 7 19874 5 13 5 [5] = some (8, 19874, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_6284_1 : step 1 [2015584] 7 19874 5 13 5 [5] = some (8, 299810, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_6284_2 : step 2 [2015584] 7 19874 5 13 5 [5] = some (8, 579746, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_6284_3 : step 3 [2015584] 7 19874 5 13 5 [5] = some (8, 859682, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6284_4 : step 4 [2015584] 7 19874 5 13 5 [5] = none := by
  decide +kernel

theorem step_6284_5 : step 5 [2015584] 7 19874 5 13 5 [5] = none := by
  decide +kernel

theorem shape_6284 : search 184 [2015584] 7 19874 5 13 5 9 [5] =
    (((((search 183 [2015584] 8 19874 5 13 5 9 [5] ++ search 183 [2015584] 8 299810 4 12 5 9 [4]) ++ search 183 [2015584] 8 579746 3 9 5 9 [3]) ++ search 183 [2015584] 8 859682 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6284]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6284_0, step_6284_1, step_6284_2, step_6284_3, step_6284_4, step_6284_5]

theorem empty_6284 : search 184 [2015584] 7 19874 5 13 5 9 [5] = [] := by
  rw [shape_6284]
  rw [leaf_6285, leaf_6286, empty_6287, empty_6332]
  rfl
