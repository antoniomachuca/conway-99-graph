import Conway.Z11Kernel
import Conway.Z11Kernel.L5007
import Conway.Z11Kernel.L5008
import Conway.Z11Kernel.E5009
import Conway.Z11Kernel.L5018

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5006 : rowOpen [2015584, 2365634] 7 97634 5 13 [5, 7] = true := by
  decide +kernel

theorem step_5006_0 : step 0 [2015584, 2365634] 7 97634 5 13 5 [5, 7] = some (8, 97634, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_5006_1 : step 1 [2015584, 2365634] 7 97634 5 13 5 [5, 7] = some (8, 377570, 4, 12, 5, [4, 5]) := by
  decide +kernel

theorem step_5006_2 : step 2 [2015584, 2365634] 7 97634 5 13 5 [5, 7] = some (8, 657506, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_5006_3 : step 3 [2015584, 2365634] 7 97634 5 13 5 [5, 7] = some (8, 937442, 2, 4, 5, [2, 1]) := by
  decide +kernel

theorem step_5006_4 : step 4 [2015584, 2365634] 7 97634 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_5006_5 : step 5 [2015584, 2365634] 7 97634 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_5006 : search 176 [2015584, 2365634] 7 97634 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 2365634] 8 97634 5 13 5 9 [5, 7] ++ search 175 [2015584, 2365634] 8 377570 4 12 5 9 [4, 5]) ++ search 175 [2015584, 2365634] 8 657506 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2365634] 8 937442 2 4 5 9 [2, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5006]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5006_0, step_5006_1, step_5006_2, step_5006_3, step_5006_4, step_5006_5]

theorem empty_5006 : search 176 [2015584, 2365634] 7 97634 5 13 5 9 [5, 7] = [] := by
  rw [shape_5006]
  rw [leaf_5007, leaf_5008, empty_5009, leaf_5018]
  rfl
