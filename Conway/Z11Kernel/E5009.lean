import Conway.Z11Kernel
import Conway.Z11Kernel.L5010
import Conway.Z11Kernel.L5011
import Conway.Z11Kernel.L5012
import Conway.Z11Kernel.E5013

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5009 : rowOpen [2015584, 2365634] 8 657506 3 9 [3, 3] = true := by
  decide +kernel

theorem step_5009_0 : step 0 [2015584, 2365634] 8 657506 3 9 5 [3, 3] = some (9, 657506, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_5009_1 : step 1 [2015584, 2365634] 8 657506 3 9 5 [3, 3] = some (9, 2337122, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_5009_2 : step 2 [2015584, 2365634] 8 657506 3 9 5 [3, 3] = some (9, 4016738, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_5009_3 : step 3 [2015584, 2365634] 8 657506 3 9 5 [3, 3] = some (9, 5696354, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5009_4 : step 4 [2015584, 2365634] 8 657506 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_5009_5 : step 5 [2015584, 2365634] 8 657506 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_5009 : search 175 [2015584, 2365634] 8 657506 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2365634] 9 657506 3 9 5 9 [3, 3] ++ search 174 [2015584, 2365634] 9 2337122 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2365634] 9 4016738 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2365634] 9 5696354 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5009]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5009_0, step_5009_1, step_5009_2, step_5009_3, step_5009_4, step_5009_5]

theorem empty_5009 : search 175 [2015584, 2365634] 8 657506 3 9 5 9 [3, 3] = [] := by
  rw [shape_5009]
  rw [leaf_5010, leaf_5011, leaf_5012, empty_5013]
  rfl
