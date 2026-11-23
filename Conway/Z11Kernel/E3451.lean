import Conway.Z11Kernel
import Conway.Z11Kernel.L3452
import Conway.Z11Kernel.L3453
import Conway.Z11Kernel.E3454
import Conway.Z11Kernel.L3468

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3451 : rowOpen [2015584, 2444474] 7 18794 5 13 [5, 7] = true := by
  decide +kernel

theorem step_3451_0 : step 0 [2015584, 2444474] 7 18794 5 13 5 [5, 7] = some (8, 18794, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_3451_1 : step 1 [2015584, 2444474] 7 18794 5 13 5 [5, 7] = some (8, 298730, 4, 12, 5, [4, 5]) := by
  decide +kernel

theorem step_3451_2 : step 2 [2015584, 2444474] 7 18794 5 13 5 [5, 7] = some (8, 578666, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_3451_3 : step 3 [2015584, 2444474] 7 18794 5 13 5 [5, 7] = some (8, 858602, 2, 4, 5, [2, 1]) := by
  decide +kernel

theorem step_3451_4 : step 4 [2015584, 2444474] 7 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_3451_5 : step 5 [2015584, 2444474] 7 18794 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_3451 : search 176 [2015584, 2444474] 7 18794 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 2444474] 8 18794 5 13 5 9 [5, 7] ++ search 175 [2015584, 2444474] 8 298730 4 12 5 9 [4, 5]) ++ search 175 [2015584, 2444474] 8 578666 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2444474] 8 858602 2 4 5 9 [2, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3451]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3451_0, step_3451_1, step_3451_2, step_3451_3, step_3451_4, step_3451_5]

theorem empty_3451 : search 176 [2015584, 2444474] 7 18794 5 13 5 9 [5, 7] = [] := by
  rw [shape_3451]
  rw [leaf_3452, leaf_3453, empty_3454, leaf_3468]
  rfl
