import Conway.Z11Kernel
import Conway.Z11Kernel.L7695
import Conway.Z11Kernel.L7696
import Conway.Z11Kernel.E7697
import Conway.Z11Kernel.E7748

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7694 : rowOpen [2015584] 7 18794 5 13 [5] = true := by
  decide +kernel

theorem step_7694_0 : step 0 [2015584] 7 18794 5 13 5 [5] = some (8, 18794, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_7694_1 : step 1 [2015584] 7 18794 5 13 5 [5] = some (8, 298730, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_7694_2 : step 2 [2015584] 7 18794 5 13 5 [5] = some (8, 578666, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_7694_3 : step 3 [2015584] 7 18794 5 13 5 [5] = some (8, 858602, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_7694_4 : step 4 [2015584] 7 18794 5 13 5 [5] = none := by
  decide +kernel

theorem step_7694_5 : step 5 [2015584] 7 18794 5 13 5 [5] = none := by
  decide +kernel

theorem shape_7694 : search 184 [2015584] 7 18794 5 13 5 9 [5] =
    (((((search 183 [2015584] 8 18794 5 13 5 9 [5] ++ search 183 [2015584] 8 298730 4 12 5 9 [4]) ++ search 183 [2015584] 8 578666 3 9 5 9 [3]) ++ search 183 [2015584] 8 858602 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7694]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7694_0, step_7694_1, step_7694_2, step_7694_3, step_7694_4, step_7694_5]

theorem empty_7694 : search 184 [2015584] 7 18794 5 13 5 9 [5] = [] := by
  rw [shape_7694]
  rw [leaf_7695, leaf_7696, empty_7697, empty_7748]
  rfl
