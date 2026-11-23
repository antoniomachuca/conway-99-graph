import Conway.Z11Kernel
import Conway.Z11Kernel.E4585
import Conway.Z11Kernel.L4602
import Conway.Z11Kernel.L4603

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4584 : rowOpen [2015584, 4115234] 6 27650 4 8 [4, 8] = true := by
  decide +kernel

theorem step_4584_0 : step 0 [2015584, 4115234] 6 27650 4 8 5 [4, 8] = some (7, 27650, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_4584_1 : step 1 [2015584, 4115234] 6 27650 4 8 5 [4, 8] = some (7, 74306, 3, 7, 5, [3, 4]) := by
  decide +kernel

theorem step_4584_2 : step 2 [2015584, 4115234] 6 27650 4 8 5 [4, 8] = some (7, 120962, 2, 4, 5, [2, 0]) := by
  decide +kernel

theorem step_4584_3 : step 3 [2015584, 4115234] 6 27650 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_4584_4 : step 4 [2015584, 4115234] 6 27650 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_4584_5 : step 5 [2015584, 4115234] 6 27650 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_4584 : search 177 [2015584, 4115234] 6 27650 4 8 5 9 [4, 8] =
    (((((search 176 [2015584, 4115234] 7 27650 4 8 5 9 [4, 8] ++ search 176 [2015584, 4115234] 7 74306 3 7 5 9 [3, 4]) ++ search 176 [2015584, 4115234] 7 120962 2 4 5 9 [2, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4584]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4584_0, step_4584_1, step_4584_2, step_4584_3, step_4584_4, step_4584_5]

theorem empty_4584 : search 177 [2015584, 4115234] 6 27650 4 8 5 9 [4, 8] = [] := by
  rw [shape_4584]
  rw [empty_4585, leaf_4602, leaf_4603]
  rfl
